import Clutter from 'gi://Clutter';
import GLib from 'gi://GLib';
import GioUnix from 'gi://GioUnix';
import Meta from 'gi://Meta';
import Shell from 'gi://Shell';
import St from 'gi://St';
import {gettext as _} from 'resource:///org/gnome/shell/extensions/extension.js';
import * as Main from 'resource:///org/gnome/shell/ui/main.js';

import {
    computeQuakeRect,
    getPointerMonitorIndex,
    getWorkAreaForMonitor,
    isValidRect,
    percentFromRect,
    sanitizeMonitorIndex,
    slideOffsetForSide,
} from './geometry.js';
import {formatMessage, type QuakeEntry} from './types.js';

// Persistent module-level state to remember windows and their geometries
// across disable/enable cycles (such as when the system is suspended).
const PERSISTENT_WINDOWS = new Map<number, string>();
const PERSISTENT_PERCENT = new Map<string, number>();
const PERSISTENT_MONITOR = new Map<string, number>();

const ANIM_MS = 180;
const SLIDE_FRAME_MS = 16;
const CLAIM_TIMEOUT_MS = 8000;
const FIRST_FRAME_FALLBACK_MS = 750;

interface PendingClaim {
    entryId: string;
    appId: string;
    timeoutId: number;
    checkId: number;
    candidates: Set<Meta.Window>;
}

interface FirstFrameWatch {
    actor: Clutter.Actor;
    fallbackId: number;
}

/** Mutter changed the unmaximize API in GNOME Shell 49. */
function unmaximizeWindow(win: Meta.Window): void {
    if (typeof win.get_maximize_flags === 'function') {
        if (win.get_maximize_flags() !== 0)
            win.unmaximize();
        return;
    }

    const legacy = win as Meta.Window & {
        get_maximized(): Meta.MaximizeFlags;
        unmaximize(flags: Meta.MaximizeFlags): void;
    };
    if (legacy.get_maximized() !== 0)
        legacy.unmaximize(Meta.MaximizeFlags.BOTH);
}

export class QuakeManager {
    private _entries = new Map<string, QuakeEntry>();
    private _windows = new Map<string, Meta.Window>();
    private _livePercent = new Map<string, number>();
    private _lastMonitor = new Map<string, number>();
    private _pending: PendingClaim | null = null;
    private _animating = new Set<string>();
    private _cancelSlideOut = new Map<string, () => void>();
    private _applyingGeometry = new Set<string>();
    private _sourceIds = new Set<number>();
    private _firstFrameWatches = new Map<string, FirstFrameWatch>();

    enable(): void {
        global.display.connectObject(
            'window-created',
            (_d: Meta.Display, win: Meta.Window) => this._onWindowCreated(win),
            'window-entered-monitor',
            (_d: Meta.Display, monitorIndex: number, win: Meta.Window) =>
                this._onEnteredMonitor(monitorIndex, win),
            this,
        );

        // Claim previously spawned windows after suspend/disable
        this._idleAdd(GLib.PRIORITY_DEFAULT_IDLE, () => {
            const aliveIds = new Set<number>();
            for (const actor of global.get_window_actors()) {
                const win = actor.meta_window;
                if (!win)
                    continue;
                
                const id = win.get_id();
                aliveIds.add(id);

                const entryId = PERSISTENT_WINDOWS.get(id);
                if (entryId && this._entries.has(entryId))
                    this._claimWindow(entryId, win, true);
            }

            // Cleanup any leaked window IDs
            for (const id of PERSISTENT_WINDOWS.keys()) {
                if (!aliveIds.has(id))
                    PERSISTENT_WINDOWS.delete(id);
            }

            return GLib.SOURCE_REMOVE;
        });
    }

    disable(): void {
        global.display.disconnectObject(this);
        this._clearPending();
        this._clearSources();
        for (const id of [...this._windows.keys()])
            this._detachWindow(id, false);
        this._entries.clear();
        this._livePercent.clear();
        this._lastMonitor.clear();
        this._applyingGeometry.clear();
        this._animating.clear();
        this._firstFrameWatches.clear();
    }

    setEntries(entries: QuakeEntry[]): void {
        const nextIds = new Set(entries.map(e => e.id));
        for (const id of [...this._entries.keys()]) {
            if (!nextIds.has(id)) {
                this._detachWindow(id, false);
                this._livePercent.delete(id);
                this._lastMonitor.delete(id);
            }
        }

        this._entries.clear();
        for (const entry of entries)
            this._entries.set(entry.id, entry);
    }

    getEntry(id: string): QuakeEntry | undefined {
        return this._entries.get(id);
    }

    toggle(entryId: string): void {
        const entry = this._entries.get(entryId);
        if (!entry)
            return;

        const win = this._windows.get(entryId);
        if (!win || !this._isWindowAlive(win)) {
            this._detachWindow(entryId, true);
            this._spawn(entry);
            return;
        }

        if (this._isVisible(win))
            this._hide(entryId, win, entry);
        else
            this._show(entryId, win, entry);
    }

    private _isWindowAlive(win: Meta.Window | null | undefined): boolean {
        if (!win)
            return false;
        try {
            return win.get_compositor_private() != null;
        } catch {
            return false;
        }
    }

    private _spawn(entry: QuakeEntry): void {
        const app = this._resolveApp(entry.appId);
        if (!app) {
            Main.notify(
                _('Quake Anything'),
                formatMessage(_('Could not find app: %s'), entry.appId),
            );
            return;
        }

        this._clearPending();
        const timeoutId = this._timeoutAdd(GLib.PRIORITY_DEFAULT, CLAIM_TIMEOUT_MS, () => {
            if (this._pending?.entryId === entry.id) {
                Main.notify(
                    _('Quake Anything'),
                    formatMessage(_('Timed out waiting for %s'), entry.appId),
                );
                this._clearPending();
            }
            return GLib.SOURCE_REMOVE;
        });
        this._pending = {
            entryId: entry.id,
            appId: this._normalizeAppId(entry.appId),
            timeoutId,
            checkId: 0,
            candidates: new Set(),
        };

        try {
            if (app.can_open_new_window()) {
                app.open_new_window(-1);
            } else {
                const workspace = global.workspace_manager.get_active_workspace_index();
                app.launch(global.get_current_time(), workspace, Shell.AppLaunchGpu.APP_PREF);
            }
        } catch (e) {
            this._clearPending();
            Main.notify(
                _('Quake Anything'),
                formatMessage(_('Failed to launch %s'), entry.appId),
            );
            console.error('[quake-anything] launch failed', e);
        }
    }

    private _onWindowCreated(win: Meta.Window): void {
        const pending = this._pending;
        if (!pending)
            return;

        pending.candidates.add(win);
        if (pending.checkId)
            return;

        const check = () => {
            pending.checkId = 0;
            if (this._pending !== pending)
                return GLib.SOURCE_REMOVE;

            for (const candidate of pending.candidates) {
                if (this._isWindowAlive(candidate) && this._windowMatchesPending(candidate, pending.appId)) {
                    this._claimWindow(pending.entryId, candidate);
                    return GLib.SOURCE_REMOVE;
                }
            }

            // Some Wayland windows publish their app ID after the initial commit.
            pending.checkId = this._timeoutAdd(GLib.PRIORITY_DEFAULT, 100, check);
            return GLib.SOURCE_REMOVE;
        };
        pending.checkId = this._idleAdd(GLib.PRIORITY_DEFAULT_IDLE, check);
    }

    private _windowMatchesPending(win: Meta.Window, appId: string): boolean {
        const tracker = Shell.WindowTracker.get_default();
        const app = tracker.get_window_app(win);
        if (!app)
            return false;
        return this._normalizeAppId(app.get_id()) === this._normalizeAppId(appId);
    }

    private _claimWindow(entryId: string, win: Meta.Window, isRestore = false): void {
        const entry = this._entries.get(entryId);
        if (!entry || !this._isWindowAlive(win))
            return;

        this._clearPending();

        const existing = this._windows.get(entryId);
        if (existing && existing !== win)
            this._detachWindow(entryId, false);

        this._windows.set(entryId, win);
        PERSISTENT_WINDOWS.set(win.get_id(), entryId);

        if (!isRestore) {
            this._livePercent.delete(entryId);
            this._lastMonitor.delete(entryId);
        }

        win.connectObject('unmanaged', () => {
            PERSISTENT_WINDOWS.delete(win.get_id());
            PERSISTENT_PERCENT.delete(entryId);
            PERSISTENT_MONITOR.delete(entryId);
            if (this._windows.get(entryId) === win)
                this._detachWindow(entryId, true);
        }, this);

        if (isRestore) {
            const percent = PERSISTENT_PERCENT.get(entryId);
            if (percent !== undefined)
                this._livePercent.set(entryId, percent);
            const mon = PERSISTENT_MONITOR.get(entryId);
            if (mon !== undefined)
                this._lastMonitor.set(entryId, mon);
            
            if (this._isVisible(win))
                this._applyQuakeGeometry(entryId, win, entry, false);
            return;
        }

        const place = () => {
            const deadline = GLib.get_monotonic_time() + CLAIM_TIMEOUT_MS * 1000;
            const placeWhenReady = () => {
                const currentEntry = this._entries.get(entryId);
                if (!currentEntry || this._windows.get(entryId) !== win || !this._isWindowAlive(win))
                    return GLib.SOURCE_REMOVE;
                // An actor can exist before a Wayland client commits its initial size.
                if (!isValidRect(win.get_frame_rect())) {
                    if (GLib.get_monotonic_time() < deadline)
                        this._timeoutAdd(GLib.PRIORITY_DEFAULT, 50, placeWhenReady);
                    return GLib.SOURCE_REMOVE;
                }
                this._applyQuakeGeometry(entryId, win, currentEntry, true);
                this._show(entryId, win, currentEntry);
                return GLib.SOURCE_REMOVE;
            };
            this._idleAdd(GLib.PRIORITY_DEFAULT_IDLE, placeWhenReady);
        };

        const actor = this._isWindowAlive(win)
            ? win.get_compositor_private() as Clutter.Actor | null
            : null;

        if (actor) {
            this._clearFirstFrameWatch(entryId);
            actor.connectObject('first-frame', () => {
                this._clearFirstFrameWatch(entryId);
                place();
            }, this);
            const fallbackId = this._timeoutAdd(
                GLib.PRIORITY_DEFAULT,
                FIRST_FRAME_FALLBACK_MS,
                () => {
                    const watch = this._firstFrameWatches.get(entryId);
                    if (!watch || watch.fallbackId !== fallbackId)
                        return GLib.SOURCE_REMOVE;
                    this._clearFirstFrameWatch(entryId);
                    place();
                    return GLib.SOURCE_REMOVE;
                },
            );
            this._firstFrameWatches.set(entryId, { actor, fallbackId });
        } else {
            this._timeoutAdd(GLib.PRIORITY_DEFAULT, 100, () => {
                place();
                return GLib.SOURCE_REMOVE;
            });
        }
    }

    private _detachWindow(entryId: string, resetSessionState: boolean): void {
        const win = this._windows.get(entryId);
        win?.disconnectObject(this);
        this._clearFirstFrameWatch(entryId);

        const cancelSlideOut = this._cancelSlideOut.get(entryId);
        if (cancelSlideOut) {
            cancelSlideOut();
        } else if (win && this._isWindowAlive(win)) {
            const actor = win.get_compositor_private() as Clutter.Actor | null;
            if (actor) {
                actor.remove_all_transitions();
                actor.set_translation(0, 0, 0);
            }
        }

        this._animating.delete(entryId);
        this._windows.delete(entryId);
        this._applyingGeometry.delete(entryId);
        if (resetSessionState) {
            this._livePercent.delete(entryId);
            this._lastMonitor.delete(entryId);
        }
    }

    private _clearFirstFrameWatch(entryId: string): void {
        const watch = this._firstFrameWatches.get(entryId);
        this._firstFrameWatches.delete(entryId);
        if (!watch)
            return;
        if (watch.fallbackId)
            this._removeSource(watch.fallbackId);
        watch.actor.disconnectObject(this);
    }

    private _entryIdForWindow(win: Meta.Window): string | null {
        for (const [id, owned] of this._windows) {
            if (owned === win)
                return id;
        }
        return null;
    }

    private _onEnteredMonitor(monitorIndex: number, win: Meta.Window): void {
        const entryId = this._entryIdForWindow(win);
        if (!entryId)
            return;
        if (this._applyingGeometry.has(entryId) || this._animating.has(entryId))
            return;
        if (!this._isWindowAlive(win))
            return;

        const entry = this._entries.get(entryId);
        if (!entry)
            return;

        const safeIndex = sanitizeMonitorIndex(monitorIndex);
        if (win.minimized || !this._isVisible(win)) {
            this._lastMonitor.set(entryId, safeIndex);
            PERSISTENT_MONITOR.set(entryId, safeIndex);
            return;
        }

        const previous = this._lastMonitor.get(entryId);
        this._lastMonitor.set(entryId, safeIndex);
        PERSISTENT_MONITOR.set(entryId, safeIndex);
        if (previous === safeIndex)
            return;

        this._idleAdd(GLib.PRIORITY_DEFAULT_IDLE, () => {
            if (this._windows.get(entryId) !== win || !this._isWindowAlive(win))
                return GLib.SOURCE_REMOVE;
            this._applyQuakeGeometry(entryId, win, entry, false);
            return GLib.SOURCE_REMOVE;
        });
    }

    private _effectivePercent(entryId: string, entry: QuakeEntry): number {
        return this._livePercent.get(entryId) ?? entry.sizePercent;
    }

    private _rememberQuakePercent(entryId: string, win: Meta.Window, entry: QuakeEntry): void {
        if (!this._isWindowAlive(win))
            return;

        const frame = win.get_frame_rect();
        const monitor = sanitizeMonitorIndex(win.get_monitor());
        const percent = percentFromRect(
            entry.side,
            { x: frame.x, y: frame.y, width: frame.width, height: frame.height },
            monitor,
        );
        this._livePercent.set(entryId, percent);
        this._lastMonitor.set(entryId, monitor);
        PERSISTENT_PERCENT.set(entryId, percent);
        PERSISTENT_MONITOR.set(entryId, monitor);
    }

    private _applyQuakeGeometry(
        entryId: string,
        win: Meta.Window,
        entry: QuakeEntry,
        usePointerMonitor: boolean,
    ): void {
        if (!this._isWindowAlive(win))
            return;

        const percent = this._effectivePercent(entryId, entry);
        const rawMonitor = usePointerMonitor
            ? getPointerMonitorIndex()
            : win.get_monitor();
        const monitor = sanitizeMonitorIndex(rawMonitor);
        const rect = computeQuakeRect(entry.side, percent, monitor);
        if (!isValidRect(rect)) {
            console.error('[quake-anything] refusing invalid quake rect', rect);
            return;
        }

        this._applyingGeometry.add(entryId);
        try {
            unmaximizeWindow(win);

            if (sanitizeMonitorIndex(win.get_monitor()) !== monitor)
                win.move_to_monitor(monitor);

            const workspace = global.workspace_manager.get_active_workspace();
            if (!win.located_on_workspace(workspace))
                win.change_workspace(workspace);

            win.move_resize_frame(false, rect.x, rect.y, rect.width, rect.height);
            this._lastMonitor.set(entryId, monitor);
            PERSISTENT_MONITOR.set(entryId, monitor);
            if (!this._livePercent.has(entryId)) {
                this._livePercent.set(entryId, percent);
                PERSISTENT_PERCENT.set(entryId, percent);
            }
        } finally {
            this._idleAdd(GLib.PRIORITY_DEFAULT_IDLE, () => {
                this._applyingGeometry.delete(entryId);
                return GLib.SOURCE_REMOVE;
            });
        }
    }

    private _isVisible(win: Meta.Window): boolean {
        if (!this._isWindowAlive(win))
            return false;
        if (win.minimized)
            return false;
        const actor = win.get_compositor_private() as Clutter.Actor | null;
        return !!(actor && actor.visible);
    }

    private _show(entryId: string, win: Meta.Window, entry: QuakeEntry): void {
        if (this._animating.has(entryId))
            return;
        if (!this._isWindowAlive(win)) {
            this._detachWindow(entryId, true);
            return;
        }

        if (win.minimized)
            win.unminimize();

        this._applyQuakeGeometry(entryId, win, entry, false);

        if (!this._isWindowAlive(win)) {
            this._detachWindow(entryId, true);
            return;
        }

        win.activate(global.get_current_time());

        const actor = win.get_compositor_private() as Clutter.Actor | null;
        if (!actor)
            return;

        const rect = computeQuakeRect(
            entry.side,
            this._effectivePercent(entryId, entry),
            sanitizeMonitorIndex(win.get_monitor()),
        );
        if (!isValidRect(rect))
            return;

        const offset = slideOffsetForSide(entry.side, rect);
        actor.remove_all_transitions();
        actor.set_translation(offset.x, offset.y, 0);
        this._animating.add(entryId);
        actor.ease({
            translationX: 0,
            translationY: 0,
            duration: ANIM_MS,
            mode: Clutter.AnimationMode.EASE_OUT_CUBIC,
            onStopped: () => {
                this._animating.delete(entryId);
            },
        });
    }

    private _hide(entryId: string, win: Meta.Window, entry: QuakeEntry): void {
        if (this._animating.has(entryId))
            return;
        if (!this._isWindowAlive(win)) {
            this._detachWindow(entryId, true);
            return;
        }

        this._rememberQuakePercent(entryId, win, entry);

        const actor = win.get_compositor_private() as Clutter.Actor | null;
        if (!actor?.mapped || actor.width <= 0 || actor.height <= 0 || !St.Settings.get().enable_animations) {
            win.minimize();
            return;
        }

        const area = getWorkAreaForMonitor(win.get_monitor());
        const horizontal = entry.side === 'left' || entry.side === 'right';
        const towardStart = entry.side === 'left' || entry.side === 'top';
        const edge = horizontal
            ? area.x + (towardStart ? 0 : area.width)
            : area.y + (towardStart ? 0 : area.height);
        const originalOffset = horizontal ? actor.translation_x : actor.translation_y;
        const originalClip = actor.has_clip ? actor.get_clip() : null;
        const size = horizontal ? actor.width : actor.height;
        const position = horizontal ? actor.x : actor.y;
        const target = towardStart
            ? Math.min(originalOffset, edge - position - size)
            : Math.max(originalOffset, edge - position);
        const setOffset = (offset: number) => {
            if (horizontal)
                actor.translation_x = offset;
            else
                actor.translation_y = offset;
            const [x, y, width, height] = originalClip ?? [0, 0, actor.width, actor.height];
            const start = horizontal ? x : y;
            const end = start + (horizontal ? width : height);
            const boundary = horizontal
                ? edge - actor.x - offset
                : edge - actor.y - offset;
            const cut = Math.min(end, Math.max(start, boundary));
            const clippedStart = towardStart ? cut : start;
            const clippedSize = towardStart ? end - cut : cut - start;
            if (horizontal)
                actor.set_clip(clippedStart, y, clippedSize, height);
            else
                actor.set_clip(x, clippedStart, width, clippedSize);
        };

        let sourceId = 0;
        const cleanup = (destroyed = false) => {
            if (!this._cancelSlideOut.delete(entryId))
                return;
            this._removeSource(sourceId);
            this._animating.delete(entryId);
            if (destroyed)
                return;
            actor.disconnect(destroyId);
            if (horizontal)
                actor.translation_x = originalOffset;
            else
                actor.translation_y = originalOffset;
            if (originalClip)
                actor.set_clip(...originalClip);
            else
                actor.remove_clip();
        };
        const destroyId = actor.connect('destroy', () => cleanup(true));
        const startTime = GLib.get_monotonic_time();
        this._animating.add(entryId);
        this._cancelSlideOut.set(entryId, cleanup);
        const tick = () => {
            const progress = Math.min(1, (GLib.get_monotonic_time() - startTime) / (ANIM_MS * 1000));
            setOffset(originalOffset + (target - originalOffset) * progress ** 3);
            if (progress < 1) {
                sourceId = this._timeoutAdd(GLib.PRIORITY_DEFAULT, SLIDE_FRAME_MS, tick);
            } else {
                try {
                    if (!win.minimized) {
                        Main.wm.skipNextEffect(actor);
                        win.minimize();
                    }
                } finally {
                    cleanup();
                }
            }
            return GLib.SOURCE_REMOVE;
        };
        tick();
    }

    private _resolveApp(appId: string): Shell.App | null {
        const context = Shell.AppSystem.get_default();
        const raw = appId.trim();
        const candidates = [
            raw,
            raw.endsWith('.desktop') ? raw : `${raw}.desktop`,
            raw.replace(/\.desktop$/i, ''),
        ];

        for (const id of candidates) {
            const app = context.lookup_app(id);
            if (app)
                return app;
        }

        const desktopId = raw.endsWith('.desktop') ? raw : `${raw}.desktop`;
        const info = GioUnix.DesktopAppInfo.new(desktopId);
        if (info) {
            const id = info.get_id();
            if (id) {
                const app = context.lookup_app(id);
                if (app)
                    return app;
            }
        }
        return null;
    }

    private _normalizeAppId(appId: string): string {
        return appId.trim().replace(/\.desktop$/i, '').toLowerCase();
    }

    private _idleAdd(priority: number, callback: () => boolean): number {
        let sourceId = 0;
        sourceId = GLib.idle_add(priority, () => {
            this._sourceIds.delete(sourceId);
            return callback();
        });
        this._sourceIds.add(sourceId);
        return sourceId;
    }

    private _timeoutAdd(priority: number, intervalMs: number, callback: () => boolean): number {
        let sourceId = 0;
        sourceId = GLib.timeout_add(priority, intervalMs, () => {
            this._sourceIds.delete(sourceId);
            return callback();
        });
        this._sourceIds.add(sourceId);
        return sourceId;
    }

    private _removeSource(sourceId: number): void {
        if (!this._sourceIds.has(sourceId))
            return;
        this._sourceIds.delete(sourceId);
        GLib.Source.remove(sourceId);
    }

    private _clearSources(): void {
        for (const sourceId of this._sourceIds)
            GLib.Source.remove(sourceId);
        this._sourceIds.clear();
    }

    private _clearPending(): void {
        if (this._pending) {
            this._removeSource(this._pending.timeoutId);
            this._removeSource(this._pending.checkId);
        }
        this._pending = null;
    }
}
