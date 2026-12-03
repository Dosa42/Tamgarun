#!/usr/bin/env python3
"""fh_run.py - runs one tools/full_harness.sh step ON THE A8: CPU pin, own process group, wall-clock timeout.

Needs only python3 (no util-linux taskset, no coreutils timeout; BusyBox userland is enough).
  fh_run.py CPU|- TIMEOUT_S PGIDFILE cmd [args...]
    - CPU: pins this process with os.sched_setaffinity before the child starts (the child inherits the mask) and
      checks the mask; '-' = unpinned. A failed pin is exit 125 (nothing runs).
    - the child runs in a new session, so it and everything it starts share one process group; its id is appended to
      PGIDFILE ('-' = none).
    - on expiry: SIGTERM to the whole group, 10 s grace, SIGKILL; exit 124. SIGTERM/SIGINT/SIGHUP to fh_run: same
      group kill, exit 130.
    - after the child exits (normally or not): any process still in the group (a background child left behind) is
      listed and killed; the exit code stays the child's.
  fh_run.py --leftovers PGIDFILE [--kill]
    - lists live processes whose process group is in PGIDFILE, or whose command line is a harness substep
      ('full_harness.sh --sub'); exit 1 when any is found (after killing them with --kill).
Exit codes: child's code; 124 timeout; 125 pin failed; 127 command not found; 130 stopped by signal.
"""
import os, signal, subprocess, sys, time


def procs():
    """(pid, pgrp, state, cmdline) of every live process (from /proc)."""
    out = []
    for d in os.listdir("/proc"):
        if not d.isdigit(): continue
        try:
            st = open(f"/proc/{d}/stat").read()
            f = st[st.rindex(")") + 2:].split()
            cmd = open(f"/proc/{d}/cmdline", "rb").read().replace(b"\0", b" ").decode(errors="replace").strip()
        except (OSError, ValueError):
            continue
        out.append((int(d), int(f[2]), f[0], cmd))
    return out


def members(pg):
    return [p for p in procs() if p[1] == pg and p[2] != "Z" and p[0] != os.getpid()]


def kill_group(pg, child=None):
    for sig, grace in ((signal.SIGTERM, 10.0), (signal.SIGKILL, 5.0)):
        try: os.killpg(pg, sig)
        except ProcessLookupError: return True
        except PermissionError: pass
        t = time.time() + grace
        while time.time() < t:
            if child is not None: child.poll()
            if not members(pg): return True
            time.sleep(0.2)
    return not members(pg)


def leftovers(pgfile, kill):
    pgs = set()
    if os.path.exists(pgfile):
        pgs = {int(x) for x in open(pgfile).read().split() if x.isdigit()}
    me = {os.getpid(), os.getppid()}
    live = [p for p in procs() if p[2] != "Z" and p[0] not in me and (p[1] in pgs or "full_harness.sh --sub" in p[3])]
    for pid, pg, st, cmd in live:
        print(f"leftover pid {pid} pgid {pg} state {st}: {cmd[:160]}")
    if live and kill:
        for pg in sorted({p[1] for p in live}):
            print(f"killing process group {pg}: {'gone' if kill_group(pg) else 'STILL ALIVE'}")
    print(f"leftovers: {len(live)} process(es)")
    return 1 if live else 0


def main():
    a = sys.argv[1:]
    if a and a[0] == "--leftovers":
        return leftovers(a[1], "--kill" in a[2:])
    if len(a) < 4: sys.exit(__doc__)
    cpu, to, pgfile, cmd = a[0], float(a[1]), a[2], a[3:]
    if cpu != "-":
        c = int(cpu)
        try:
            os.sched_setaffinity(0, {c})
        except OSError as e:
            print(f"# fh_run: cannot pin to cpu{c}: {e}", flush=True); return 125
        got = os.sched_getaffinity(0)
        if got != {c}:
            print(f"# fh_run: affinity is {sorted(got)}, not cpu{c}", flush=True); return 125
        print(f"# fh_run: affinity {sorted(got)} (sched_setaffinity, inherited by the step)", flush=True)
    try:
        p = subprocess.Popen(cmd, start_new_session=True)
    except FileNotFoundError:
        print(f"# fh_run: command not found: {cmd[0]}", flush=True); return 127
    pg = p.pid
    if pgfile != "-":
        with open(pgfile, "a") as f: f.write(f"{pg}\n")
    stop = []
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, lambda n, _f: stop.append(n))
    deadline = time.time() + to
    rc = None
    while rc is None:
        rc = p.poll()
        if rc is not None: break
        if stop:
            print(f"# fh_run: signal {stop[0]}: killing process group {pg}", flush=True)
            kill_group(pg, p); p.wait(); rc = 130; break
        if time.time() >= deadline:
            print(f"# fh_run: TIMEOUT after {to:.0f}s: SIGTERM to process group {pg} (SIGKILL after 10 s)", flush=True)
            ok = kill_group(pg, p); p.wait(); rc = 124
            print(f"# fh_run: process group {pg} {'gone' if ok else 'STILL ALIVE after SIGKILL'}", flush=True)
            break
        time.sleep(0.5)
    left = members(pg)
    if left:
        for pid, _, st, c in left: print(f"# fh_run: leftover pid {pid} state {st}: {c[:160]}", flush=True)
        print(f"# fh_run: leftovers in group {pg} {'killed' if kill_group(pg) else 'STILL ALIVE'}", flush=True)
    return rc if rc >= 0 else 128 - rc


if __name__ == "__main__":
    sys.exit(main())
