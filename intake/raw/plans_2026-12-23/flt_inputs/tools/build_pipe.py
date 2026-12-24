#!/usr/bin/python3
"""build_pipe.py W LIMIT_MB STEM...: build.py without rounds. Up to W `lake build <module>` calls run at once, each on one
module whose imports are all built, each under ../../alpoge_zeros_port/tools/sysguard.sh with floor LIMIT_MB; as soon as one
ends, the next ready module starts, so a slow module holds up only its own slot. A module that fails is parked again
(`.lean.wait`) and set aside until its file changes; one stopped by the memory guard is parked and retried, and no new call
starts for 60 s. State, as in build.py: ../build/build_log.tsv (module, status, seconds, `pipe`) and
../build/build_errors/<module>.txt. The driver stops when nothing is left, or when nothing is running and only set-aside
modules block the rest. One line per module goes to stdout. Run from the repository root."""
import os, re, subprocess, sys, threading, time

W, LIMIT, STEMS = int(sys.argv[1]), sys.argv[2], sys.argv[3:]
HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
GUARD = 'intake/raw/plans_2026-12-23/alpoge_zeros_port/tools/sysguard.sh'
LOG = os.path.join(HERE, 'build', 'build_log.tsv')
ERR = os.path.join(HERE, 'build', 'build_errors')
os.makedirs(ERR, exist_ok=True)
order = open(os.path.join(HERE, 'build', 'order.txt')).read().split()
OURS = set(order)
imp = re.compile(r'^import\s+(Vendor\.FLT\.\S+)')


def path(m):
    return os.path.join(*m.split('.')) + '.lean'


def src(m):
    p = path(m)
    return p if os.path.exists(p) else p + '.wait'


deps = {}


def deps_of(m):
    if m not in deps:
        deps[m] = [g.group(1) for g in map(imp.match, open(src(m), encoding='utf-8')) if g and g.group(1) in OURS]
    return deps[m]


if STEMS:
    want, todo = set(), ['Vendor.FLT.Theorems.Thm_' + s for s in STEMS]
    while todo:
        m = todo.pop()
        if m in want or m not in OURS:
            continue
        want.add(m)
        todo += deps_of(m)
    order = [m for m in order if m in want]

built = set()
for line in open(LOG):
    m, s = line.split('\t')[:2]
    (built.add if s == 'built' else built.discard)(m)

lock = threading.Lock()
inflight, aside = set(), {}
pause_until = [0.0]
t_all = time.time()
print(f'{len(order)} modules wanted, {sum(m in built for m in order)} built already, {W} at once', flush=True)


def log(m, s, secs):
    with open(LOG, 'a') as f:
        f.write(f'{m}\t{s}\t{secs:.0f}\tpipe\n')


def next_ready():
    for m in order:
        if m in built or m in inflight:
            continue
        if m in aside:
            if os.path.getmtime(src(m)) <= aside[m]:
                continue
            del aside[m]
            deps.pop(m, None)
        if all(d in built for d in deps_of(m)):
            return m
    return None


def worker():
    while True:
        with lock:
            if time.time() < pause_until[0]:
                m = 'WAIT'
            else:
                m = next_ready()
                if m is not None:
                    inflight.add(m)
                    if not os.path.exists(path(m)):
                        os.rename(path(m) + '.wait', path(m))
            left = [x for x in order if x not in built]
            blocked = all(x in aside or x in inflight or not all(d in built for d in deps_of(x)) for x in left)
            done = not left or (not inflight and blocked and m is None)
        if done:
            return
        if m is None or m == 'WAIT':
            time.sleep(5)
            continue
        t0 = time.time()
        p = subprocess.run(['sh', GUARD, LIMIT, '3600', 'lake', 'build', m], capture_output=True, text=True)
        secs = time.time() - t0
        out = p.stdout + p.stderr
        with lock:
            inflight.discard(m)
            if 'STOPPED' in out:
                os.rename(path(m), path(m) + '.wait')
                pause_until[0] = time.time() + 60
                print(f'guard stop: {m} parked, no new start for 60 s', flush=True)
            elif p.returncode == 0:
                built.add(m)
                log(m, 'built', secs)
                print(f'built {m[11:]} ({secs:.0f} s) {sum(x in built for x in order)}/{len(order)}, '
                      f'{len(inflight)} running, {len(aside)} set aside, {time.time() - t_all:.0f} s', flush=True)
            else:
                os.rename(path(m), path(m) + '.wait')
                aside[m] = os.path.getmtime(path(m) + '.wait')
                open(os.path.join(ERR, m + '.txt'), 'w').write(out)
                log(m, 'failed', secs)
                print(f'FAILED {m[11:]} ({secs:.0f} s), set aside', flush=True)


threads = [threading.Thread(target=worker) for _ in range(W)]
for i, t in enumerate(threads):
    t.start()
    time.sleep(2)
for t in threads:
    t.join()
left = [m for m in order if m not in built]
print(f'done: {sum(m in built for m in order)}/{len(order)} built, {len(aside)} failed: {sorted(aside)[:20]}, '
      f'{len(left) - len(aside)} waiting on them, {time.time() - t_all:.0f} s', flush=True)
