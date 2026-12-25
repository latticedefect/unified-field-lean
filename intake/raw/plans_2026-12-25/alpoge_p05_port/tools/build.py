#!/usr/bin/python3
"""build.py [IDLE_SECONDS]: build the port's cone with Lake ONE MODULE AT A TIME, in import order. Run from the
repository root, in the background:

    /usr/bin/python3 -I intake/raw/plans_2026-12-25/alpoge_p05_port/tools/build.py >> intake/raw/plans_2026-12-25/alpoge_p05_port/build_run.out 2>&1

Lake at our pin (v4.33.1, Lake 5.0.0) has no jobs option: a target with several unbuilt modules in its closure starts one
Lean process per ready module. So each round names one module whose imports in the cone are all built already, and Lake
then runs exactly one Lean process (Mathlib and `AlpogeZeros.PortShim` are built). Since a `lake build` costs about 7 s
before any Lean runs, a round may name a CHAIN of modules m1, …, mk (k ≤ MAXCHAIN) in which each m(i+1) imports m(i)
directly and has all its other imports built or earlier in the chain: Lake cannot start m(i+1) before m(i) is done, so
it still runs one Lean process at a time. Each round runs under `scripts/memguard.sh 1500 0 3600` (since the evening of 2026-12-25: two chains per round, so at
most two Lean processes at once; stops it under 1500 MB available or after an hour); a module memguard stops is rerun (set aside after 5 stops for its own size or time, never for the floor). Until 2026-12-25 afternoon the driver
also waited for 12 GB available before each round; Tom dropped that gate (it stalled the port).

A module that fails is set aside until its source file changes (a repair made while the driver runs is picked up), and
the modules that import it wait. After a failure the driver runs repair.py (known patterns, read off the error). When no
module is ready but some are set aside, it waits for one of their files to change, and stops after IDLE seconds of that
(default 4 hours), or when nothing is left.

State: build_log.tsv (module, status, seconds, round): `built`, `failed` (Lake's output in build_errors/<module>.txt),
`stopped` (memguard), `blocked`. A rerun skips the built modules and retries the rest. The file `STOP` in the record folder
makes the driver exit after the current round.
"""
import os, re, subprocess, sys, time

IDLE = int(sys.argv[1]) if len(sys.argv) > 1 else 4 * 3600
NEED_MB = 12000
HERE = 'intake/raw/plans_2026-12-25/alpoge_p05_port'
REPAIR = os.path.join(HERE, 'tools', 'repair.py')
SRC = 'Ports/AlpogeP05'
LOG = os.path.join(HERE, 'build_log.tsv')
ERR = os.path.join(HERE, 'build_errors')
STOP = os.path.join(HERE, 'STOP')
os.makedirs(ERR, exist_ok=True)

done_re = re.compile(r'[✔⚠] \[\d+/\d+\] Built (\S+)')
fail_re = re.compile(r'✖ \[\d+/\d+\] Building (\S+)')
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(AlpogeP05\.[\w.]+)')
order = ['AlpogeP05.' + m for m in open(os.path.join(HERE, 'cone.txt')).read().split()]
CONE = set(order)


def path(m):
    return os.path.join(SRC, *m.split('.')) + '.lean'


def stamp(m):
    files = [path(m)] + [os.path.join(dp, f) for dp, _, fs in os.walk(os.path.join(SRC, 'AlpogeP05', 'Backport'))
                         for f in fs if f.endswith('.lean')]
    return max(os.path.getmtime(f) for f in files if os.path.exists(f))


MAXCHAIN = 8
STOP_RETRIES = 5
stops = {}
_deps = {}


def deps_of(m):
    t = os.path.getmtime(path(m))
    if m not in _deps or _deps[m][0] != t:
        _deps[m] = (t, [g.group(1) for g in map(imp.match, open(path(m), encoding='utf-8')) if g and g.group(1) in CONE])
    return _deps[m][1]


def avail_mb():
    out = subprocess.run(['vm_stat'], capture_output=True, text=True).stdout
    ps = int(re.search(r'page size of (\d+)', out).group(1))
    s = 0
    for key in ('Pages free', 'Pages inactive', 'Pages speculative', 'Pages purgeable'):
        g = re.search(key + r':\s+(\d+)', out)
        if g:
            s += int(g.group(1))
    return s * ps // 1048576


built = set()
if os.path.exists(LOG):
    for line in open(LOG):
        m, s = line.split('\t')[:2]
        if s == 'built':
            built.add(m)
        elif s == 'failed':
            built.discard(m)


def log(m, s, secs, rnd):
    with open(LOG, 'a') as f:
        f.write(f'{m}\t{s}\t{secs:.0f}\t{rnd}\n')


aside = {}
idle_since = time.time()
rnd = 0
t_all = time.time()
while True:
    if os.path.exists(STOP):
        print('STOP file: exiting', flush=True)
        break
    def pick(excl):
        # a chain m1, ..., mk: m1 ready, each m(i+1) imports m(i) and has its other imports built or in the chain; none
        # of it in excl or importing anything in excl, so two chains in one call run at most two Lean processes
        head = None
        for m in order:
            if m in built or m in excl or (m in aside and stamp(m) <= aside[m]):
                continue
            if all(d in built for d in deps_of(m)):
                head = m
                break
        ch = [head] if head else []
        while head and len(ch) < MAXCHAIN:
            inb, nxt = set(ch), None
            for m in order:
                if m in built or m in inb or m in excl or (m in aside and stamp(m) <= aside[m]):
                    continue
                ds = deps_of(m)
                if ch[-1] in ds and all(d in built or d in inb for d in ds):
                    nxt = m
                    break
            if nxt is None:
                break
            ch.append(nxt)
        return ch
    chainA = pick(set())
    chainB = pick(set(chainA)) if chainA else []
    chains = [c for c in (chainA, chainB) if c]
    chain = chainA + chainB
    ready = chain[0] if chain else None
    if ready is None:
        if not aside or time.time() - idle_since > IDLE:
            break
        time.sleep(20)
        continue
    idle_since = time.time()
    waited = 0  # no memory gate before a round (Tom, 2026-12-25: it stalled the port); memguard's 1500 MB guard remains
    rnd += 1
    t0 = time.time()
    # 2026-12-25 evening: the guard Tom set (1500 MB, no cap per process, 3600 s); two chains per call, at most two Lean
    # processes at once
    p = subprocess.run(['sh', 'scripts/memguard.sh', '1500', '0', '3600', 'lake', 'build'] + chain,
                       capture_output=True, text=True, stdin=subprocess.DEVNULL)
    secs = time.time() - t0
    out = p.stdout + p.stderr
    guard = re.search(r'memguard: .*', out)
    ok = set(done_re.findall(out))
    # a module Lake reports failing with errors of its own (a module after it in the chain is never started)
    bad = {m for m in fail_re.findall(out) if m in CONE and ('error: ' + path(m)) in out.replace(path(m) + ':', 'error: ' + path(m) + ':')}
    stopped = p.returncode == 124 and guard and 'STOPPED' in guard.group(0)
    res = []
    for ch in chains:
     n0 = len(res)
     for i, m in enumerate(ch):
         if m in ok or (p.returncode == 0 and not stopped):
             built.add(m)
             aside.pop(m, None)
             log(m, 'built', secs / len(chain), rnd)
             res.append('built')
         elif stopped and all(c in built for c in ch[:i]):
             # the module it was compiling when memguard stopped it: rerun it (Tom, 2026-12-25), set aside only after
             # STOP_RETRIES stops in a row
             stops[m] = stops.get(m, 0) + 1
             with open(os.path.join(ERR, m + '.txt'), 'w') as f:
                 f.write(out)
             log(m, 'stopped', secs, rnd)
             # stopped by the machine's floor: always rerun; by its own size (cap) or the time limit: set aside after 5
             if 'available memory' not in guard.group(0) and stops[m] >= STOP_RETRIES:
                 aside[m] = stamp(m)
             res.append('STOPPED')
             time.sleep(15)
             break
         elif m in bad:
             aside[m] = stamp(m)
             with open(os.path.join(ERR, m + '.txt'), 'w') as f:
                 f.write(out)
             log(m, 'failed', secs, rnd)
             res.append('FAILED')
         else:
             res.append('not reached')
     res.extend(['not reached'] * (n0 + len(ch) - len(res)))
    if any(r in ('FAILED', 'STOPPED') for r in res):
        r = subprocess.run(['/usr/bin/python3', '-I', REPAIR], capture_output=True, text=True)
        for line in (r.stdout + r.stderr).splitlines():
            print('  repair:', line, flush=True)
    desc = ', '.join(f'{m.split(".")[-1]} {r if r != "built" else "built"}' for m, r in zip(chain, res))
    print(f'round {rnd}: {desc} {secs:.0f} s'
          f'{f" (waited {waited} s for memory)" if waited else ""}; {len(built)}/{len(order)} built, {len(aside)} set aside;'
          f' {guard.group(0) if guard else ""}; {time.time() - t_all:.0f} s total', flush=True)

blocked = [m for m in order if m not in built and m not in aside]
for m in blocked:
    log(m, 'blocked', 0, rnd)
print(f'done: {len(built)} built, {len(aside)} set aside, {len(blocked)} blocked, {time.time() - t_all:.0f} s', flush=True)
