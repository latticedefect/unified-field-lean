#!/usr/bin/python3
"""build.py [K] [LIMIT_MB] [ROUNDS]: build the port's cone with Lake, a few modules at a time.

Lake has no job flag, so a target with many unbuilt modules in its closure starts one Lean process per core. This driver
keeps that bounded: each round it asks Lake to build at most K modules whose imports are all built already, so at most K
Lean processes run, and the round runs under sysguard.sh, which stops it if the machine's available memory falls under
LIMIT_MB.

A module that fails is set aside until its source file changes: a repair made while the driver runs is picked up in the
next round, and the modules that import it wait for it. After a round with a failure the driver runs repair.py, which
applies the repairs of known patterns. When no module is ready but some are set aside, it waits for one of their files to
change; it stops after IDLE seconds of that (default three hours), when nothing is left, or after ROUNDS rounds.

State is in build_log.tsv (module, status, seconds, round): `built`, `failed` (Lake's output of that round is in
build_errors/<module>.txt) or `blocked` (an import of it is not built). A rerun skips the built modules and retries the
rest. Run from the repository root.
"""
import os, re, subprocess, sys, time

K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
LIMIT = sys.argv[2] if len(sys.argv) > 2 else '5000'
ROUNDS = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
IDLE = int(sys.argv[4]) if len(sys.argv) > 4 else 3 * 3600
HERE = 'intake/raw/plans_2026-12-23/alpoge_zeros_port'
REPAIR = os.path.join(HERE, 'tools', 'repair.py')
SRC = 'Ports/AlpogeZeros'
GUARD = os.path.join(HERE, 'tools', 'sysguard.sh')
LOG = os.path.join(HERE, 'build_log.tsv')
ERR = os.path.join(HERE, 'build_errors')
os.makedirs(ERR, exist_ok=True)

imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(AlpogeZeros\.[\w.]+)')
order = ['AlpogeZeros.' + m for m in open(os.path.join(HERE, 'cone.txt')).read().split()]

def path(m):
    return os.path.join(SRC, *m.split('.')) + '.lean'

SHARED = [os.path.join(SRC, 'AlpogeZeros', 'PortShim.lean')]

def stamp(m):
    # a set-aside module is retried when its file changes, or the shim or a backport does
    files = [path(m)] + SHARED + [os.path.join(dp, f) for dp, _, fs in os.walk(os.path.join(SRC, 'AlpogeZeros', 'Backport'))
                                  for f in fs if f.endswith('.lean')]
    return max(os.path.getmtime(f) for f in files)

CONE = set(order)

def deps_of(m):
    # imports inside the cone; the shim and the backports are outside it and Lake builds them with their first user
    return [g.group(1) for g in map(imp.match, open(path(m), encoding='utf-8')) if g and g.group(1) in CONE]

built = set()
if os.path.exists(LOG):
    for line in open(LOG):
        m, s = line.split('\t')[:2]
        if s == 'built':
            built.add(m)
        elif s == 'failed':         # a later failure (after a change to the module) supersedes an earlier build
            built.discard(m)

def log(m, s, secs, rnd):
    with open(LOG, 'a') as f:
        f.write(f'{m}\t{s}\t{secs:.0f}\t{rnd}\n')

done_re = re.compile(r'[✔⚠] \[\d+/\d+\] Built (\S+)')
fail_re = re.compile(r'✖ \[\d+/\d+\] Building (\S+)')

aside = {}                          # module -> mtime of its source when it failed in this run
idle_since = time.time()
rnd = 0
t_all = time.time()
while rnd < ROUNDS:
    ready = []
    for m in order:
        if m in built:
            continue
        if m in aside and stamp(m) <= aside[m]:
            continue
        if all(d in built for d in deps_of(m)):
            ready.append(m)
            if len(ready) == K:
                break
    if not ready:
        if not aside or time.time() - idle_since > IDLE:
            break
        time.sleep(20)
        continue
    idle_since = time.time()
    rnd += 1
    t0 = time.time()
    p = subprocess.run(['sh', GUARD, LIMIT, '3600', 'lake', 'build'] + ready, capture_output=True, text=True)
    secs = time.time() - t0
    out = p.stdout + p.stderr
    if 'STOPPED' in out:
        print(f'round {rnd}: stopped by the memory guard; batch {ready}', flush=True)
        sys.exit(2)
    ok, bad = set(done_re.findall(out)), set(fail_re.findall(out))
    for m in ready:
        # Lake prints nothing for a module already up to date, so a module is built unless Lake reports it failed; a
        # failure with no module named (a configuration error, say) counts against the whole round
        # built only if Lake says so or the whole round succeeded (a failed import outside the cone, e.g. a Mathlib
        # module missing at our pin, is reported for that import, not for m)
        if m in ok or p.returncode == 0:
            built.add(m)
            aside.pop(m, None)
            log(m, 'built', secs, rnd)
        else:
            aside[m] = stamp(m)
            with open(os.path.join(ERR, m + '.txt'), 'w') as f:
                f.write(out)
            log(m, 'failed', secs, rnd)
    if any(m not in built for m in ready):
        r = subprocess.run(['/usr/bin/python3', '-I', REPAIR], capture_output=True, text=True)
        for line in (r.stdout + r.stderr).splitlines():
            if not line.startswith('0 files'):
                print('  repair:', line, flush=True)
    pk = re.search(r'guard: lowest available (\d+) MB', out)
    print(f'round {rnd}: {len(ready)} tried, {sum(m in built for m in ready)} built, {len(built)}/{len(order)} built, '
          f'{len(aside)} set aside, {secs:.0f} s, lowest available {pk.group(1) if pk else "?"} MB, '
          f'{time.time() - t_all:.0f} s total', flush=True)

blocked = [m for m in order if m not in built and m not in aside]
if rnd < ROUNDS:
    for m in blocked:
        log(m, 'blocked', 0, rnd)
print(f'done: {len(built)} built, {len(aside)} failed, {len(blocked)} blocked, {time.time() - t_all:.0f} s', flush=True)
