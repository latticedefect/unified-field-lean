#!/usr/bin/python3
"""build.py [K] [LIMIT_MB] [ROUNDS]: build the port's cone with Lake, a few modules at a time.

Lake has no job flag, so a target with many unbuilt modules in its closure starts one Lean process per core. This driver
keeps that bounded: each round it asks Lake to build at most K modules whose imports are all built already, so at most K
Lean processes run, and the round runs under sysguard.sh, which stops it if the machine's available memory falls under
LIMIT_MB.

A module that fails is set aside until its source file changes: a repair made while the driver runs is picked up in the
next round, and the modules that import it wait for it. The driver stops when no module is ready, or after ROUNDS rounds.

State is in build_log.tsv (module, status, seconds, round): `built`, `failed` (Lake's output of that round is in
build_errors/<module>.txt) or `blocked` (an import of it is not built). A rerun skips the built modules and retries the
rest. Run from the repository root.
"""
import os, re, subprocess, sys, time

K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
LIMIT = sys.argv[2] if len(sys.argv) > 2 else '5000'
ROUNDS = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
HERE = 'intake/raw/plans_2026-12-23/alpoge_zeros_port'
SRC = 'Ports/AlpogeZeros'
GUARD = os.path.join(HERE, 'tools', 'sysguard.sh')
LOG = os.path.join(HERE, 'build_log.tsv')
ERR = os.path.join(HERE, 'build_errors')
os.makedirs(ERR, exist_ok=True)

imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(AlpogeZeros\.[\w.]+)')
order = ['AlpogeZeros.' + m for m in open(os.path.join(HERE, 'cone.txt')).read().split()]

def path(m):
    return os.path.join(SRC, *m.split('.')) + '.lean'

def deps_of(m):
    return [g.group(1) for g in map(imp.match, open(path(m), encoding='utf-8')) if g]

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
rnd = 0
t_all = time.time()
while rnd < ROUNDS:
    ready = []
    for m in order:
        if m in built:
            continue
        if m in aside and os.path.getmtime(path(m)) <= aside[m]:
            continue
        if all(d in built for d in deps_of(m)):
            ready.append(m)
            if len(ready) == K:
                break
    if not ready:
        break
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
        if m in ok or (m not in bad and (p.returncode == 0 or bad)):
            built.add(m)
            aside.pop(m, None)
            log(m, 'built', secs, rnd)
        else:
            aside[m] = os.path.getmtime(path(m))
            with open(os.path.join(ERR, m + '.txt'), 'w') as f:
                f.write(out)
            log(m, 'failed', secs, rnd)
    pk = re.search(r'guard: lowest available (\d+) MB', out)
    print(f'round {rnd}: {len(ready)} tried, {sum(m in built for m in ready)} built, {len(built)}/{len(order)} built, '
          f'{len(aside)} set aside, {secs:.0f} s, lowest available {pk.group(1) if pk else "?"} MB, '
          f'{time.time() - t_all:.0f} s total', flush=True)

blocked = [m for m in order if m not in built and m not in aside]
if rnd < ROUNDS:
    for m in blocked:
        log(m, 'blocked', 0, rnd)
print(f'done: {len(built)} built, {len(aside)} failed, {len(blocked)} blocked, {time.time() - t_all:.0f} s', flush=True)
