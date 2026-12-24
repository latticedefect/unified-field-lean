#!/usr/bin/python3
"""build.py K LIMIT_MB IDLE STEM...: build the closures of the named inputs' statement files in Vendor/FLT, K modules at a time.

The driver of ../../alpoge_zeros_port/tools/build.py, for the FLT closure laid out by layout.py. Lake has no job flag, so each
round asks Lake to build at most K modules whose imports are all built, under ../../alpoge_zeros_port/tools/sysguard.sh,
which stops the round if the machine's available memory falls under LIMIT_MB. A module that fails is set aside until its
file changes (a repair made while the driver runs is picked up); the modules that import it wait. With nothing ready, the
driver waits for a set-aside file to change, and stops after IDLE seconds of that, or when nothing is left.

STEM: an input, as in ../scratch/fetch/per_input.tsv; its closure is that of Vendor.FLT.Theorems.Thm_<STEM> within the
modules of ../build/order.txt. With no STEM, every module of order.txt. State: ../build/build_log.tsv (module, status,
seconds, round) and ../build/build_errors/<module>.txt. Run from the repository root.

A laid-out file not yet built is kept as `<path>.lean.wait` (park.py), so that neither Lake's `Vendor` glob nor
scripts/mk_roots.sh sees it; the driver renames the files of a round to `.lean` before it builds them, and a file that fails
back to `.lean.wait`."""
import os, re, subprocess, sys, time

K = int(sys.argv[1])
LIMIT = sys.argv[2]
IDLE = int(sys.argv[3])
STEMS = sys.argv[4:]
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


def deps_of(m):
    return [g.group(1) for g in map(imp.match, open(src(m), encoding='utf-8')) if g and g.group(1) in OURS]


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


done_re = re.compile(r'[✔⚠] \[\d+/\d+\] Built (\S+)')
fail_re = re.compile(r'✖ \[\d+/\d+\] Building (\S+)')
aside, idle_since, rnd, t_all = {}, time.time(), 0, time.time()
print(f'{len(order)} modules wanted, {sum(m in built for m in order)} built already', flush=True)
while True:
    ready = []
    for m in order:
        if m in built or (m in aside and os.path.getmtime(src(m)) <= aside[m]):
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
    for m in ready:
        if not os.path.exists(path(m)):
            os.rename(path(m) + '.wait', path(m))
    t0 = time.time()
    p = subprocess.run(['sh', GUARD, LIMIT, '3600', 'lake', 'build'] + ready, capture_output=True, text=True)
    secs = time.time() - t0
    out = p.stdout + p.stderr
    if 'STOPPED' in out:
        for m in ready:
            if m not in built and os.path.exists(path(m)):
                os.rename(path(m), path(m) + '.wait')
        print(f'round {rnd}: stopped by the memory guard; batch {ready}', flush=True)
        sys.exit(2)
    ok = set(done_re.findall(out))
    for m in ready:
        if m in ok or p.returncode == 0:
            built.add(m)
            aside.pop(m, None)
            log(m, 'built', secs, rnd)
        else:
            os.rename(path(m), path(m) + '.wait')
            aside[m] = os.path.getmtime(path(m) + '.wait')
            open(os.path.join(ERR, m + '.txt'), 'w').write(out)
            log(m, 'failed', secs, rnd)
    pk = re.search(r'guard: lowest available (\d+) MB', out)
    print(f'round {rnd}: {len(ready)} tried, {sum(m in built for m in ready)} built, '
          f'{sum(m in built for m in order)}/{len(order)} built, {len(aside)} set aside, {secs:.0f} s, '
          f'lowest available {pk.group(1) if pk else "?"} MB, {time.time() - t_all:.0f} s total', flush=True)

left = [m for m in order if m not in built]
print(f'done: {sum(m in built for m in order)}/{len(order)} built, {len(aside)} failed: {sorted(aside)[:20]}, '
      f'{len(left) - len(aside)} waiting on them, {time.time() - t_all:.0f} s', flush=True)
