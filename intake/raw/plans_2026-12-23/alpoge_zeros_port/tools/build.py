#!/usr/bin/python3
"""build.py [K] [LIMIT_MB] [ROUNDS]: build the port's cone with Lake, a few modules at a time.

Lake has no job flag, so a target with many unbuilt modules in its closure starts one Lean process per core. This driver
keeps that bounded: each round it asks Lake to build at most K modules whose imports are all built already, so at most K
Lean processes run, and the round runs under ../../kronecker_fill/guard.sh with a resident-memory limit of LIMIT_MB.

State is in build_log.tsv (module, status, seconds, round): `built`, `failed` (its error is in build_errors/<module>.txt) or
`blocked` (an import failed). A rerun skips the built modules and retries the rest. Run from the repository root.
"""
import os, re, subprocess, sys, time

K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
LIMIT = sys.argv[2] if len(sys.argv) > 2 else '24000'
ROUNDS = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
HERE = 'intake/raw/plans_2026-12-23/alpoge_zeros_port'
SRC = 'Ports/AlpogeZeros'
GUARD = 'intake/raw/plans_2026-12-23/kronecker_fill/guard.sh'
LOG = os.path.join(HERE, 'build_log.tsv')
ERR = os.path.join(HERE, 'build_errors')
os.makedirs(ERR, exist_ok=True)

imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(AlpogeZeros\.[\w.]+)')
order = ['AlpogeZeros.' + m for m in open(os.path.join(HERE, 'cone.txt')).read().split()]
deps = {}
for m in order:
    path = os.path.join(SRC, *m.split('.')) + '.lean'
    deps[m] = [g.group(1) for g in map(imp.match, open(path, encoding='utf-8')) if g]

status = {}
if os.path.exists(LOG):
    for line in open(LOG):
        m, s = line.split('\t')[:2]
        status[m] = s
built = {m for m, s in status.items() if s == 'built'}

def log(m, s, secs, rnd):
    status[m] = s
    with open(LOG, 'a') as f:
        f.write(f'{m}\t{s}\t{secs:.0f}\t{rnd}\n')

err_line = re.compile(r'^error: (\S+\.lean):(\d+):(\d+): (.*)')
done_re = re.compile(r'[✔⚠] \[\d+/\d+\] Built (\S+)')
fail_re = re.compile(r'✖ \[\d+/\d+\] Building (\S+)')

rnd = 0
t_all = time.time()
while True:
    # every module not built, not failed in this run, whose imports are all built
    ready = [m for m in order if m not in built and status.get(m) != 'failed_this_run'
             and all(d in built for d in deps[m])]
    if not ready or rnd >= ROUNDS:
        break
    batch = ready[:K]
    rnd += 1
    t0 = time.time()
    p = subprocess.run(['sh', GUARD, LIMIT, '3600', 'lake', 'build'] + batch,
                       capture_output=True, text=True)
    secs = time.time() - t0
    out = p.stdout + p.stderr
    ok = set(done_re.findall(out))
    bad = set(fail_re.findall(out))
    if 'guard: ' in out and 'STOPPED' in out:
        print(f'round {rnd}: stopped by the memory guard ({out.strip().splitlines()[-1]}); batch {batch}', flush=True)
        sys.exit(2)
    for m in batch:
        if m in ok or (p.returncode == 0 and m not in bad):
            built.add(m)
            log(m, 'built', secs, rnd)
        else:
            status[m] = 'failed_this_run'
            with open(os.path.join(ERR, m + '.txt'), 'w') as f:
                f.write(out)
            log(m, 'failed', secs, rnd)
    nb = len(built)
    pk = re.search(r'guard: peak (\d+) MB', out)
    peak = pk.group(1) if pk else '?'
    print(f'round {rnd}: {len(batch)} tried, {sum(m in built for m in batch)} built, {nb}/{len(order)} built in all, '
          f'{secs:.0f} s, peak {peak} MB, {time.time() - t_all:.0f} s total', flush=True)

blocked = [m for m in order if m not in built and status.get(m) != 'failed_this_run'
           and rnd < ROUNDS]
for m in blocked:
    log(m, 'blocked', 0, rnd)
print(f'done: {len(built)} built, {sum(1 for m in order if status.get(m) == "failed_this_run")} failed, '
      f'{len(blocked)} blocked, {time.time() - t_all:.0f} s', flush=True)
