"""(Copy of oai_cone.py for Ports/AlpogeRow0b, Alpöge's Row0b statement cone, 2026-12-27.) Builds the import cone of root modules of Ports/AlpogeRow0b through scripts/lean_queue.sh, in import order: one lake call at a
time on at most BATCH modules whose imports are built (lake's start-up is most of the time of a small module). A module whose
compile fails blocks the modules that import it; it is tried again as soon as its source is edited, while the rest goes on.
Ends when nothing is left to try. Nothing is written into the port's folders: progress and Lean's errors go to stdout.
Usage (repository root):  /opt/homebrew/bin/python3 -I scripts/oai_cone.py [--list] [--batch N] <root module>...
  e.g.  … scripts/oai_cone.py OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
--list prints the modules without a compiled .olean and stops. N is 2 unless given, and at most 2 (2026-12-25: 4 at a
time ran the Mac out of memory). Each call runs inside scripts/memguard.sh; a call it stops is retried after a minute,
not counted as a failure.
"""
import os, re, subprocess, sys, time
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
SRC = os.path.join(ROOT, 'Ports', 'AlpogeRow0b')
OUT = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?((?:Development|Formalism|Lemmata|ReciprocityTheory)\.\S+)')
args = sys.argv[1:]
only_list = '--list' in args
if only_list: args.remove('--list')
BATCH = 2
if '--batch' in args:
    # Tom 2026-12-27: "raise to 12" ("or whatever"); at most 12 here, the run uses what memory allows
    i = args.index('--batch'); BATCH = min(12, max(1, int(args[i + 1]))); del args[i:i + 2]
def src(m): return os.path.join(SRC, *m.split('.')) + '.lean'
def olean(m): return os.path.join(OUT, *m.split('.')) + '.olean'
def imports(m): return [x.group(1) for x in map(IMP.match, open(src(m), encoding='utf-8')) if x]
deps, order = {}, []
def visit(m):
    if m in deps: return
    deps[m] = imports(m)
    for d in deps[m]: visit(d)
    order.append(m)
sys.setrecursionlimit(20000)
for r in args: visit(r)
def fresh(m): return os.path.exists(olean(m)) and os.path.getmtime(olean(m)) >= os.path.getmtime(src(m))
done = set()
for m in order:
    if fresh(m) and all(d in done for d in deps[m]): done.add(m)
print(f'{len(order)} modules in the cone, {len(done)} built', flush=True)
if only_list:
    print('\n'.join(m for m in order if m not in done)); sys.exit(0)
def said(out, m):
    """lake's lines about module m: from its own heading to the next module's."""
    keep, on = [], False
    for l in out.splitlines():
        if re.match(r'^[✖✔ℹ⚠]|^Some required|^Build completed', l): on = bool(re.search(r'\b' + re.escape(m) + r'(?![\w.])', l))
        if on and not l.startswith('trace:'): keep.append(l)
    return keep
failed, t0, calls = {}, time.time(), 0
while True:
    for m in [m for m in failed if os.path.getmtime(src(m)) > failed[m]]:
        del failed[m]
        for d in imports(m): visit(d)
        deps[m] = imports(m)
    group = [m for m in order if m not in done and m not in failed and all(d in done for d in deps[m])][:BATCH]
    if not group: break
    t = time.time(); calls += 1
    r = subprocess.run(['sh', 'scripts/lean_queue.sh'] + group, cwd=ROOT, capture_output=True, text=True, env={**os.environ, 'BATCH': '1'})
    out = r.stdout + r.stderr
    if r.returncode == 124 and 'memguard:' in out:
        print('PAUSE ' + next(l for l in out.splitlines() if l.startswith('memguard:')) + ': ' + ' '.join(group), flush=True)
        time.sleep(60); continue
    for m in group:
        if os.path.exists(olean(m)) and (r.returncode == 0 or fresh(m)): done.add(m)
        else:
            failed[m] = t; lines = said(out, m) or out.splitlines()[-40:]
            print(f'FAIL {m} exit {r.returncode}\n' + '\n'.join(lines[:120]), flush=True)
    print(f'{len(done)}/{len(order)} built, {len(failed)} failed, {time.time() - t:.0f}s, {(time.time() - t0) / 60:.0f} min: '
          + ' '.join(m.replace('OAI.NumberTheory.', '') for m in group), flush=True)
print(f'END {len(done)}/{len(order)} built, {len(failed)} failed: {sorted(failed)}, {len(order) - len(done) - len(failed)} blocked, '
      f'{calls} calls, {(time.time() - t0) / 60:.0f} min', flush=True)
sys.exit(1 if failed else 0)
