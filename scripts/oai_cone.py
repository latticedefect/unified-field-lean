"""Builds the import cone of root modules of Ports/OpenaiErh through scripts/lean_queue.sh, one module per call, two calls
at a time, in import order. A module whose compile fails blocks the modules that import it; when its source is edited, a new
run picks it up again. Nothing is written into the port's folders: progress and Lean's errors go to stdout.
Usage (repository root):  /opt/homebrew/bin/python3 -I scripts/oai_cone.py [--list] <root module>...
  e.g.  … scripts/oai_cone.py OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
--list prints the modules without a compiled .olean and stops.
"""
import concurrent.futures as cf, os, re, subprocess, sys, time
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
SRC = os.path.join(ROOT, 'Ports', 'OpenaiErh')
OUT = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(OAI\.\S+)')
args = sys.argv[1:]
only_list = '--list' in args
roots = [a for a in args if a != '--list']
def src(m): return os.path.join(SRC, *m.split('.')) + '.lean'
def olean(m): return os.path.join(OUT, *m.split('.')) + '.olean'
deps, order = {}, []
def visit(m):
    if m in deps: return
    deps[m] = [x.group(1) for x in map(IMP.match, open(src(m), encoding='utf-8')) if x]
    for d in deps[m]: visit(d)
    order.append(m)
sys.setrecursionlimit(20000)
for r in roots: visit(r)
def fresh(m): return os.path.exists(olean(m)) and os.path.getmtime(olean(m)) >= os.path.getmtime(src(m))
done = set()
for m in order:
    if fresh(m) and all(d in done for d in deps[m]): done.add(m)
print(f'{len(order)} modules in the cone, {len(done)} built', flush=True)
if only_list:
    print('\n'.join(m for m in order if m not in done)); sys.exit(0)
def build(m):
    t = time.time()
    r = subprocess.run(['sh', 'scripts/lean_queue.sh', m], cwd=ROOT, capture_output=True, text=True)
    return m, r.returncode, r.stdout + r.stderr, time.time() - t
failed, running = set(), {}
with cf.ThreadPoolExecutor(2) as ex:
    while True:
        for m in order:
            if len(running) >= 2: break
            if m in done or m in failed or m in running.values(): continue
            if all(d in done for d in deps[m]): running[ex.submit(build, m)] = m
        if not running: break
        for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
            m, code, out, dt = f.result(); del running[f]
            if code == 0 and os.path.exists(olean(m)):
                done.add(m); print(f'ok   {len(done)}/{len(order)} {m} {dt:.0f}s', flush=True)
            else:
                failed.add(m); lines = out.splitlines()
                print(f'FAIL {m} exit {code} {dt:.0f}s\n' + '\n'.join(lines[-150:]), flush=True)
blocked = [m for m in order if m not in done and m not in failed]
print(f'END {len(done)}/{len(order)} built, {len(failed)} failed: {sorted(failed)}, {len(blocked)} blocked', flush=True)
sys.exit(1 if failed else 0)
