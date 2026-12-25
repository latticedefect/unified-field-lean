#!/usr/bin/env python3
"""Build the modules of the dimension-8 sphere-packing move, one at a time, in import order.

Reads the module list that `scripts/sp_dim8_move.py` prints (stdin), builds each through `scripts/lean_queue.sh` (pool "v",
one compile at a time, so the machine is not run out of memory), skips a module whose imports among the list failed or
were skipped, and prints one line per module: `ok`, `FAIL` (with the first error lines) or `skip` (with the failed import).
Nothing is written to disk but the build outputs in .lake/build.

Usage: python3 scripts/sp_dim8_move.py | python3 scripts/sp_dim8_build.py [--from MODULE]
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mods = [l.strip() for l in sys.stdin if l.strip() and not l.startswith("#")]
start = sys.argv[sys.argv.index("--from") + 1] if "--from" in sys.argv else None
mset = set(mods)


def imports(m):
    path = os.path.join(ROOT, m.replace(".", "/") + ".lean")
    return [i for i in re.findall(r"^import (\S+)", open(path).read(), re.M) if i in mset]


bad = {}
started = start is None
for n, m in enumerate(mods, 1):
    if not started:
        started = m == start
        if not started:
            continue
    dead = [i for i in imports(m) if i in bad]
    if dead:
        bad[m] = "skip"
        print(f"{n:3} skip {m}  (imports {dead[0]})", flush=True)
        continue
    r = subprocess.run(["sh", "scripts/lean_queue.sh", m], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode == 0 and "error:" not in out:
        print(f"{n:3} ok   {m}", flush=True)
    else:
        bad[m] = "fail"
        errs = [l for l in out.split("\n") if "error" in l][:6]
        print(f"{n:3} FAIL {m}", flush=True)
        for e in errs:
            print("       " + e[:300], flush=True)
print(f"# done: {sum(1 for v in bad.values() if v == 'fail')} failed, {sum(1 for v in bad.values() if v == 'skip')} skipped, "
      f"{len(mods) - len(bad)} built", flush=True)
