#!/usr/bin/env python3
"""Build the modules of the dimension-8 sphere-packing move in import order, up to WORKERS (default 3) at a time,
each once its imports among the list are built.

Reads the module list that `scripts/sp_dim8_move.py` prints (stdin), builds each through `scripts/lean_queue.sh` (pool "v",
one compile at a time, so the machine is not run out of memory), skips a module whose imports among the list failed or
were skipped, and prints one line per module: `ok`, `FAIL` (with the first error lines) or `skip` (with the failed import).
Nothing is written to disk but the build outputs in .lake/build, except with --fix: a module that fails with
`Type mismatch: After simplification` is then given to `scripts/sp_simpa_fix.py` (which edits it in place, `using` ->
`using!`, each line marked `-- PORT:`) and built once more.

Usage: python3 scripts/sp_dim8_move.py | python3 scripts/sp_dim8_build.py [--from MODULE] [--fix]
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mods = [l.strip() for l in sys.stdin if l.strip() and not l.startswith("#")]
start = sys.argv[sys.argv.index("--from") + 1] if "--from" in sys.argv else None
FIX = "--fix" in sys.argv
mset = set(mods)


def imports(m):
    path = os.path.join(ROOT, m.replace(".", "/") + ".lean")
    return [i for i in re.findall(r"^import (\S+)", open(path).read(), re.M) if i in mset]


def olean(m):
    return os.path.join(ROOT, ".lake/build/lib/lean", m.replace(".", "/") + ".olean")


def current(m):
    """The module's .olean is newer than its source and than the .olean of each of its imports in the list. A quick
    test only, so that a rerun does not call lake on each built module; the closing `lake build` checks the hashes."""
    o = olean(m)
    if not os.path.exists(o):
        return False
    t = os.path.getmtime(o)
    if t < os.path.getmtime(os.path.join(ROOT, m.replace(".", "/") + ".lean")):
        return False
    return all(os.path.exists(olean(i)) and os.path.getmtime(olean(i)) <= t for i in deps[m])


bad = {}
done = set()
started = start is None
todo = []
for m in mods:
    if not started:
        started = m == start
        if not started:
            done.add(m)  # before --from: built in an earlier run
            continue
    todo.append(m)
num = {m: n for n, m in enumerate(mods, 1)}
deps = {m: imports(m) for m in todo}
WORKERS = int(os.environ.get("WORKERS", "3"))
running = {}
import time, tempfile
while todo or running:
    for m in list(running):
        r, fh, stage = running[m]
        if r.poll() is not None:
            fh.seek(0)
            out = fh.read().decode(errors="replace")
            fh.close()
            del running[m]
            if stage == "fix":  # the fixer has edited the file: build it once more
                print(f"{num[m]:3} fix  {m}: {out.strip().split(': ', 1)[-1]}", flush=True)
                fh = tempfile.TemporaryFile()
                running[m] = (subprocess.Popen(["sh", "scripts/lean_queue.sh", m], cwd=ROOT, stdout=fh,
                                               stderr=subprocess.STDOUT), fh, "rebuild")
                continue
            if r.returncode == 0 and "error:" not in out:
                done.add(m)
                print(f"{num[m]:3} ok   {m}", flush=True)
            elif FIX and stage == "build" and "After simplification" in out:
                fh = tempfile.TemporaryFile()
                running[m] = (subprocess.Popen([sys.executable, "scripts/sp_simpa_fix.py", m.replace(".", "/") + ".lean"],
                                               cwd=ROOT, stdout=fh, stderr=subprocess.STDOUT), fh, "fix")
            else:
                bad[m] = "fail"
                print(f"{num[m]:3} FAIL {m}", flush=True)
                for e in [l for l in out.split("\n") if "error" in l][:6]:
                    print("       " + e[:300], flush=True)
    for m in list(todo):
        if len(running) >= WORKERS:
            break
        dead = [i for i in deps[m] if i in bad]
        if dead:
            bad[m] = "skip"
            todo.remove(m)
            print(f"{num[m]:3} skip {m}  (imports {dead[0]})", flush=True)
            continue
        if all(i in done for i in deps[m]):
            todo.remove(m)
            if current(m):  # built since its source and its imports' builds last changed: no lake call
                done.add(m)
                print(f"{num[m]:3} ok   {m}  (up to date)", flush=True)
                continue
            fh = tempfile.TemporaryFile()  # the build's output, unnamed and gone when closed
            running[m] = (subprocess.Popen(["sh", "scripts/lean_queue.sh", m], cwd=ROOT, stdout=fh,
                                           stderr=subprocess.STDOUT), fh, "build")
    time.sleep(2)
print(f"# done: {sum(1 for v in bad.values() if v == 'fail')} failed, {sum(1 for v in bad.values() if v == 'skip')} skipped, "
      f"{len(done)} built", flush=True)
