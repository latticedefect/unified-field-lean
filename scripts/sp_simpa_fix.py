#!/usr/bin/env python3
"""For the sphere-packing moves: turn `simpa ... using e` into `simpa ... using! e` where Lean reports
`Type mismatch: After simplification` (from Lean 4.30, `simpa using` closes at reducible transparency; `using!` is the
default-transparency form). The same repair as the 2026-11-02 port's `fixsimpa.py`, run on the moved files in place.

Each pass compiles the file through `scripts/lean_queue.sh`, adds `!` to the `using` that follows each reported position,
and marks the line `-- PORT:`. Stops when a pass finds no such error, or after five passes. Nothing is written but the file.

Usage: python3 scripts/sp_simpa_fix.py path/to/File.lean [...]
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MARK = "  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)"


def errors(path):
    r = subprocess.run(["sh", "scripts/lean_queue.sh", path], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    pos = [(int(a), int(b)) for a, b in re.findall(re.escape(path) + r":(\d+):(\d+): error: Type mismatch: After simplification", out)]
    other = len(re.findall(re.escape(path) + r":\d+:\d+: error", out)) - len(pos)
    return pos, other


def fix(path):
    total = 0
    for _ in range(5):
        pos, other = errors(path)
        if not pos:
            return total, other
        lines = open(os.path.join(ROOT, path)).read().split("\n")
        offs = [0]
        for ln in lines:
            offs.append(offs[-1] + len(ln) + 1)
        s = "\n".join(lines)
        changed = set()
        for l, c in sorted(pos, reverse=True):
            o = offs[l - 1] + c
            mm = re.compile(r"\busing\b").search(s, o)
            if not mm or s[mm.end():mm.end() + 1] == "!":
                continue
            s = s[:mm.end()] + "!" + s[mm.end():]
            changed.add(s.count("\n", 0, mm.start()))
            total += 1
        if not changed:
            return total, other + len(pos)
        ls = s.split("\n")
        for k in changed:
            if MARK.strip() not in ls[k]:
                ls[k] = ls[k].rstrip() + MARK
        open(os.path.join(ROOT, path), "w").write("\n".join(ls))
    pos, other = errors(path)
    return total, other + len(pos)


if __name__ == "__main__":
    for p in sys.argv[1:]:
        n, left = fix(p)
        print(f"{p}: {n} `using!` added; {left} other errors left", flush=True)
