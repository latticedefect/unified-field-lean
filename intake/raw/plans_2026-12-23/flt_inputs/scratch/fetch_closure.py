#!/usr/bin/env python3
"""The proof closure of the open FLT inputs, fetched as data from anthropics/fermats-last-theorem @ 6e837e753555
(raw.githubusercontent.com, GET only). Files already in Vendor/FLT (or, for Definitions, in Vendor/P2M) are not fetched:
their import lines are read from those copies. Every other file of the closure is fetched into CACHE, a folder of its own;
nothing in it is run, only its `import` lines are read.

Usage: /usr/bin/python3 -I fetch_closure.py CACHE OUTDIR STEM...
  STEM: an input's stem, e.g. ModularCurve_frobeniusQuadratic_JZero; the root is Theorems/Thm_<STEM>.lean.
Writes to OUTDIR: closure.txt (every upstream path), held.txt (on disk before), fetched.txt, failed.txt,
per_input.tsv (stem, closure size, held, fetched), sorry.txt (fetched files that contain the word `sorry`)."""
import os, re, sys, subprocess
from concurrent.futures import ThreadPoolExecutor

REV = '6e837e753555'
URL = 'https://raw.githubusercontent.com/anthropics/fermats-last-theorem/' + REV + '/'
ROOT = '/Users/tomblackburn/Developer/unified-field-lean'
cache, outdir = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
stems = sys.argv[3:]
os.makedirs(cache, exist_ok=True)
os.makedirs(outdir, exist_ok=True)

FLT = os.path.join(ROOT, 'Vendor/FLT')
P2M = os.path.join(ROOT, 'Vendor/P2M')
OUTSIDE = ('Mathlib', 'Lean', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient')


def local(p):
    """The copy of upstream path p already in the tree, if any."""
    f = os.path.join(FLT, p)
    if os.path.exists(f):
        return f
    if p.startswith('Definitions/Def_'):
        g = os.path.join(P2M, p)
        if os.path.exists(g):
            return g
    return None


IMP = re.compile(r'^import (\S+)', re.M)


def upstream(m):
    """An import line of a file, as an upstream path, or None for a library outside the FLT tree."""
    for pre in ('Vendor.FLT.', 'Vendor.P2M.'):
        if m.startswith(pre):
            m = m[len(pre):]
            break
    else:
        if m.startswith(OUTSIDE) or m.startswith('Vendor.'):
            return None
    if m == 'Definitions.Def_P2M_Util':
        m = 'P2M.Util'
    return m.replace('.', '/') + '.lean'


def imports(f):
    t = open(f, encoding='utf-8', errors='replace').read()
    return [u for u in (upstream(m) for m in IMP.findall(t)) if u]


failed = []


def fetch(p):
    f = os.path.join(cache, p)
    if os.path.exists(f) and os.path.getsize(f) > 0:
        return
    os.makedirs(os.path.dirname(f), exist_ok=True)
    r = subprocess.run(['curl', '-sfL', '--retry', '3', '--max-time', '120', '-o', f, URL + p])
    if r.returncode != 0 or not os.path.exists(f) or os.path.getsize(f) == 0:
        failed.append(p)
        if os.path.exists(f):
            os.remove(f)


def where(p):
    return local(p) or os.path.join(cache, p)


def walk(roots):
    seen, frontier = set(), list(roots)
    with ThreadPoolExecutor(16) as ex:
        while frontier:
            frontier = [p for p in dict.fromkeys(frontier) if p not in seen]
            seen.update(frontier)
            list(ex.map(fetch, [p for p in frontier if not local(p)]))
            nxt = []
            for p in frontier:
                f = where(p)
                if os.path.exists(f):
                    nxt += imports(f)
            frontier = nxt
            print(len(seen), 'paths,', len(failed), 'failed', flush=True)
    return seen


roots = ['Theorems/Thm_' + s + '.lean' for s in stems]
closure = walk(roots)
held = sorted(p for p in closure if local(p))
fetched = sorted(p for p in closure if not local(p) and os.path.exists(os.path.join(cache, p)))
open(os.path.join(outdir, 'closure.txt'), 'w').write('\n'.join(sorted(closure)) + '\n')
open(os.path.join(outdir, 'held.txt'), 'w').write('\n'.join(held) + '\n')
open(os.path.join(outdir, 'fetched.txt'), 'w').write('\n'.join(fetched) + '\n')
open(os.path.join(outdir, 'failed.txt'), 'w').write('\n'.join(sorted(set(failed))) + '\n')
SORRY = re.compile(rb'\bsorry\b')
open(os.path.join(outdir, 'sorry.txt'), 'w').write(
    '\n'.join(p for p in fetched if SORRY.search(open(os.path.join(cache, p), 'rb').read())) + '\n')

# the closure of each input alone, from the files now on disk
rows = []
for s, r in zip(stems, roots):
    seen, frontier = set(), [r]
    while frontier:
        frontier = [p for p in dict.fromkeys(frontier) if p not in seen]
        seen.update(frontier)
        nxt = []
        for p in frontier:
            f = where(p)
            if os.path.exists(f):
                nxt += imports(f)
        frontier = nxt
    rows.append('\t'.join([s, str(len(seen)), str(sum(1 for p in seen if local(p))), str(sum(1 for p in seen if not local(p)))]))
open(os.path.join(outdir, 'per_input.tsv'), 'w').write('stem\tclosure\theld\tfetched\n' + '\n'.join(rows) + '\n')

size = sum(os.path.getsize(os.path.join(cache, p)) for p in fetched)
lines = sum(open(os.path.join(cache, p), 'rb').read().count(b'\n') for p in fetched)
print('closure', len(closure), '| held', len(held), '| fetched', len(fetched), f'({lines} lines, {size} bytes)',
      '| failed', len(set(failed)), flush=True)
