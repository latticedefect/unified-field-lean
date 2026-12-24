#!/usr/bin/env python3
"""Move the intake modules of scripts/intake_modules.tsv into the tree (Vendor/Whole/<MonDD>/<Folder>/...), renaming imports.
usage: move.py [--apply]   (without --apply: dry run, prints the plan)"""
import json, os, re, subprocess, sys, collections
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../..'))
os.chdir(ROOT)
APPLY = '--apply' in sys.argv
MON = {'01':'Jan','02':'Feb','03':'Mar','04':'Apr','05':'May','06':'Jun','07':'Jul','08':'Aug','09':'Sep','10':'Oct','11':'Nov','12':'Dec'}

def camel(s):
    parts = re.split(r'[^A-Za-z0-9]+', s)
    out = ''.join(p[:1].upper() + p[1:] for p in parts if p)
    return out

def comp(s):  # a valid module-name component
    c = camel(s)
    return c if c and not c[0].isdigit() else 'X' + c

rows = []
lines = open('scripts/intake_modules.tsv').read().split('\n')
for idx, l in enumerate(lines):
    if l.startswith('#') or not l.strip():
        continue
    f = (l.split('\t') + [''] * 7)[:7]
    if f[1].startswith('intake/'):
        rows.append((idx, f))

# declarations of the tree, by module (dag/graph.jsonl) and of the intake modules (dag/intake_graph.jsonl)
tree_mod = {}
for l in open('dag/graph.jsonl'):
    try:
        e = json.loads(l); tree_mod[e['name']] = e['module']
    except Exception:
        pass
intake_decls = collections.defaultdict(list)
for l in open('dag/intake_graph.jsonl'):
    try:
        e = json.loads(l); intake_decls[e['module']].append(e['name'])
    except Exception:
        pass

def base_of(src):
    p = src.split('/')  # intake/raw/<top>/<folder>/...
    top = p[2]
    m = re.search(r'(\d{4})-(\d{2})-(\d{2})', top)
    date = MON[m.group(2)] + m.group(3) if m else 'Other'
    pre = '' if top.startswith('plans_') else comp(re.sub(r'_?\d{4}-\d{2}-\d{2}', '', top))
    folder = pre + comp(p[3]) if len(p) > 4 else comp(top)
    rest = p[4:] if len(p) > 4 else p[3:]
    return date, folder, rest

newname, dupmap, moves, skipped = {}, {}, [], []
prev = 'intake/raw/plans_2026-12-24/intake_move/moved.tsv'
if os.path.exists(prev):
    for l in open(prev):
        a = l.rstrip('\n').split('\t')
        if len(a) >= 3: newname[a[0]] = a[2]
for idx, f in rows:
    mod, src, search, root, aliases, imps, spans = f
    decls = intake_decls.get(mod, [])
    if decls and all(d in tree_mod for d in decls):
        dupmap[mod] = sorted({tree_mod[d] for d in decls})
        skipped.append((mod, 'its declarations are in the tree: ' + ', '.join(dupmap[mod][:3])))
        continue
    if spans:
        skipped.append((mod, 'spans row (part of another listed file)'))
        continue
    date, folder, rest = base_of(src)
    if root and root != '.':
        sub = mod.split('.')
        relparts = sub
    else:
        relparts = [comp(x) for x in rest[:-1]] + [os.path.basename(src)[:-5]]
    relparts = [comp(x) if i < len(relparts) - 1 else (x if re.match(r'^[A-Za-z_][A-Za-z0-9_]*$', x) else comp(x)) for i, x in enumerate(relparts)]
    tgt_mod = '.'.join(['Vendor', 'Whole', date, folder] + relparts)
    tgt = tgt_mod.replace('.', '/') + '.lean'
    if os.path.exists(tgt):
        tgt_mod += 'Intake'; tgt = tgt_mod.replace('.', '/') + '.lean'
    newname[mod] = tgt_mod
    for a in filter(None, aliases.split(',')):
        newname.setdefault(a, tgt_mod)
    moves.append((idx, f, tgt_mod, tgt))

for a_mod in list(newname):
    pass
TREE_PREFIX = ('Mathlib', 'Batteries', 'Aesop', 'Qq', 'Lean', 'Init', 'Std', 'Vendor', 'Theorems', 'Definitions', 'Solutions',
               'Certificates', 'P2M', 'ForMathlib', 'Lib', 'New', 'Statements', 'OAI', 'LeanArchitect', 'Checkdecls', 'Plausible',
               'ImportGraph', 'ProofWidgets', 'LeanSearchClient')

def resolve(x):
    if x in newname: return [newname[x]]
    if x.startswith('Plans.'):
        al = x.split('.')[-1]
        if al in newname: return [newname[al]]
    if x in dupmap: return dupmap[x]
    return None

unresolved = collections.Counter()
plan = []
for idx, f, tgt_mod, tgt in moves:
    mod, src = f[0], f[1]
    text = open(src).read()
    out, changed = [], False
    for line in text.split('\n'):
        m = re.match(r'^(\s*)import\s+(\S+)\s*$', line)
        if m:
            x = m.group(2)
            r = resolve(x)
            if r is not None:
                out.extend(m.group(1) + 'import ' + y for y in r); changed = True; continue
            if not x.split('.')[0] in TREE_PREFIX and not os.path.exists(x.replace('.', '/') + '.lean'):
                unresolved[x] += 1
        out.append(line)
    extra = [y for y in filter(None, f[5].split(','))]
    if extra:
        # layout imports: put after the last import line
        k = max([i for i, l in enumerate(out) if l.startswith('import ')], default=-1) + 1
        add = []
        for y in extra:
            r = resolve(y) or [y]
            add += ['import ' + z for z in r if 'import ' + z not in out]
        out[k:k] = add
    plan.append((idx, f, tgt_mod, tgt, '\n'.join(out)))

print(f'moves {len(plan)}, skipped {len(skipped)}')
for s in skipped[:5]: print('  skip', s)
print('unresolved imports:', unresolved.most_common(25))
tg = collections.Counter(t for _, _, _, t, _ in plan)
print('target collisions:', [t for t, c in tg.items() if c > 1][:10])
for p in plan[:6]: print('  ', p[1][1], '->', p[3])

if APPLY:
    for idx, f, tgt_mod, tgt, txt in plan:
        os.makedirs(os.path.dirname(tgt), exist_ok=True)
        subprocess.run(['git', 'mv', f[1], tgt], check=True)
        open(tgt, 'w').write(txt)
        lines[idx] = '\t'.join([tgt_mod, tgt, f[2], '.', '', '', ''])
    t = '\n'.join(lines)
    open('scripts/intake_modules.tsv', 'w').write(t)
    with open('intake/raw/plans_2026-12-24/intake_move/moved.tsv', 'a') as fh:
        for idx, f, tgt_mod, tgt, _ in plan:
            fh.write(f'{f[0]}\t{f[1]}\t{tgt_mod}\t{tgt}\n')
    with open('intake/raw/plans_2026-12-24/intake_move/not_moved.tsv', 'w') as fh:
        for m, why in skipped:
            fh.write(f'{m}\t{why}\n')
    print('applied')
