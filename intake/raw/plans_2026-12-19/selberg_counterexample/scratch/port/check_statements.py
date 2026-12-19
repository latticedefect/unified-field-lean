"""Checks that every declaration statement of upstream/SelbergZerosFull.lean occurs verbatim in the tree file.
A theorem's statement is the text from its keyword to the first `:=`; a def, abbrev, instance, structure or class is
compared whole, from its keyword to the next blank line (statement and body).
Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-12-19/selberg_counterexample/scratch/port/check_statements.py"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..', '..'))
up = open(os.path.join(HERE, '..', '..', 'upstream', 'SelbergZerosFull.lean'), encoding='utf-8').read()
tr = open(os.path.join(ROOT, 'Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean'), encoding='utf-8').read()
KW = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|instance|class)\s+(\S+)', re.M)
n = bad = 0
names = []
for m in KW.finditer(up):
    start = m.start()
    if m.group(1) in ('structure', 'class', 'def', 'abbrev', 'instance'):
        end = up.find('\n\n', start)
    else:
        rest = up[start:]
        cands = [i for i in (rest.find(':='), rest.find(' where')) if i >= 0]
        end = start + min(cands)
    stmt = up[start:end]
    n += 1
    names.append(m.group(2))
    if tr.count(stmt) != up.count(stmt):
        bad += 1
        print('CHANGED:', m.group(2), tr.count(stmt), up.count(stmt))
print(f'{n} upstream declarations checked, {bad} statements differ')
for key in ['FiniteGrowth', 'Ramanujan', 'EulerLog', 'GammaData', 'GammaData.Equation', 'IsSelberg', 'SelbergGRH', 'Member',
            'Local25', 'GRH', 'not_selbergGRH', 'degree25_counterexample', 'counterexample', 'not_GRH', 'expanded']:
    hits = [x for x in names if x == key or x.endswith('.' + key)]
    print(key, 'checked as', hits if hits else 'NOT FOUND among declaration names')
