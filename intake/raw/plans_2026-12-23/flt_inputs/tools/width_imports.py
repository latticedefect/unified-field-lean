#!/usr/bin/env python3
"""width_imports.py: give the laid-out files that use the width lemmas the modules that state them.

Upstream, `Definitions/Def_ModularCurve_PlaceWidthChar.lean` holds `jWidthChar`, `placeWidthChar` and fifteen lemmas about them.
Here unit 64 files the two definitions as `Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar` and each lemma under its own name
as `Theorems.Thm_ModularCurve_<lemma>` (proved from `Vendor.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar`). layout.py maps the
upstream import to the unit-64 definitions module only, so a file that uses a lemma does not see it. For each laid-out file not yet
built that imports the unit-64 module, this adds `import Theorems.Thm_ModularCurve_<lemma>` for each lemma whose name occurs in
the file, after that import line, with a `-- PORT:` comment; each change is recorded in ../flt_ports.json as [old, new].
Run from the repository root."""
import json, os, re

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
PORTS = os.path.join(HERE, 'flt_ports.json')
U64 = 'import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar\n'
LEMMAS = ['jWidthChar_dvd_twelve', 'jWidthChar_eq_or', 'jWidthChar_map', 'jWidthChar_of_five_le', 'jWidthChar_of_ne',
          'jWidthChar_pos', 'jWidthChar_three_of_eq_zero', 'jWidthChar_three_of_ne_zero', 'jWidthChar_two_of_eq_zero',
          'jWidthChar_two_of_ne_zero', 'jWidthChar_zero_char', 'placeWidthChar_eq_div', 'placeWidthChar_of_five_le',
          'placeWidthChar_of_ne', 'placeWidthChar_of_placeRamificationJ_eq_zero']
for l in LEMMAS:
    assert os.path.exists('Theorems/Thm_ModularCurve_' + l + '.lean'), l
built = set()
log = os.path.join(HERE, 'build', 'build_log.tsv')
if os.path.exists(log):
    for line in open(log):
        m, s = line.split('\t')[:2]
        (built.add if s == 'built' else built.discard)(m)
ports = json.load(open(PORTS, encoding='utf-8')) if os.path.exists(PORTS) else {}
n = 0
for rel in open(os.path.join(HERE, 'build', 'written.txt')).read().split():
    if 'Vendor.FLT.' + rel[:-5].replace('/', '.') in built:
        continue
    dst = os.path.join('Vendor/FLT', rel)
    t = open(dst, encoding='utf-8').read()
    if t.count(U64) != 1:
        continue
    used = [l for l in LEMMAS if re.search(r'(?<![\w\'])' + l + r'(?![\w\'])', t)
            and 'import Theorems.Thm_ModularCurve_' + l + '\n' not in t]
    if not used:
        continue
    new = U64 + '-- PORT: the width lemmas are filed one per module by unit 64 (Theorems.Thm_ModularCurve_<lemma>)\n' + \
        ''.join('import Theorems.Thm_ModularCurve_' + l + '\n' for l in used)
    open(dst, 'w', encoding='utf-8').write(t.replace(U64, new))
    ports.setdefault(rel, []).append([U64, new])
    n += 1
json.dump(ports, open(PORTS, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
print(n, 'files changed')
