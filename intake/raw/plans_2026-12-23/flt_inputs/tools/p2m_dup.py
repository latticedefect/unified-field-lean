#!/usr/bin/env python3
"""p2m_dup.py: use Vendor/P2M's copy of an upstream statement declared under a `P2M.Dup.` name, not a second copy.

Upstream, `Theorems/Thm_<X>.lean` may declare `P2M.Dup.<name>` (with its proof `P2M/Sol/S_<X>.lean` in namespace
`P2MW.S_<X>`); Vendor/P2M files the same two declarations as `Theorems/Thm_P2M_Dup_<X>.lean` and `Sol/S_P2M_Dup_<X>.lean`.
layout.py's rule 4 looks for Vendor/P2M files under the upstream file name, so it wrote a second copy, and the two copies
declare the same names. For each X given: the statements (from `theorem` to `:= by`, white space squashed) are checked equal;
every laid-out file that imports `Vendor.FLT.Theorems.Thm_<X>` imports `Vendor.P2M.Theorems.Thm_P2M_Dup_<X>` instead (recorded
in ../flt_ports.json as [old line, new line]); the two laid-out copies are removed from Vendor/FLT and from ../build/written.txt
and ../build/order.txt. Run from the repository root."""
import json, os, re, sys

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
PORTS = os.path.join(HERE, 'flt_ports.json')
W = os.path.join(HERE, 'build', 'written.txt')
O = os.path.join(HERE, 'build', 'order.txt')


def stmt(p):
    t = open(p, encoding='utf-8').read()
    m = re.search(r'^theorem\s', t, flags=re.M)
    return re.sub(r'\s+', ' ', t[m.start():t.index(':= by', m.start())]).strip()


ports = json.load(open(PORTS, encoding='utf-8'))
written = open(W).read().split()
order = open(O).read().split()
for x in sys.argv[1:]:
    ours_thm, ours_sol = f'Vendor/FLT/Theorems/Thm_{x}.lean', f'Vendor/FLT/P2M/Sol/S_{x}.lean'
    p2m_thm, p2m_sol = f'Vendor/P2M/Theorems/Thm_P2M_Dup_{x}.lean', f'Vendor/P2M/Sol/S_P2M_Dup_{x}.lean'
    assert stmt(ours_thm) == stmt(p2m_thm), ('statements differ', x)
    assert stmt(ours_thm).startswith('theorem P2M.Dup.'), x
    assert f'namespace P2MW.S_{x}\n' in open(p2m_sol, encoding='utf-8').read(), x
    old = f'import Vendor.FLT.Theorems.Thm_{x}\n'
    new = (f'import Vendor.P2M.Theorems.Thm_P2M_Dup_{x} -- PORT: Vendor/P2M files this P2M.Dup statement and its proof'
           f' (Thm_P2M_Dup_{x}, S_P2M_Dup_{x}); the laid-out copies declared the same names\n')
    n = 0
    for rel in written:
        dst = os.path.join('Vendor/FLT', rel)
        if dst in (ours_thm, ours_sol):
            continue
        t = open(dst, encoding='utf-8').read()
        if old in t:
            assert t.count(old) == 1, dst
            open(dst, 'w', encoding='utf-8').write(t.replace(old, new))
            ports.setdefault(rel, []).append([old, new])
            n += 1
    for dst in (ours_thm, ours_sol):
        rel = dst[len('Vendor/FLT/'):]
        others = [r for r in written if r != rel and ('import ' + 'Vendor.FLT.' + rel[:-5].replace('/', '.') + '\n')
                  in open(os.path.join('Vendor/FLT', r), encoding='utf-8').read()]
        assert others == [] or dst == ours_sol and others == ['Theorems/Thm_' + x + '.lean'], ('still imported', dst, others)
    for dst in (ours_thm, ours_sol):
        rel = dst[len('Vendor/FLT/'):]
        os.remove(dst)
        written.remove(rel)
        order.remove('Vendor.FLT.' + rel[:-5].replace('/', '.'))
    print(x, ':', n, 'importers changed, 2 copies removed')
json.dump(ports, open(PORTS, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
open(W, 'w').write('\n'.join(written) + '\n')
open(O, 'w').write('\n'.join(order) + '\n')
