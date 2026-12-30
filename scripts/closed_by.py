"""scripts/closed_by.py — statements of October and November that a file left as `sorry` and that the tree has proved since, under another name.

The old files keep their placeholder, so Lean still prints `sorryAx` for them. CLOSED_BY names, for each, the theorem that proves the same statement.
`--check` asks Lean, in one process on the compiled files, that each proof has exactly the type of the statement it closes (`type_of%`) and prints only the
standard axioms, and writes the answer to dag/closed_by.out; scripts/viewer.py shows a statement as closed only when that file says so.
WHY_OPEN gives the reason for each one that is still open.
Tom 2026-12-29: "things that look open should be closed"."""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'dag', 'closed_by.out')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
F = 'RH.SorryFill.'
CLOSED_BY = {
    'RH.Door1.ghost_approx': F + 'Door1.ghost_approx', 'RH.Door1.noNegPlane_step': F + 'Door1.noNegPlane_step',
    'RH.Door2.kreinRep_of_rh': F + 'Door2.kreinRep_of_rh', 'RH.Door2.photonFree_two_three': F + 'Door2.photonFree_two_three',
    'RH.Door3.H_zero': F + 'Door3.H_zero', 'RH.Door3.realRooted_near_zero': F + 'Door3.realRooted_near_zero',
    'RH.Door4.mertensSqrt_of_rh': 'RH.PrimeErrors.mertensSqrt_of_thesisRH', 'RH.Door4.rh_of_hankel_moment_posSemidef': F + 'Door4.rh_of_hankel_moment_posSemidef',
    'RH.Ghost.negExists_level': F + 'Ghost.negExists_level',
    'RH.Plans.Hammer.WidenCoreHammer.hole': F + 'WidenCoreHammer.hole', 'RH.Plans.Hammer.WidenCoreHammer.hole_two': F + 'WidenCoreHammer.hole_two',
    'RiemannHypothesis.explicit_formula_windows_weighted': F + 'ExplicitFormula.explicit_formula_windows_weighted',
    'RiemannHypothesis.exists_window_weilForm_neg': F + 'Knife.exists_window_weilForm_neg',
    'RiemannHypothesis.exists_window_weilForm_neg_recentered': F + 'Knife.exists_window_weilForm_neg_recentered',
    'RiemannHypothesis.TowerLimitClosed.atomic_zero_side': F + 'TowerLimitClosed.atomic_zero_side',
    'YMClosure.LeeYangNSpinFull.ruelle_polydisc_bound': F + 'LeeYang.ruelle_polydisc_bound',
    'RH.Thesis.CC.Open.photonFree_lt_two': F + 'ConnesConsani.photonFree_lt_two',
}
WHY_OPEN = {
    'HeckeMatch.geomFibreCount': 'Proved at level one (RH.SorryFill.geomFibreCount_levelOne); open at the other levels.',
    'HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet': 'Proved at level one (RH.SorryFill.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_one); open at the other levels.',
    'RH.Thesis.CC.Skel.sonin_trace_identity': 'Connes and Consani, Theorem 7: published, not in Lean.',
    'RH.Thesis.CC.Skel.eps_form_bound': 'Connes and Consani, Theorem 11: published, not in Lean.',
    'RH.Thesis.CC.Open.band_concentration': 'Twelve numerical constants of a time-band operator, computed in floating point and not verified.',
}


def modules():
    import json
    want, mod = set(CLOSED_BY) | set(CLOSED_BY.values()), {}
    with open(os.path.join(ROOT, 'dag', 'routes.jsonl'), encoding='utf-8') as f:
        for l in f:
            if l.strip():
                r = json.loads(l)
                if r['name'] in want:
                    mod[r['name']] = r['module']
    if want - set(mod):
        sys.exit(f'closed_by: not on the statement graph: {sorted(want - set(mod))}')
    return sorted(set(mod.values()))


def closed():
    """The statements Lean has confirmed as closed: {old name: the theorem that proves it}."""
    if not os.path.exists(OUT):
        sys.exit('closed_by: no dag/closed_by.out; run scripts/closed_by.py --check')
    s = open(OUT, encoding='utf-8').read()
    return {a: b for a, b in CLOSED_BY.items() if f'closed {a} {b}\n' in s}


def apply(R):
    """routes.jsonl as {name: row}, with the confirmed statements no longer open and no longer among what a proof reaches."""
    c = closed()
    for n, r in R.items():
        r['open'] = r['open'] and n not in c
        r['reaches_open'] = [x for x in r['reaches_open'] if x not in c]
    return R


def check():
    src = ''.join(f'import {m}\n' for m in modules())
    src += ''.join(f'example : type_of% @{a} := @{b}\n#print axioms {b}\n' for a, b in CLOSED_BY.items())
    r = subprocess.run(['sh', os.path.join(ROOT, 'scripts', 'memguard.sh'), '1500', '0', '1800', 'lake', 'env', 'lean', '--stdin'], input=src, capture_output=True, text=True, cwd=ROOT)
    raw = r.stdout + r.stderr
    ax = {m.group(1): set(re.split(r'[,\s]+', m.group(2).strip())) for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", raw)}
    ax.update({m.group(1): set() for m in re.finditer(r"'(\S+)' does not depend on any axioms", raw)})
    err = {int(m.group(1)) for m in re.finditer(r'<stdin>:(\d+):\d+: error', raw)}
    n0 = len(modules())
    ok = [(a, b) for i, (a, b) in enumerate(CLOSED_BY.items()) if n0 + 2 * i + 1 not in err and b in ax and ax[b] <= STD]
    if r.returncode not in (0, 1) or not ax:
        sys.exit(f'closed_by: Lean did not answer (exit {r.returncode}):\n{raw[-3000:]}')
    with open(OUT, 'w', encoding='utf-8') as h:
        h.write('-- written by scripts/closed_by.py --check: `closed <statement> <the theorem that proves it>`, same type in Lean, standard axioms only\n' + ''.join(f'closed {a} {b}\n' for a, b in ok))
    print(f'closed_by: {len(ok)} of {len(CLOSED_BY)} confirmed by Lean (exit {r.returncode})')
    if len(ok) < len(CLOSED_BY):
        print('not confirmed:', [a for a in CLOSED_BY if a not in dict(ok)], '\n' + raw[-3500:])


if __name__ == '__main__':
    check() if '--check' in sys.argv else print(closed())
