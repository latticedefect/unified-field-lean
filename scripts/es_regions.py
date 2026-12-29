#!/usr/bin/env python3
"""Generate the region-by-region proofs of Popa-Zagier's pointwise identities in
Vendor/Whole/Dec29/EichlerSelberg/<File>.lean (Eichler-Selberg for tau, 2026-12-29).

Each identity f = g between even functions on Z^4 is split by the signs of the lower-left entries of the matrices at
which its sets are evaluated (c > 0, and c = 0 <= a, by `even_reduce`); a region too slow for one omega search is split
further by the signs of more linear forms (REFINE). Every leaf is `repeat' (first | (exfalso; omega) | split | omega)`.
Usage: python3 scripts/es_regions.py <spec-name> <lean-file>   (rewrites the block between the spec's markers)."""
import itertools, sys

SIGN = {'n': '{x} < 0', 'z': '{x} = 0', 'p': '0 < {x}'}

def hypstr(pairs):
    return " ".join("(h%d : %s)" % (j, SIGN[sg].format(x=x)) for j, (x, sg) in enumerate(pairs))

def gen(spec):
    name, lhs, rhs = spec['name'], spec['lhs'], spec['rhs']
    out = []
    symlem = ", ".join("sym_pos' %s, sym_neg' %s" % (c, c) for c in spec['cnns'])
    def body(hb):
        return f"""set_option maxHeartbeats {hb} in
"""
    tac = f"""  simp only [{", ".join(spec['unfold'])}]
  try simp (disch := (dsimp only; omega)) only [{symlem}]
  try simp only [sym, {", ".join(spec['raws'])}, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)
"""
    refine = spec.get('refine', {})
    heavy = spec.get('heavy', {})
    def emit(pairs, nm):
        code = "".join(sg for _, sg in pairs)
        rn = "%s_%s" % (nm, code)
        extra = refine.get(code)
        if extra:
            subs = [emit(pairs + list(zip(extra, combo)), nm) for combo in itertools.product('nzp', repeat=len(extra))]
            rc = " <;> ".join("rcases lt_trichotomy (%s) 0 with e%d | e%d | e%d" % (x, j, j, j) for j, x in enumerate(extra))
            hs = " ".join("h%d" % j for j in range(len(pairs)))
            es = " ".join("e%d" % j for j in range(len(extra)))
            alts = " | ".join("exact %s a b c d %s %s" % (sn, hs, es) for sn in subs)
            out.append(f"""theorem {rn} (a b c d : ℤ) {hypstr(pairs)} :
    {lhs} ⟨a, b, c, d⟩ = {rhs} ⟨a, b, c, d⟩ := by
  {rc} <;>
  first | {alts}
""")
        else:
            out.append(body(heavy.get(code, 400000)) + f"""theorem {rn} (a b c d : ℤ) {hypstr(pairs)} :
    {lhs} ⟨a, b, c, d⟩ = {rhs} ⟨a, b, c, d⟩ := by
{tac}""")
        return rn
    atoms = spec['atoms']  # lower-left entries other than c
    regs_pos = [[('c', 'p')] + list(zip(atoms, combo)) for combo in itertools.product('nzp', repeat=len(atoms))]
    regs_zero = [[('c', 'z'), ('a', y)] + list(zip(atoms, combo))
                 for y in 'zp' for combo in itertools.product('nzp', repeat=len(atoms))]
    pos_names = [emit(r, name + "_r") for r in regs_pos]
    zero_names = [emit(r, name + "_r") for r in regs_zero]
    k = len(atoms)
    rcp = " <;> ".join("rcases lt_trichotomy (%s) 0 with h%d | h%d | h%d" % (x, j + 1, j + 1, j + 1) for j, x in enumerate(atoms))
    hp = " ".join("h%d" % (j + 1) for j in range(k))
    altp = " | ".join("exact %s a b c d hc %s" % (n, hp) for n in pos_names)
    altz = " | ".join("exact %s a b 0 d rfl ha' %s" % (n, hp) for n in zero_names)
    zatoms = [x.replace('c', '0') if False else x for x in atoms]
    out.append(f"""/-- {spec['doc']} -/
theorem {name} (M : Mat) : {lhs} M = {rhs} M := by
  refine even_reduce {lhs}_neg {rhs}_neg (fun a b c d hc => ?_) (fun a b d ha => ?_) M
  · {rcp} <;>
    first | {altp}
  · have hz : ∀ c : ℤ, c = 0 → {lhs} ⟨a, b, c, d⟩ = {rhs} ⟨a, b, c, d⟩ := by
      intro c hc0
      rcases (show a = 0 ∨ 0 < a by omega) with ha' | ha' <;> {rcp} <;>
      first | {altz.replace('a b 0 d rfl', 'a b c d hc0')}
    exact hz 0 rfl
""")
    return "\n".join(out)

SPECS = {
 'F': dict(name='tt_eq_ttF', lhs='Tt', rhs='TtF', unfold=['Tt', 'TtF', 'lUiS', 'lUU', 'rS'],
           cnns=['cnn_T1', 'cnn_T2', 'cnn_T3', 'cnn_T4', 'cnn_F'],
           raws=['T1r', 'T2r', 'T3r', 'T4r', 'Fr', 'wNest', 'wChain', 'wF'],
           atoms=['b - d', 'a', 'd'],
           refine={},
           doc='**`(15) = (16)`, first form**: `T̃ = −F − UFS − U²F + T₁(1 − S)` at every integer matrix.'),
 'E': dict(name='tt_eq_ttE', lhs='Tt', rhs='TtE', unfold=['Tt', 'TtE', 'cS', 'cU'],
           cnns=['cnn_T1', 'cnn_T2', 'cnn_T3', 'cnn_T4', 'cnn_E', 'cnn_H', 'cnn_X', 'cnn_Y', 'cnn_Z'],
           raws=['T1r', 'T2r', 'T3r', 'T4r', 'Er', 'Hr', 'Xr', 'Yr', 'Zr', 'wNest', 'wChain', 'wF', 'wInd'],
           atoms=['b', 'a', 'd'], refine={'p' + x + y + z: ['a - d', 'b + c'] for x in 'nzp' for y in 'nzp' for z in 'nzp'},
           doc='**`(15) = (14)`** (Popa–Zagier\'s Lemma 4): `T̃ = −E + H + X − SXS + Y − U²YU + Z − U²ZU` at every integer matrix.'),
 'G': dict(name='tt_eq_ttG', lhs='Tt', rhs='TtG', unfold=['Tt', 'TtG', 'lSrU', 'rU'],
           cnns=['cnn_T1', 'cnn_T2', 'cnn_T3', 'cnn_T4', 'cnn_G', 'cnn_B'],
           raws=['T1r', 'T2r', 'T3r', 'T4r', 'Gr', 'Br', 'wG', 'wNest', 'wChain'],
           atoms=['b', 'd', 'a'], refine={},
           doc='**`(15) = (16)`, second form**: `T̃ = −G − SGU + T₁(1 − U) + (1/12)[a − d = c = −b; d ≤ 0 < a](1 − U)`.'),
}

if __name__ == '__main__':
    key, path = sys.argv[1], sys.argv[2]
    spec = SPECS[key]
    beg, end = "-- BEGIN regions %s\n" % key, "-- END regions %s\n" % key
    src = open(path).read()
    i, j = src.index(beg) + len(beg), src.index(end)
    src = src[:i] + gen(spec) + src[j:]
    open(path, 'w').write(src)
