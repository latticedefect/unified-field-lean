def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
EDITS={
'intake/raw/plans_2026-12-23/rotor_lee_yang/NOTES.md':lambda s:rep(s,[
('there the method fails ("Its method on a plaquette" below).','there the statement itself fails for this field (next section).'),
('### Why not `SU(3)` in the same field\n','''### Four free links: a field on the links fails, the flux glues

**A uniform field on the links.** For one plaquette with all four links free, `Z(β, z) = Σ_d c_d(β) c_d(z)⁴ / d³`, `c_d(z) = 2 d I_d(z)/z`. At
`z = it` every term is `≥ 0`, since `i^{4d} = 1`, and not all vanish, since `J_1` and `J_2` have no common zero `t ≠ 0`: so for every `β > 0` no
zero is imaginary. The zeros exist and are off the axis: the first at `0.960 + 2.918i` for `β = 1`, `1.120 + 2.570i` for `β = 3` (quick test,
`scratch/plaquette_link_field.py`, the formula checked against sampling). Not in Lean. So the rotor theorems stop at two free links per plaquette
in this variable, by the statement and not only by the method.

**The flux through the plaquettes.** Its gluing is in the tree: characters across a shared link, `RH.MigdalJoin.migdal_torus` and, with a
unit of 't Hooft flux, `migdal_torus_twisted`. What it does to the zeros:

| Glued surface | Zeros in the complex coupling `β` |
|---|---|
| open sheet, any number of plaquettes | `Zβ^A`: all imaginary (`plaquette_zeros`) |
| torus, `A ≡ 0 mod 4`, no flux; torus, `A ≡ 2 mod 4`, one unit of flux | none imaginary: every term `(±1)^k W_k^A` is `≥ 0` at `β = it` |
| cube (closed surface of six plaquettes), no flux | 12 of 24 on the axis in `|Re β| < 14`, `0.3 < Im β < 14.6` (quick test, `scratch/flux_glued_zeros.py`) |

So in the coupling the gluing carries until the surface closes. **In the area it carries further**: the glued torus in the continuum has all zeros of
its transform on one line, `Re s = 1/4` (`RH.YangMillsTheta.ymTorus_zeros_on_line`, by the proved root). For a closed surface of genus `g` the
same gluing gives the weights `n^{2−2g} e^{−n² t}`, with transform `Γ(s) ζ(2s + 2g − 2)`, so the line would be `Re s = 5/4 − g`; the formula was checked
at `g = 0, 1, 2, 3`, and genus `g` is not in Lean. In four dimensions the fluxes through the six faces of each cube are tied; no gluing of that is
in the tree.

### Why not `SU(3)` in the same field
'''),
('pass to the Wilson action; this does not say that the statement fails there.','pass to the Wilson action. That the statement fails for a uniform field on four free links is above.')]),
'dag/STATE.md':lambda s:rep(s,[
('A plaquette in two free directions has four free links and is not covered. In this field',
 'With four free links a uniform field on the links has no imaginary zero for any `β > 0` (one plaquette, quick test); what glues there is the flux, by characters: in the coupling the zeros stay imaginary until the surface closes, and in the area the glued torus has them on one line (`RH.YangMillsTheta.ymTorus_zeros_on_line`); genus `g` is not in Lean (NOTES). In this field')])}
