Boyle, Turok, Vaibhav, *Might the radiation era extend back to the Big Bang? On dark matter production and the relic graviton background in quadratic gravity*, arXiv:2609.11750 (10 Sep 2026); **no text of this paper is on disk** (searched the repository for `2609.11750`: only citations of it). Worked from the equation-by-equation record in `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/TUROK_RECENT_READING.md` (read from the arXiv HTML on 2026-12-19, 131 equation numbers), and from the Lean.

## Read against the tree from the record, 2026-12-28

**Status of what follows.** Every statement of the paper is as `TUROK_RECENT_READING.md` records it. That record gives each
equation's content in one line and notes that numbers 6–8 and 117–119 are display duplicates of (9) and (120). Nothing
below could be checked against the paper's prose. The arithmetic of (9)–(10) and (128)–(129) was rechecked here from the
recorded values.

### (a) What the paper does (as recorded)

**Setting.** Quadratic gravity with matter, (1) `½M²R + R²/(6f₀²) − C²/(2f₂²) − ρ`.

**Derived (as recorded).**
- (2)–(5): the propagator, a massless graviton, a massive spin-2 mode with the opposite sign and a massive scalar, with
  projectors `P⁽⁰⁾`, `P⁽²⁾`; its infrared form `1/k²` and ultraviolet form `1/k⁴`. Appendix: (51)–(59) the operator
  `O = −k²(k² + M₂²)/(2f₂²)P⁽²⁾ + k²(k² + M₀²)/f₀² P⁽⁰⁾ + …`, `M₀² = 2f₀²/κ²`, `M₂² = 2f₂²/κ²`; (64) four poles with signs
  `+, −, −, +`; (65)–(67) double poles in pure quadratic gravity.
- (9)–(10): `C_IR = 1393/(25216π³)`, `C_UV = 1393/(19365888π³)`, `T_* = (C_UV/C_IR)^{1/4} f₂M_pl = f₂M_pl/(3^{1/4}·4)`.
  Rechecked: `19365888/25216 = 768 = 3·4⁴`, so `(1/768)^{1/4} = 1/(4·3^{1/4})`.
- (11) `H = (π²g_*/90)^{1/2}T²/M_pl`; (12)–(16) the dark-matter yield `n_dm/s ≈ 2.3·10⁻⁶ f₂³` against the observed value.
- (68)–(91): fermion, scalar and gauge scattering through graviton exchange, `σ = f₂⁴/(5120πs)`, `f₂⁴/(3840πs)`,
  `29f₂⁴/(15360πs)`; (92)–(116) the Boltzmann equation and thermal averages.
- (121)–(129): `g_*^{(sm)} = 441/4`, `g_*^{(ν)} = 43/4`, `T_ν/T_gw = (441/43)^{1/3}`, `N_eff = 3.046 + ΔN_eff`,
  `ΔN_eff = (8/7)(43/441)^{4/3} ≈ 0.05129` (rechecked: `(43/441)^{4/3} = 0.04488…`, times `8/7` is `0.0513`); (130)–(131) the
  measured value.

**Proposed (as recorded).** That with quadratic gravity the radiation era runs back to the bang, that dark matter is made by
graviton (and ghost) exchange in it, and that a relic graviton background contributes `ΔN_eff ≈ 0.05`. The field content
behind `g_*^{(sm)} = 441/4` is not displayed (the record says so).

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (2), (3), (58), (64) | graviton and massive spin-2 ghost enter with opposite signs | `RH.TurokRecent.ghost_pole`, `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:83`: `(hk : k2 ≠ 0) (hM : M2 ≠ 0) (hkM : k2 + M2 ≠ 0) : 1 / (k2 * (k2 + M2)) = 1 / M2 * (1 / k2 - 1 / (k2 + M2))` | same statement (for the spin-2 part) | partial fractions; the projectors, the scalar sector and the `iε` prescription are not in Lean |
| (4), (5), (65)–(67) | pure quadratic gravity has double poles, `1/k⁴` | `RH.TurokRecent.two_pole`, `TurokRecent.lean:74` (hypothesis `α ≠ β`) | analogy only | the Lean excludes the double pole |
| (11), "radiation era back to the Big Bang" | a radiation-dominated Friedmann universe | `RH.GravityLaw.Friedmann.einstein_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:40` (Einstein's equations with radiation are `a′² = turning Λ K (8πGρ₀) (a²)/3`, conformal time); `RH.TurokRecent.radiation_free`, `TurokRecent.lean:91` (the radiation universe meets the free-boundary condition, `(1/2t)·t^{3/2} = ½t^{1/2}`) | same object, different statement | the tree has the radiation universe from Einstein's equations, without temperature, `g_*` or quadratic-gravity corrections |
| (9)–(10), `768` | `C_UV/C_IR = 1/768` | none in Lean (searched `768` over `Vendor Theorems Definitions`; the hits are unrelated certificates). The thesis's digit system has `det A = −768` (Ch. 6), recorded in `TUROK_RECENT_READING.md` finding 7 with "No join is claimed" | analogy only | a coincidence of one number; nothing in Lean |
| (1), the `C²` and `R²` terms | the four-derivative gravitational action | `RH.HartnollTurok.btv_fixed_ray`, `HartnollTurok.lean:337` (the beta functions of the same `λ₁C² + λ₃R²` couplings in Boyle–Turok–Vaibhav's earlier paper) | same object, different statement | the earlier paper runs these couplings with matter loops; this paper uses them at tree level in the propagator |

Searched with no further hit (`rg --no-ignore -i`, `*.lean`): `quadratic gravity`, `Stelle`, `N_eff`, `relic graviton`,
`dark matter yield`, `Boltzmann` in this sense.

### (c) What each side has that the other lacks

- **A reading of the propagator in the tree's hole language, not in Lean.** The spin-2 denominator `k²(k² + M₂²)` is a
  quadratic in `X = k²` with roots `0` and `−M₂²`. In `RH.HeckeHoles` terms (`hole_two_horizons_iff`, `HeckeHoles.lean:104`;
  `hole_extremal_iff`, `:121`) it has two distinct real roots for `M₂ ≠ 0`, the residues of opposite sign that `ghost_pole`
  records. At `M₂ → 0`, which is pure quadratic gravity without the Einstein term (`M → 0` in (1)), the roots merge into the
  double pole of (65)–(67): the extremal case. The same is true of the four-derivative scalar's dipole `−i/(p²)²` in
  2608.12210 (2.2). So the Einstein term is what separates the two poles, and without it the propagator is the perfect
  square. This reads two tree theorems onto the paper's (58) and (65); it is not a Lean statement, and `two_pole` does not
  cover the extremal case.
- **What the paper has and the tree lacks:** every computation of the paper (cross sections, Boltzmann equation, yield,
  `N_eff`); `g_*`; any thermal history.
- **What the tree has and the paper lacks:** the Friedmann equation derived from Einstein's equations with its reflection
  `a(η) ↦ −a(−η)` (`IsUniverse.sheetSwap`, `Friedmann.lean:220`), which is the CPT continuation the paper's cosmology assumes.

### (d) What is going on

This paper closes the loop of Turok's programme. BTV's field content makes the gravitational couplings run to a fixed
point. The four-derivative scalars and the spin-2 ghost of quadratic gravity are made acceptable by ghost parity. The free
boundary condition admits a radiation-dominated, conformally regular bang. This paper then asks whether radiation domination
can run all the way back, and what quadratic gravity's extra poles leave behind: dark matter from graviton exchange and a
relic graviton background with `ΔN_eff ≈ 0.05`. The tree meets it at two points only. `ghost_pole` is the paper's propagator
split into graviton and ghost. The Friedmann radiation universe is derived from Einstein's equations in GravityLaw. The
paper's physical content, its rates, yields and `N_eff`, has no counterpart, and the `768` is a numerical coincidence with no
Lean behind it.

### Earlier claims that did not hold, or held only in part

- `TUROK_RECENT_READING.md`, rows (4), (5), (65)–(67): "`two_pole` (the double pole is the limit `α = β`)". `two_pole` has the
  hypothesis `α ≠ β` and states no limit.
- `TUROK_RECENT_READING.md` finding 7 and the 768 row: correctly marked "no join"; it remains so.
