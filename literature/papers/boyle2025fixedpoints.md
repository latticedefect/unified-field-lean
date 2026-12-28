Boyle, Turok, Vaibhav, *Fixed points of classical gravity coupled with a Standard-Model-like theory*, arXiv:2509.09346 (v1, 11 Sep 2025); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2025_boyle_turok_vaibhav_fixed_points_classical_gravity_2509.09346.txt` (509 lines, whole), checked against `…_fixed_points_classical_gravity.clean.md` for the prose.

## Read in full against the tree, 2026-12-28

**The text copy.** Fig. 1 (the running of `G`) is absent. All seventeen equations survive in the `.txt`, with layout damage in
(4), (8)–(10), (12)–(14) and (16); each was read off the fragments and agrees with the coefficients quoted below. The `.md`
copy drops every equation (images).

### (a) What the paper does

**Setting.** Free quantum fields, conformally coupled to a classical curved background: `n₁` gauge fields, `n½` Weyl or
Majorana spinors, `n₀` two-derivative (Klein–Gordon) scalars, `n₀′` four-derivative (Fradkin–Tseytlin) scalars (1), with
`Δ₄ = □² + (2R^{μν} − (2/3)Rg^{μν})∇_μ∇_ν + (1/3)(∇^μR)∇_μ`. Gravity is not quantised. The gravitational action is (2),
`(1/16πG)(R + 2Λ) + λ₁C² + λ₂E + λ₃R² + λ₄□R`.

**Derived.**
- §III, the conformal Wick rotation: for a universe that runs from a radiation bang to a de Sitter future, rotating
  conformal time `τ → −iτ_E` also rotates `a → −ia_E`, which flips the sign of the Euclidean Einstein–Hilbert term to
  `+1/16πG`. The choice "depends on the values of the conserved cosmological parameters" (refs. 27, 28, Boyle–Turok).
- §IV: Wetterich's equation (3) with the optimised cutoff, `R_k(z) = (k⁴ − z)Θ(k⁴ − z)` for `Δ₄`; the traces (4); the heat
  kernel (5)–(10); the flow of the gravitational action (11); the beta functions (12):
  `β_{Λ/G} = (k⁴/4π)(n₀ − 2n½ + 2n₁ + 2n₀′)`, `β_{1/G} = (k²/6π)(n½ − 4n₁ + n₀′)`,
  `β₁ = ((3/2)n₀ + (9/2)n½ + 18n₁ − 12n₀′)/((4π)²180)`, `β₂ = (−½n₀ − (11/4)n½ − 31n₁ + 14n₀′)/((4π)²180)`, `β₃ = 0`,
  `β₄ = (n₀ + 3n½ − 18n₁ + 12n₀′)/((4π)²180)`; their solutions (13).
- §V: for the Standard Model (`n₁ = 12`, `n₀ = 4`, `n₀′ = 0`, `n½ = 45` or `48`) the vacuum energy runs to `−∞`; with
  right-handed neutrinos `G` does not run, so `G̃ = k²G` diverges; without them `G` has a pole at the Planck scale.
- §VI: the dimensionless fixed points (14), `Λ̃* = 3(n₀ − 2n½ + 2n₁ + 2n₀′)/(4(n½ − 4n₁ + n₀′))`,
  `G̃* = 12π/(n½ − 4n₁ + n₀′)`; `k̃² = 1/G(k)` (15); the action at the fixed point (16); the simultaneous fixed point of
  `(λ, λ₁, λ₂, λ₃)` with `λ* = 0` iff (17) `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0`. Point 1: (17) is what makes `β_{Λ/G}`, `β₁`,
  `β₂`, `β₃` vanish, and then every `⟨T…T⟩` is UV finite (Osborn–Petkou). Point 4: with `n₁ = 12`, (17) needs `n½ = 48`,
  three generations with right-handed neutrinos, and `n₀′ = 36`.
- Intro: an FT scalar has twice the degrees of freedom of a KG scalar, so at (17) bosons and fermions balance and "the ratio
  of vector, spinor, and scalar degrees of freedom is 1 : 4 : 6, as in maximal (N = 4) flat spacetime supersymmetry".
- Checked by hand here: `β₁ = (3/2)·[n₀ + 3n½ + 12n₁ − 8n₀′]/(…)` and `β₂ = −½·[n₀ + (11/2)n½ + 62n₁ − 28n₀′]/(…)` are the
  `c` and `a` anomaly brackets (16b), (16a) of Boyle–Turok arXiv:2110.06258, and `β_{Λ/G}` is its vacuum-energy bracket
  (13); so (17) is the 2021 condition. On the ray, `β_{1/G} ∝ n₀′ = 3n₁ ≠ 0` and `β₄ ∝ 30n₁ ≠ 0`.

**Proposed, not derived.** The free-field approximation for the Standard Model at high energy; that the divergences "simply
must cancel"; a composite Higgs built from FT scalars, with the weak scale from an asymptotically free FT coupling; that the
Lorentzian continuation of FT scalars is consistent (deferred to Bateman–Turok, the hidden ghost parity paper).

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (12), (17), §VI point 1 | `β_{Λ/G}`, `β₁`, `β₂`, `β₃` vanish iff `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0` | `RH.HartnollTurok.btv_fixed_ray`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:337`: `(n0 - 2 * nh + 2 * n1 + 2 * n0' = 0 ∧ 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0 ∧ -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) ↔ (nh = 4 * n1 ∧ n0' = 3 * n1 ∧ n0 = 0)` | same statement | over `ℚ`; `β₃ ≡ 0` is left out because it is zero; `β_{1/G}` and `β₄` are not stated |
| (14), §VI point 4 | at `(n₁, n½, n₀, n₀′) = (12, 48, 0, 36)`: `Λ̃* = 0`, `G̃* = 12π/36` | `RH.HartnollTurok.btv_standard_model`, `HartnollTurok.lean:349`: `((48 : ℚ) = 4 * 12 ∧ (36 : ℚ) = 3 * 12) ∧ (48 : ℚ) - 4 * 12 + 36 = 36 ∧ (0 : ℚ) - 2 * 48 + 2 * 12 + 2 * 36 = 0` | same statement | arithmetic only; `G̃*` itself is not defined in Lean |
| §VI point 4, "36 FT scalars" | `n₀′ = 3n₁ = 36` | `VacuumStability.btv_ft_scalar_count`, `Vendor/Whole/Nov17/ThesisFinalX15SelfEnergySynthesis/YMClosure/VacuumStability.lean:62`: `Z_B * Z_B = 36` (with `def Z_B : Nat := 6`) | analogy only | the paper's 36 is `3 × 12` gauge fields; the thesis file's is `6²`, proved by `decide`, with no derivation linking the two |
| Intro, "1 : 4 : 6 as in N = 4" | the fixed ray has the field ratio of N = 4 super-Yang–Mills, counting an FT scalar as two KG scalars | `RH.CellDefect.flat_iff`, `Vendor/Whole/Dec28/CellDefect/Cell.lean:214`: `(∀ x ∈ Ioo (0 : ℝ) 1, density f s x = 0) ↔ f = 4 ∧ s = 6`; `cell_running`, same file `:200`: `∫ x in (0 : ℝ)..1, density f s x = 11 / 3 - 2 / 3 * f - 1 / 6 * s` | analogy only | the tree's condition is the one-loop gauge running on the positive Grassmannian cell, with six KG scalars; BTV's is the gravitational running, with three FT scalars. N = 4 content with KG scalars (`n₁ = 1, n½ = 4, n₀ = 6, n₀′ = 0`) gives `β₁ ∝ 45 ≠ 0`, off the BTV ray |
| §III, "near the bang, where the universe is radiation-dominated and a(τ) ∝ τ" | the conformal rotation `τ → −iτ_E`, `a → −ia_E` is seen near the bang | `RH.GravityLaw.Friedmann.einstein_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:40` (in conformal time, Einstein's equations with radiation are `a′² = turning Λ K r (a²)/3`, so `a′² → r/3` as `a → 0`); `RH.GravityLaw.Friedmann.IsUniverse.sheetSwap`, `Friedmann.lean:220` (`a(η) ↦ −a(−η)` maps universes to universes) | same object, different statement | the tree has the radiation universe from the field equations and its reflection `a ↦ −a(−η)`; the Euclidean rotation and the sign of the Euclidean Einstein–Hilbert term are not in Lean |
| §III | the conformal continuation is fixed by the conserved parameters; realistic values are radiation to de Sitter | `RH.HartnollTurok.turok_eq6_wdw`, `HartnollTurok.lean:159`: for `0 < lam`, `0 < r`, `κ ≠ 0` and `lap 2 s = λr/(3κ)²`, `turokX (cay s) = (3κ)²/(λr) ∧ ((3κ)² < 4λr ↔ s.re = 1/2 ∧ s.im ≠ 0) ∧ (4λr < (3κ)² ↔ s.im = 0 ∧ s.re ≠ 1/2)` | same object, different statement | the paper's "realistic values" are the close-to-flat universes, which the tree puts on the line `Re s = ½`; the paper does not use the trichotomy, and the tree says nothing about the Wick rotation |

Searched with no further hit (`rg --no-ignore -i` over `Vendor Theorems Definitions`, `*.lean`): `Fradkin`, `Tseytlin`,
`Paneitz`, `Seeley`, `Wetterich`, `Weyl anomaly`, `a.anomaly`, `c.anomaly`, `gravitational beta`, `conformal Wick`. The
heat-kernel files the tree has (`Dec24/TorusContinuum`, `Dec26/ScratchAlpha`, `Dec18/SethWilsonNotes/TorusTwoD`) are about the
lattice torus, not Seeley–DeWitt coefficients on a curved background.

### (c) What each side has that the other lacks

- **The library adds nothing to the paper's computation and takes nothing from it beyond the linear algebra.** `btv_fixed_ray`
  is the paper's (17) with the paper's coefficients typed in; the coefficients themselves (the heat kernel, the FT operator,
  the ERGE) are not in Lean. What the Lean does settle is that the three forms have rank three, so the solution set is one
  ray; the paper asserts the uniqueness ("the unique solution" in 2110.06258) without displaying the rank.
- **What the paper has and the tree lacks:** `β_{1/G}`, the running of `G` and its softening as `k⁻²` (13), (15), Fig. 1; the
  anomaly reading of `β₁`, `β₂`; the UV finiteness of all `⟨T…T⟩`; the conformal Wick rotation.
- **A question the tree's dictionary sharpens.** The paper ties its Euclidean continuation to the cosmological parameters
  "for realistic values". In the tree, `turok_eq6_wdw` and `RH.SheetSwap.close_to_flat_iff` (`SheetSwap.lean:144`) split those
  parameters into close to flat (`s` on the line, over-extremal hole), Einstein static (`s = ½`, extremal) and far from flat
  (`s` real, sub-extremal). The conformal rotation `a → −ia_E` is argued near the bang only (`a ∝ τ`); whether it is the
  right continuation on the far-from-flat branch, where the universe has two real turning points, the paper does not say.
- **The N = 4 coincidence is not the same statement.** The tree proves that the gauge running vanishes pointwise on the cell
  exactly for four Weyl fermions and six scalars (`flat_iff`); BTV's gravitational running vanishes for four Weyl fermions
  and three FT scalars. The two agree only under the paper's count of an FT scalar as two scalars, and N = 4 itself is off
  the BTV ray.

### (d) What is going on

This paper is the hinge of Turok's programme: one condition on the field content, `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0`,
cancels the vacuum energy, both Weyl anomalies and the running of every gravitational coupling. With the Standard Model's
twelve gauge fields it asks for exactly three generations with right-handed neutrinos. The price is 36 four-derivative
scalars, whose ghost problem the next two papers (2607.00096, 2608.12210) try to cure. The tree holds the condition as
`btv_fixed_ray`, a statement about three integer linear forms, and does not compute those forms. The tree's own content
touches the paper at two points. Its quadratic trichotomy is the cosmological input the paper's Wick rotation depends on.
Its cell computation (`flat_iff`) is a second "vanishing running selects N = 4" statement, for gauge rather than gravitational
running. Neither is joined to the paper in Lean. The 36 of the thesis's `btv_ft_scalar_count` is a numerical coincidence,
`6²`, not a derivation.

### Earlier claims that did not hold, or held only in part

- `VacuumStability.lean` module docstring, "144 = σ₁ × Z_B² = 4 × 36 = Bekenstein × BTV" and `btv_ft_scalar_count` ("The BTV FT
  scalar count: n₀' = 36 = Z_B²"): the Lean proves `6 * 6 = 36`; it does not connect `Z_B` to the paper's `3n₁`.
- `09_2509.09346_fixed_points_classical_gravity_BTV_2025_READ.md`: its equations, numbers and the anomaly hand-check all
  agree with the text. No claim there fails.
- `TUROK_RECENT_READING.md`, row (14): "`RH.HartnollTurok.btv_standard_model`" against `G̃* = 12π/(n½ − 4n₁ + n₀′)`. The Lean has
  the arithmetic `48 − 48 + 36 = 36`, not `G̃*`.
