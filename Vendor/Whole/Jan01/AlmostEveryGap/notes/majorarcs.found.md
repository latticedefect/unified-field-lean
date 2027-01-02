# A4 `MajorArcs.lean`: found-table (2027-01-01)

Searched the whole disk (`lean_tree_search` over every folder, `lean_local_search`, Mathlib source) for: the arcs'
reduction and separation (`|a/q − a'/q'| ≥ 1/(qq')`, Farey), Hölder's formula `Σ_{(a,q)=1} e(ah/q) = c_q(h)`, the bound
`|Σ_{n ≤ x} e(nβ)| ≤ 1/(2|β|)`, the harmonic of the flat wave, periodic interval integrals, `∫ x^{−2}`, `Σ 1/q² ≤ 2`, the count
of reduced fractions, and bounds for `Σ_q |μ² c_q(h)/φ(q)²| q` in mean square over `h`.

| step | needed | found | where | use here |
|---|---|---|---|---|
| (i) the fringe | `‖S(a/q+β) − μ(q)/φ(q)·T(β)‖ ≤ C √(qx) log⁴x (1 + |β|x)` | `RH.AlmostEveryGap.bright_fringe` (A2, built) | `BrightFringes.lean:671` | on each arc, `|β| x ≤ Q/q` |
| (i) Bessel | `Σ_{h∈H} ‖∫₀¹ f e(−hα)‖² ≤ ∫₀¹ ‖f‖²` | `RH.AlmostEveryGap.bessel` (A1, built) | `Fringes.lean` | `f = Σ_arcs 1_arc (|S|² − |M|²)` |
| (i) `Σ_{q ≤ Q} 1/q² ≤ 2` | | `sum_Ioo_inv_sq_le` | Mathlib `Analysis/PSeries.lean:406`; used in `Ports/OpenaiErh/.../ABC/Count/Concentration.lean:124` | the arcs' energy |
| (i) reduced fractions `a ∈ [0, q]` | `≤ φ(q) + 1 ≤ 2φ(q)` | `Nat.totient_eq_card_coprime` | Mathlib; used in `Vendor/Whole/Jan01/BoundaryPoisson/HeightZeta.lean:93` | count of arcs at `q` |
| arcs: reduction | `a/q = a'/q'`, `gcd(a',q') = 1` | `Int.exists_gcd_one'` (as in `faint_background`) | Mathlib; `BrightFringes.lean:1021` | bright ⇒ on a reduced arc, `0 ≤ a' ≤ q'` |
| arcs: separation | distinct reduced `a/q`, `a'/q'` with `q, q' ≤ Q` are `≥ 1/(qq')` apart; arcs disjoint when `2Q² < x` | no Lean statement in the tree (Farey files in `Ports/OpenaiErh/.../Farey.lean` are edges of the Farey graph, not this) | — | proved here from `aq' ≠ a'q ⇒ |aq' − a'q| ≥ 1` and `Nat.Coprime.dvd_of_dvd_mul_left` |
| (ii) Hölder | `Σ_{1≤a≤q, (a,q)=1} e(−ah/q) = Σ_{d∣(q,h)} μ(q/d) d` | only the case `h = 1`: `BrightFringes.sum_coprime_roots`; its helpers `sum_moebius_gcd_divisors`, `sum_Icc_gcd_divisors_comm`, `sum_filter_dvd_Icc`; `ramSum` in `intake/raw/lattice_collab/.../MixedCellIdentities.lean:38` is the divisor form only | `BrightFringes.lean:174–234` | proved here by the same Möbius inversion, with `Σ_{m ≤ M} e(−mh/M) = M·[M ∣ h]` (`geom_sum_eq`, `Complex.exp_eq_one_iff`) and `Nat.sum_div_divisors` |
| (ii) flat wave harmonic | `∫₀¹ |T|² e(−hα) = x − h` | the same computation for `S`: `Fringes.harmonic_eq_nat`, `Fringes.integral_ee_int` | `Fringes.lean` | redone for `T` (weights `1`) |
| (ii) `|T(β)| ≤ 1/(2|β|)` | geometric sum and `|e(β) − 1| ≥ 4|β|` | inline in `Ports/GrhCompact/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean:54` (not a lemma; GrhCompact's import resets instance priorities); `Complex.norm_exp_I_mul_ofReal_sub_one`, `Real.mul_le_sin` | Mathlib `Analysis/Complex/Trigonometric.lean:973`, `Trigonometric/Bounds.lean:82` | proved here |
| (ii) tail integral | `∫_δ^{1/2} β^{−2} = 1/δ − 2` | `integral_zpow`, `intervalIntegrable_zpow` | Mathlib; used `Vendor/P2M/Sol/S_Zeta23_MV_Adm_integral_inv_four_Icc.lean:91` | `|∫_{|β|≥δ} |T|² e(−hβ)| ≤ 1/(2δ)` |
| (ii) periodicity | `∫_{−1/2}^{1/2} = ∫₀¹` | `Function.Periodic.intervalIntegral_add_eq` | Mathlib `IntervalIntegral/Periodic.lean:346`; used e.g. `Vendor/Whole/Dec22/HartnollAdelic/Whittaker.lean:177` | the flat wave's harmonic on `[−1/2, 1/2]` |
| (ii) the fringes' error in mean square | `Σ_q |μ² c_q(h)/φ²| √q ≤ e^S A(h)`, `Σ_{h≤x} A(h)² ≤ e^S x` | `SingularSeries.rankin`, `SingularSeries.sum_Afac_sq_le` (A3, built) | `SingularSeries.lean:277, 366` | `|Σ_q fringeTerm·(J_q − (x−h))| ≤ x e^S A(h)/(2√Q)`, so the mean square is `≤ e^{3S} x³/(4Q)` |
| indicator integrals | `∫ 1_s f = ∫_s f`, restrict of restrict | `MeasureTheory.integral_indicator`, `Measure.restrict_restrict`, `integral_Icc_eq_integral_Ioc` | Mathlib | each arc's integral over `[0, 1]` |

Route. On `[0, 1]` the bright set is the disjoint union of the closed arcs at reduced `a/q`, `1 ≤ q ≤ Q`, `0 ≤ a ≤ q` (at `q = 1`
the two ends). `f := Σ_arcs 1_arc (|S|² − |M_{q,a}|²)`, `G := Σ_arcs 1_arc |M_{q,a}|²`, so `1_bright |S|² = f + G` on `[0, 1]`.
(i) `bessel` on `f`, and `|f|² ≤ Σ_arcs 1_arc (E_q(E_q + 2x/φ(q)))²` with `E_q = 2C√(qx) log⁴x · Q/q`: `∫|f|² ≤ 256(C⁴+C²) x^{11/4} log¹⁶ x`.
(ii) `∫₀¹ G e(−hα) = Σ_q fringeTerm q h · J_q(h)`, `J_q(h) = ∫_{−δ_q}^{δ_q} |T|² e(−hβ)`, `|J_q(h) − (x − h)| ≤ qx/(2Q)`, and A3's
Rankin bound. One import more than listed in the brief: `SingularSeries` (A3, built), for `rankin` and `sum_Afac_sq_le`.

## Outcome (2027-01-01)

`MajorArcs.lean` built in the queue (`Build completed successfully`, 30044 jobs; largest Lean process 11.9 GB). `bright_integral` as fixed,
`[propext, Classical.choice, Quot.sound]`. The constant is `C = 512 (C_b⁴ + C_b²) + 2 e^{3S}` (`C_b` from `bright_fringe`,
`S = SingularSeries.Ssum`). Imports: `Defs`, `Fringes`, `BrightFringes`, and `SingularSeries` (A3) for `rankin`, `sum_Afac_sq_le`.
Helpers in `RH.AlmostEveryGap.MajorArcs`: `ee_int`, `ee_nat_mul`, `exists_int_of_ee_eq_one`, `flatWave_mul_sub` (geometric sum),
`norm_flatWave_le_inv` (`|T(β)| ≤ 1/(2|β|)`), `flat_harmonic` (`∫₀¹ |T|² e(−hα) = x − h`), `flat_harmonic_half`, `Jq`, `tail_bound`
(`|J_δ(h) − (x − h)| ≤ 1/(2δ)`), `δq`, `arc`, `mdl`, `Aq`, `idx`, `mem_arc_of_bright`, `sep_false`, `arcs_disjoint`, `fD`, `G`,
`integrand_eq` (`1_bright |S|² = f + G` on `[0, 1]`), `integral_split`, `geom_ee`, `holder` (Hölder's formula for `c_q(h)`), `Aq_eq`,
`integral01_indicator`, `shift_integral`, `arcs_at_q`, `model_integral`, `FringeBound`, `Eq_`, `Bq`, `arc_bound`, `fD_sq_le`, `memLp_fD`,
`energy_integral`, `card_Aq_le`, `per_q_alg`, `energy_sum`, `error_at_h`, `error_sum`.
