import Mathlib
import Vendor.Whole.Dec30.ThesisCh9.Checks
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Theorems.Thm_RH_Connect_CoxeterFrobenius_trace_59
import Definitions.Def_RH_Lattice_MassFormula
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.3.5–§9.5.10: the QED ladder's integers, the nuclear table, the Monster triple

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, §9.3.5–§9.3.6, §9.5. Tom's statements
(`Framework/YangMills/{QEDLoopCoefficients, QEDPrecisionApplications, QEDDenominatorRule, C5Mechanism}.lean`,
`Brandt/NuclearBindingSEMF.lean`, there `by sage`, i.e. `sorry`) under his names, grounded where the tree has the object.

**Speculative.** Every match of a loop coefficient, a nuclear coefficient or a precision observable to a framework integer is
the chapter's reading; here only the arithmetic is proved, and the objects of the tree where the integers come from.

**Joined.**
* The loop hierarchy's class numbers are the dimensions of the tree's good level certificates at 167, 197, 263, 349
  (`loop_hierarchy_distances`): `29 − 17 = 12`, `23 − 17 = 6`, `17 − 15 = 2`.
* The "cross-loop prime pattern" is forced by the degree (the tree's `RH.ThesisCh9.primeFactors_window`): the primes of
  `nⁿ(n + 1)⋯(2n − 1)` are all primes below `2n`, so `13` at `ℙ¹³[7]` tests nothing (`cross_loop_forced`).
* The negative zeta values are the tree's `RH.ZetaLadder.riemannZeta_neg_odd_values` (`negative_zeta_chain`).
* The magic numbers `20`, `50`, `89` are the tree's walk counts: `tr T₄(167) = 20`, `tr B₂(167)² = 50`, `tr B₂(349)² = 89`
  (`magic_walk_counts`).
* Co-59: `a₅₉(E₁₉₇) = 0`, `#E₁₉₇(𝔽₅₉) = 60` (the tree's `RH.Connect.CoxeterFrobenius.trace_59`); new here: `#E₁₉₇(𝔽₇₁) = 64`,
  `a₇₁ = 8`, `a₇₁² − 71 = −7` (`e197_at_71`).
* The golden eigenform's integer values `a₅ = −1`, `a₁₁ = 0`, `a₄₇ = 7` (the chapter's first "fence posts") are the tree's
  golden table (`fence_posts`); the larger ones (`109, …, 1021`) lie past the tree's table (`q ≤ 97`).

**Corrections to the chapter.**
* "By von Staudt–Clausen, Bernoulli denominators are products of primes from `{2, 3, 5, 7}`": not so past `B₈`;
  `ζ(−9) = −1/132` and `11 ∣ 132` (`bernoulli_eleven`): von Staudt's primes are those `p` with `p − 1 ∣ 2k`.
* "Every convergent denominator of `log₂3`, `log₂5` is `{2, 3, 5}`-smooth": `41`, `53`, `59` are primes
  (`convergents_not_smooth`).
* `43` (in `ζ(5)`'s `−215/24`) is not a supersingular/Monster prime (`forty_three`), as the chapter itself says.

**Why things are.** The QED rationals are what they are; what is structural here is only that small denominators built from
`2, 3, 5` and numerators near `144 = 12²` recur, which the chapter reads as cavity counts.
-/

set_option autoImplicit false

attribute [local instance 2000] Int.decLt Int.decLe Int.decEq

namespace RH.Thesis.Framework.YangMills

/-! ## §9.5.1–§9.5.3: the loop coefficients' integers -/

/-- `C₁ = 1/2`, and the Schwinger numerator `288 = 2·144 = 2·NB₆`. -/
theorem schwinger_numerator : (288 : ℤ) = 2 * RH.Thesis.Framework.Constants.NB₆ := by
  rw [RH.Thesis.Framework.Constants.NB₆_eq]; norm_num

/-- **The ten `C₃` rationals' integers** (Laporta–Remiddi 1996), Tom's `c3_*`: `17101 = 7²·349`, `810 = 2·3⁴·5`,
`139 = 144 − 5`, `18 = 3·6`, `298 = 2·149`, `149 = 144 + 5`, `139 + 149 = 288`, `83 = 49 + 34`, `72 = 12·6`, `100/3 = 4·25/3`,
`215 = 5·43`, `2160 = 2⁴3³5`, `28259 = 7·11·367`, `367 = 349 + 18`, `5184 = 2⁶3⁴`; `239` and `367` are prime. -/
theorem c3_integers :
    (17101 : ℕ) = 7 ^ 2 * 349 ∧ (810 : ℕ) = 2 * 3 ^ 4 * 5 ∧ (139 : ℕ) = 144 - 5 ∧ (18 : ℕ) = 3 * 6 ∧ (298 : ℕ) = 2 * 149 ∧
      (149 : ℕ) = 144 + 5 ∧ (139 + 149 : ℕ) = 288 ∧ (83 : ℕ) = 49 + 34 ∧ (72 : ℕ) = 12 * 6 ∧ (100 : ℕ) = 4 * 5 ^ 2 ∧
      (215 : ℕ) = 5 * 43 ∧ (2160 : ℕ) = 2 ^ 4 * 3 ^ 3 * 5 ∧ (28259 : ℕ) = 7 * 11 * 367 ∧ (367 : ℕ) = 349 + 18 ∧
      (5184 : ℕ) = 2 ^ 6 * 3 ^ 4 ∧ (239 : ℕ).Prime ∧ (367 : ℕ).Prime ∧ (349 : ℕ).Prime := by
  norm_num

/-- **The denominator rule at `C₃`** (Tom's `c3_denominator_rule`): `810, 18, 9, 72, 24, 2160, 5184` are products of `2, 3, 5`. -/
theorem c3_denominator_rule :
    (810 : ℕ) = 2 * 3 ^ 4 * 5 ∧ (18 : ℕ) = 2 * 3 ^ 2 ∧ (9 : ℕ) = 3 ^ 2 ∧ (72 : ℕ) = 2 ^ 3 * 3 ^ 2 ∧ (24 : ℕ) = 2 ^ 3 * 3 ∧
      (2160 : ℕ) = 2 ^ 4 * 3 ^ 3 * 5 ∧ (5184 : ℕ) = 2 ^ 6 * 3 ^ 4 := by norm_num

/-- **`43` is not a supersingular prime**: it is not in the tree's `monsterPrimes`. -/
theorem forty_three : (43 : ℕ) ∉ RH.Thesis.PackingMass.monsterPrimes := by decide

/-! ## §9.5.2: the loop hierarchy -/

/-- **The class numbers** `15, 17, 23, 29` at `167, 197, 263, 349` are the sizes of the tree's good certificates, and their
distances from the electron's `17` are `2, 6, 12`. -/
theorem loop_hierarchy_distances :
    (∃ c : RH.FillM8.BrandtCert 15, c.Good 167) ∧ (∃ c : RH.FillM8.BrandtCert 17, c.Good 197) ∧
      (∃ c : RH.FillM8.BrandtCert 23, c.Good 263) ∧ (∃ c : RH.FillM8.BrandtCert 29, c.Good 349) ∧
      (29 - 17 = 12 ∧ 23 - 17 = 6 ∧ 17 - 15 = 2) :=
  ⟨⟨RH.FillM8.c167, RH.FillM8.good167⟩, ⟨RH.FillM8.c197, RH.FillM8.good197_vendored⟩,
    ⟨RH.FillM8.c263, RH.FillM8.good263⟩, ⟨RH.ThesisCh4.c349, RH.ThesisCh4.c349_good⟩, by norm_num⟩

/-! ## §9.5.4, §9.5.7: Picard–Fuchs integers, the cross-loop pattern, `C₅` -/

/-- `256 = 4⁴`, `16384 = 4⁷`, `3360 = 2⁵·3·5·7`, `46656 = 6⁶`, `10103940 = 2²·3⁸·5·7·11` (Tom's `cross_loop_pattern` data). -/
theorem picard_fuchs_integers :
    (256 : ℕ) = 4 ^ 4 ∧ (16384 : ℕ) = 4 ^ 7 ∧ (3360 : ℕ) = 2 ^ 5 * 3 * 5 * 7 ∧ (46656 : ℕ) = 6 ^ 6 ∧
      (10103940 : ℕ) = 2 ^ 2 * 3 ^ 8 * 5 * 7 * 11 := by norm_num

/-- **The cross-loop prime pattern is forced by the degree** (the tree's `RH.ThesisCh9.primeFactors_window`, `primes_seven`). -/
theorem cross_loop_forced (n : ℕ) (hn : 1 ≤ n) :
    (n ^ n * ∏ k ∈ Finset.Ico (n + 1) (2 * n), k).primeFactors = (Finset.range (2 * n)).filter Nat.Prime :=
  RH.ThesisCh9.primeFactors_window n hn

/-- **The `C₅` window** (the tree's `RH.ThesisCh9.fractions_within`): seventeen small fractions put `−3C₄ + a/b` within
Volkov's error, so a correction chosen among them is not selected by it (the chapter withdrew "5.8906" on the same ground). -/
theorem c5_window : RH.ThesisCh9.window.length = 17 ∧ (2, 13) ∈ RH.ThesisCh9.window := RH.ThesisCh9.fractions_within

/-! ## §9.5.8: the denominators and the fence posts -/

/-- **Correction**: the convergent denominators `41, 53` of `log₂3` and `59` of `log₂5` are primes above 5. -/
theorem convergents_not_smooth : (41 : ℕ).Prime ∧ (53 : ℕ).Prime ∧ (59 : ℕ).Prime := by norm_num

/-- The generalised pentagonal numbers `GP(k) = k(3k − 1)/2`: `GP(−2) = 7`, `GP(3) = 12`. -/
theorem pentagonal : (-2 : ℤ) * (3 * -2 - 1) / 2 = 7 ∧ (3 : ℤ) * (3 * 3 - 1) / 2 = 12 := by norm_num

open RH.ThesisCh4.HeckeLadder in
/-- **The first fence posts**: on the golden plane `T₅ = −1`, `T₁₁ = 0`, `T₄₇ = 7` (integers: the golden eigenform's `a_q`
is rational there). -/
theorem fence_posts : OnGolden B5 (-1) 0 ∧ OnGolden B11 0 0 ∧ OnGolden B47 7 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## §9.5.9: the negative zeta chain -/

/-- **`ζ(−1)⁻¹ = −12`, `ζ(−5)⁻¹ = −252 = −12·3·7`, `ζ(−7)⁻¹ = 240`** (the tree's zeta ladder). -/
theorem negative_zeta_chain :
    (riemannZeta (-1))⁻¹ = -12 ∧ (riemannZeta (-5))⁻¹ = -252 ∧ (riemannZeta (-7))⁻¹ = 240 ∧ (252 : ℕ) = 12 * 3 * 7 := by
  obtain ⟨h1, -, h5, h7, -⟩ := RH.ZetaLadder.riemannZeta_neg_odd_values
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [h1]; norm_num
  · rw [h5]; norm_num
  · rw [h7]; norm_num

/-- **Correction: the prime 11 enters at `ζ(−9) = −1/132`**, `132 = 2²·3·11`. -/
theorem bernoulli_eleven : riemannZeta (-9) = -1 / 132 ∧ (132 : ℕ) = 2 ^ 2 * 3 * 11 := by
  obtain ⟨-, -, -, -, h9, -⟩ := RH.ZetaLadder.riemannZeta_neg_odd_values
  exact ⟨h9, by norm_num⟩

/-- The cross-sector integers: Lamb `139/32`, `32 = 2⁵`; Breit `17/8`; the five-loop count `12672 = 8·11·144`; `f_π`'s
`130 = 2·5·13`; proton radius `147/141 = 49/47`, `147 = 144 + 3`, `141 = 144 − 3`; HVP `149/144`; `g_p/2`'s `137/49`;
positronium `7/12`; `Δr = 5/144`; Λ's `145/144`. All speculative readings. -/
theorem precision_integers :
    (32 : ℕ) = 2 ^ 5 ∧ (12672 : ℕ) = 8 * 11 * 144 ∧ (130 : ℕ) = 2 * 5 * 13 ∧ (147 : ℚ) / 141 = 49 / 47 ∧
      (147 : ℕ) = 144 + 3 ∧ (141 : ℕ) = 144 - 3 ∧ (149 : ℕ) = 144 + 5 ∧ (145 : ℕ) = 144 + 1 ∧ (147 : ℕ) = 3 * 7 ^ 2 := by
  norm_num

/-! ## §9.3.5–§9.3.6: the nuclear table -/

/-- **The magic numbers' walk counts**: `20 = tr T₄(167)`, `50 = tr B₂(167)²`, `89 = tr B₂(349)² = F₁₁`; and
`28 = 4·7`, `82 = 2(4² + 5²)`, `126 = 9·14`; the shell capacities are `2, 6, 12, 8, 22, 32, 44`. -/
theorem magic_walk_counts :
    (RH.MeasurementFrobenius.heckePowM 2 RH.Thesis.Framework.Brandt.B167 2).trace = 20 ∧
      (RH.Thesis.Framework.Brandt.B167 ^ 2).trace = 50 ∧
      (RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 ^ 2).trace = 89 ∧ Nat.fib 11 = 89 ∧
      (28 : ℕ) = 4 * 7 ∧ (82 : ℕ) = 2 * (4 ^ 2 + 5 ^ 2) ∧ (126 : ℕ) = 9 * 14 ∧
      ([8, 20, 28, 50, 82, 126] : List ℤ).zipWith (· - ·) [2, 8, 20, 28, 50, 82] = [6, 12, 8, 22, 32, 44] := by
  have h6 := RH.ThesisCh5.HeckeTable.hecke_six_traces
  have hw := RH.ThesisCh5.HeckeTable.tower_walks
  refine ⟨h6.1, RH.Thesis.Framework.Brandt.b167_sq_trace, ?_, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  have := hw.2.2
  simp only [Prod.mk.injEq] at this
  exact this.2.1

/-- The SEMF fractions (speculative): `63/4 = 15.75`, `89/5 = 17.8`, `5/7`, `24`, `(5√5)² = 125`, `63 = 7·9`, `56 = 8·7`. -/
theorem semf_arith :
    (63 : ℚ) / 4 = 1575 / 100 ∧ (89 : ℚ) / 5 = 178 / 10 ∧ (63 : ℕ) = 7 * 9 ∧ (56 : ℕ) = 8 * 7 ∧
      (5 * √5 : ℝ) ^ 2 = 125 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## §9.3.6: Co-59 and the Monster triple -/

/-- **`a₅₉ = 0`, `#E₁₉₇(𝔽₅₉) = 60 = 5·12`** (the tree's `trace_59`), `196883 = 47·59·71`. -/
theorem e197_at_59 : RH.Connect.CoxeterFrobenius.aP 59 = 0 ∧ RH.Connect.CoxeterFrobenius.numPoints 59 = 5 * 12 ∧
    (196883 : ℕ) = 47 * 59 * 71 :=
  ⟨RH.Connect.CoxeterFrobenius.trace_59.1, by rw [RH.Connect.CoxeterFrobenius.trace_59.2], by norm_num⟩

/-- **`#E₁₉₇(𝔽₇₁) = 64`**, so `a₇₁ = 8` and `a₇₁² − 71 = −7` (Tom's `e197_sym2_at_71`). -/
theorem e197_at_71 : RH.Connect.CoxeterFrobenius.numPoints 71 = 64 ∧ RH.Connect.CoxeterFrobenius.aP 71 = 8 ∧
    RH.Connect.CoxeterFrobenius.aP 71 ^ 2 - 71 = -7 := by
  have h : RH.Connect.CoxeterFrobenius.numPoints 71 = 64 := by
    unfold RH.Connect.CoxeterFrobenius.numPoints; decide +kernel
  have ha : RH.Connect.CoxeterFrobenius.aP 71 = 8 := by
    unfold RH.Connect.CoxeterFrobenius.aP; rw [h]; norm_num
  exact ⟨h, ha, by rw [ha]; norm_num⟩

/-! ## §9.5.10b: the photon's value at the Monster primes -/

/-- **`p + 1` at the Monster primes below 50** (the tree's `monsterPrimes`): `3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 42, 48`, and
the chapter's pair products `(p + 1)(p' + 1)` over `{2,7}, {3,5}, {11,13}, {17,19}, {23,29}, {31,41}` are `24` times
`1, 1, 7, 15, 30, 56`. Readings of the values as framework constants are the chapter's. -/
theorem monster_photon_values :
    (∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47] : List ℕ), p ∈ RH.Thesis.PackingMass.monsterPrimes) ∧
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47] : List ℕ).map (· + 1) =
        [3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 42, 48] ∧
      ([(2, 7), (3, 5), (11, 13), (17, 19), (23, 29), (31, 41)] : List (ℕ × ℕ)).map (fun pr => (pr.1 + 1) * (pr.2 + 1)) =
        [24 * 1, 24 * 1, 24 * 7, 24 * 15, 24 * 30, 24 * 56] := by
  refine ⟨?_, by decide, by decide⟩
  decide

end RH.Thesis.Framework.YangMills
