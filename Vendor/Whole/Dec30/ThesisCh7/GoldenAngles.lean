import Vendor.Whole.Dec30.ThesisCh7.QuarkDynkin

/-!
# The golden form's Hecke values at 3, 5 and 7: `μ − 1`, `−1`, `−2 − μ`, and their normalised squares

Tom, 2026-12-30: "keep going"; before it, "speculate and try and massage this in", "test it out chase all this", "Find the q-assignment rule".

**In plain words.** The golden wave of `B₂(167)` (the two vectors `gold1`, `gold2` on the path `4–8–7–6`, `QuarkDynkin.lean`) is a wave of every
Hecke step at once. Here its values at the steps of degree 3, 5 and 7 are computed exactly, and the squares of their cosines, `a_q² / 4q`, the
share of a step of degree `q` that the wave keeps: for the mode with `B₂ = −φ` they are `1/(12φ²)`, `1/20`, `5φ²/28`; for the mode with
`B₂ = 1/φ` they are `φ²/12`, `1/20`, `5/(28φ²)`.

## What is here

* `B5_167`, `B7_167`: the Brandt matrices of degree 5 and 7 at level 167 (Sage, `BrandtModule(167).hecke_matrix(q)`, the ordering of `B167`);
  **`b5_ward`**, **`b7_ward`**: rows sum to `6` and `8`; **`b5_comm`**, **`b7_comm`**: both commute with `B₂(167)`.
* **`golden_five`**: `B₅ = −1` on both golden vectors. **`golden_seven`**: `B₇ = B₂ − 2` on them. With chapter 7's `golden_hecke_sum`
  (`B₃ = −1 − B₂`) the three steps are polynomials in `B₂` on the golden plane.
* **`golden_values`**: for `μ² = μ + 1`, on the golden vector `gold1 + μ gold2` the steps act by `−μ` (2), `μ − 1` (3), `−1` (5), `−2 − μ` (7).
* **`seven_square`**: `(2 + μ)² = 5μ²`. **`golden_shares`**: the normalised squares `(μ − 1)²/12`, `1/20`, `5μ²/28`.
  **`shares_phi`**, **`shares_psi`**: at `μ = φ`: `1/(12φ²)`, `1/20`, `5φ²/28`; at `μ = ψ`: `φ²/12`, `1/20`, `5/(28φ²)`.
* **`five_ramified`**: at `q = 5` the share is the same for both modes, `1/20 = (1/(2√5))²`.

**What it teaches.** On the golden plane every Hecke step is `a + b B₂` with integers `a, b` (`b = 0` at the prime 5, which ramifies in
`ℚ(√5)`), so the wave's Hecke values at the three perfect-code distances 3, 5, 7 (`RH.PerfectCodes.perfect_codes`) are three golden numbers.

**A reading, speculative, not a theorem (chapter 7 work of 2026-12-30, hypotheses H1 and H2).** Taken as mass ratios between neighbouring
quarks, the shares give `m_u/m_d = 5φ²/28 = 0.4675` (FLAG `0.465(24)`), `m_d/m_s = 1/20` (FLAG about `1/19.95`), `m_c/m_b = φ²/12`, so
`m_b/m_c = 12/φ² = 4.584` (FLAG `4.578(8)`), and `|V_us| = 1/(2√5) = 0.2236` (`0.2243(8)`): each step into a down-type quark, with the prime
`9 − 2g` for generation `g`. In a null test over 1062 other eigenforms none matched three of six lattice ratios. No rule here explains why
these primes go with these quarks, and the steps into the up-type quarks (`m_c/m_s = 11.77`, `m_t/m_b`) are not given by any prime up to 31.

**Not here.** That `B5_167`, `B7_167` are the Hecke operators of the Brandt module: they are Sage's matrices, checked here by row sums and by
commuting with `B₂`. Any mass.

Standard axioms (`ThesisCh7/GoldenAnglesAxioms.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open Matrix Real RH.Thesis.Framework.Brandt
open scoped goldenRatio

/-- The Brandt matrix of degree 5 at level 167 (Sage). -/
def B5_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![2,0,0,0,0,0,0,2,2,0,0,0,0,0,0;
     0,2,0,0,1,0,1,0,0,0,0,0,0,2,0;
     0,0,0,2,0,2,0,1,1,0,0,0,0,0,0;
     0,0,2,2,0,0,0,0,0,0,0,0,0,0,2;
     0,1,0,0,0,0,1,0,0,1,1,1,0,0,1;
     0,0,2,0,0,2,0,0,0,0,2,0,0,0,0;
     0,1,0,0,1,0,0,0,0,1,1,1,0,0,1;
     1,0,1,0,0,0,0,0,1,1,0,0,1,1,0;
     1,0,1,0,0,0,0,1,0,1,0,0,1,1,0;
     0,0,0,0,1,0,1,1,1,0,2,0,0,0,0;
     0,0,0,0,1,2,1,0,0,2,0,0,0,0,0;
     0,0,0,0,3,0,3,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,2,2;
     0,2,0,0,0,0,0,1,1,0,0,0,2,0,0;
     0,0,0,2,1,0,1,0,0,0,0,0,2,0,0]

/-- The Brandt matrix of degree 7 at level 167 (Sage). -/
def B7_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,4,2,2;
     0,0,0,0,0,0,0,1,1,2,1,0,2,0,1;
     0,0,2,0,1,0,1,0,0,1,1,0,2,0,0;
     0,0,0,0,0,1,0,1,1,2,2,0,0,1,0;
     0,0,1,0,0,1,2,0,1,0,1,0,0,1,1;
     0,0,0,1,1,2,1,0,0,0,0,1,0,0,2;
     0,0,1,0,2,1,0,1,0,0,1,0,0,1,1;
     0,1,0,1,0,0,1,0,3,0,0,0,0,1,1;
     0,1,0,1,1,0,0,3,0,0,0,0,0,1,1;
     0,2,1,2,0,0,0,0,0,3,0,0,0,0,0;
     0,1,1,2,1,0,1,0,0,0,2,0,0,0,0;
     0,0,0,0,0,3,0,0,0,0,0,2,3,0,0;
     2,2,2,0,0,0,0,0,0,0,0,1,1,0,0;
     1,0,0,1,1,0,1,1,1,0,0,0,0,2,0;
     1,1,0,0,1,2,1,1,1,0,0,0,0,0,0]

theorem b5_ward : B5_167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 6 := by decide +kernel

theorem b7_ward : B7_167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 8 := by decide +kernel

theorem b5_comm : B5_167 * B167 = B167 * B5_167 := by decide +kernel

theorem b7_comm : B7_167 * B167 = B167 * B7_167 := by decide +kernel

/-- **`B₅ = −1` on the golden plane.** -/
theorem golden_five :
    B5_167 *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 ∧
      B5_167 *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2 := by
  decide +kernel

/-- **`B₇ = B₂ − 2` on the golden plane.** -/
theorem golden_seven :
    B7_167 *ᵥ RH.Thesis.GoldenFive.gold1 = (fun i => -2 * RH.Thesis.GoldenFive.gold1 i - RH.Thesis.GoldenFive.gold2 i) ∧
      B7_167 *ᵥ RH.Thesis.GoldenFive.gold2 = (fun i => -RH.Thesis.GoldenFive.gold1 i - 3 * RH.Thesis.GoldenFive.gold2 i) := by
  decide +kernel

/-- The same, as `B₇ = B₂ − 2` on the golden plane. -/
theorem golden_seven_B2 :
    (B7_167 - B167 + 2) *ᵥ RH.Thesis.GoldenFive.gold1 = 0 ∧ (B7_167 - B167 + 2) *ᵥ RH.Thesis.GoldenFive.gold2 = 0 := by
  decide +kernel

/-- **The golden wave's Hecke values**: on `gold1 + μ gold2`, `μ² = μ + 1`, the steps of degree 2, 3, 5, 7 act by `−μ`, `μ − 1`, `−1`, `−2 − μ`. -/
theorem golden_values {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    B167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (-μ) • goldVec μ ∧
      B3_167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (μ - 1) • goldVec μ ∧
      B5_167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (-1 : ℝ) • goldVec μ ∧
      B7_167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (-2 - μ) • goldVec μ := by
  obtain ⟨h2, h3⟩ := golden_eigen hμ
  obtain ⟨f1, f2⟩ := golden_five
  obtain ⟨s1, s2⟩ := golden_seven
  have split : goldVec μ = (fun i => (RH.Thesis.GoldenFive.gold1 i : ℝ)) + μ • fun i => (RH.Thesis.GoldenFive.gold2 i : ℝ) := by
    funext i; simp [goldVec]
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [split, mulVec_add, mulVec_smul, real_mulVec, real_mulVec, f1, f2]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_neg]; ring
  · rw [split, mulVec_add, mulVec_smul, real_mulVec, real_mulVec, s1, s2]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    linear_combination (RH.Thesis.GoldenFive.gold2 i : ℝ) * hμ

/-- `(2 + μ)² = 5μ²` when `μ² = μ + 1`. -/
theorem seven_square {μ : ℝ} (hμ : μ ^ 2 = μ + 1) : (2 + μ) ^ 2 = 5 * μ ^ 2 := by
  linear_combination (-4 : ℝ) * hμ

/-- **The normalised squares** `a_q² / 4q` at `q = 3, 5, 7`. -/
theorem golden_shares {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    (μ - 1) ^ 2 / (4 * 3) = (μ - 1) ^ 2 / 12 ∧ (-1 : ℝ) ^ 2 / (4 * 5) = 1 / 20 ∧
      (-2 - μ) ^ 2 / (4 * 7) = 5 * μ ^ 2 / 28 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (-2 - μ) ^ 2 = (2 + μ) ^ 2 by ring, seven_square hμ]; norm_num

/-- At `μ = φ` (the mode `B₂ = −φ`): `1/(12φ²)`, `1/20`, `5φ²/28`. -/
theorem shares_phi : (φ - 1) ^ 2 / 12 = 1 / (12 * φ ^ 2) ∧ (-2 - φ) ^ 2 / 28 = 5 * φ ^ 2 / 28 := by
  have h1 : φ - 1 = φ⁻¹ := by rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]
  refine ⟨?_, ?_⟩
  · rw [h1, inv_pow]; field_simp
  · rw [show (-2 - φ) ^ 2 = (2 + φ) ^ 2 by ring, seven_square goldenRatio_sq]

/-- At `μ = ψ` (the mode `B₂ = 1/φ`): `φ²/12`, `1/20`, `5/(28φ²)`. -/
theorem shares_psi : (ψ - 1) ^ 2 / 12 = φ ^ 2 / 12 ∧ (-2 - ψ) ^ 2 / 28 = 5 / (28 * φ ^ 2) := by
  have h1 : ψ - 1 = -φ := by linarith [goldenRatio_add_goldenConj]
  have hψ : ψ = -φ⁻¹ := by rw [inv_goldenRatio]; ring
  refine ⟨by rw [h1]; ring, ?_⟩
  rw [show (-2 - ψ) ^ 2 = (2 + ψ) ^ 2 by ring, seven_square goldenConj_sq, hψ]
  have := goldenRatio_ne_zero
  field_simp

/-- **At the ramified prime 5 the two modes agree**: the share is `1/20 = (1/(2√5))²`. -/
theorem five_ramified : (1 : ℝ) / 20 = (1 / (2 * √5)) ^ 2 := by
  rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

end RH.ThesisCh7
