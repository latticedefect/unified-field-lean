-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/QExpansion.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Normed.Group.Tannery  -- PORT: was `public import Mathlib.Analysis.Normed.Group.Tannery`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.JacobiTheta  -- PORT: was `public import SpherePacking.ModularForms.JacobiTheta`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.AtImInfty  -- PORT: was `public import SpherePacking.ForMathlib.AtImInfty`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Limits at infinity

In this file we establish basic results about q-expansions. The results are put under the `QExp`
namespace.
-/

namespace QExp

open scoped Real

open _root_.UpperHalfPlane hiding I  -- PORT: was `open UpperHalfPlane hiding I`; Mathlib's `UpperHalfPlane` is `_root_.UpperHalfPlane` inside `SPPort`
open UpperHalfPlane  -- PORT: and the port's own `UpperHalfPlane`
open Complex Asymptotics Topology Filter _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

private lemma norm_term_nat (a : ℕ → ℂ) (z : ℍ) (n : ℕ) :
    ‖a n * cexp (2 * π * I * z * n)‖ = ‖a n‖ * rexp (z.im * (-2 * π * n)) := by
  simp_rw [norm_mul, mul_right_comm _ I, norm_exp_mul_I]
  simp [mul_assoc, mul_left_comm, mul_comm]

private lemma tendsto_term_nat_of_ne_zero (a : ℕ → ℂ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun z : ℍ ↦ a k * cexp (2 * π * I * z * k)) atImInfty (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simp_rw [norm_term_nat (a := a) (n := k)]
  have hkneg : (-2 * π * (k : ℝ)) < 0 := by
    nlinarith [Real.pi_pos, (show (0 : ℝ) < (k : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hk)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (tendsto_const_nhds.mul <| (Real.tendsto_exp_atBot).comp
      ((tendsto_mul_const_atBot_of_neg hkneg).2 tendsto_im_atImInfty))

private lemma norm_term_bound_nat (a : ℕ → ℂ) {z : ℍ} (hz : (1 : ℝ) ≤ z.im) (k : ℕ) :
    ‖a k * cexp (2 * π * I * z * k)‖ ≤ ‖a k‖ * rexp (-2 * π * k) := by
  simp_rw [norm_term_nat (a := a) (z := z) (n := k)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (a k))
  have ht : (-2 * π * (k : ℝ)) ≤ 0 := by
    nlinarith [Real.pi_pos, (show (0 : ℝ) ≤ (k : ℝ) by positivity)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz ht)

private lemma norm_term_int (a : ℤ → ℂ) (z : ℍ) (n : ℤ) :
    ‖a n * cexp (2 * π * I * z * n)‖ = ‖a n‖ * rexp (z.im * (-2 * π * n)) := by
  simp_rw [norm_mul, mul_right_comm _ I, norm_exp_mul_I]
  simp [mul_assoc, mul_left_comm, mul_comm]

private lemma summable_norm_term_int (a : ℤ → ℂ)
    (ha : Summable fun n : ℤ ↦ ‖a n‖ * rexp (-2 * π * n)) (ha' : ∀ n, n < 0 → a n = 0)
    {z : ℍ} (hz : (1 : ℝ) ≤ z.im) :
    Summable (fun n : ℤ ↦ ‖a n * cexp (2 * π * I * z * n)‖) := by
  simp_rw [norm_term_int (a := a) (z := z)]
  refine ha.of_nonneg_of_le (fun _ ↦ by positivity) fun b ↦ ?_
  by_cases hb : 0 ≤ b
  · have ht : (-2 * π * (b : ℝ)) ≤ 0 := by
      nlinarith [Real.pi_pos, (show (0 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (a b))
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz ht)
  · have hb' : b < 0 := lt_of_not_ge hb
    simp [ha' _ hb']

/-- A dominated-convergence lemma for `ℕ`-indexed `q`-expansions at the cusp `∞`. -/
lemma tendsto_nat (a : ℕ → ℂ) (ha : Summable fun n : ℕ ↦ ‖a n‖ * rexp (-2 * π * n)) :  -- PORT: dropped `public`
    Tendsto (fun z : ℍ ↦ ∑' n, a n * cexp (2 * π * I * z * n)) atImInfty (𝓝 (a 0)) := by
  simpa using
    (tendsto_tsum_of_dominated_convergence
      (f := fun z n ↦ a n * cexp (2 * π * I * z * n))
      (𝓕 := atImInfty)
      (g := Set.indicator ({0} : Set ℕ) (fun _ ↦ a 0))
      ha
      (by
        intro k
        rcases eq_or_ne k 0 with (rfl | hk)
        · simp
        · simpa [hk] using tendsto_term_nat_of_ne_zero (a := a) hk)
      (by
        rw [eventually_atImInfty]
        refine ⟨1, fun z hz k ↦ ?_⟩
        simpa using norm_term_bound_nat (a := a) (z := z) hz k))

/-- A dominated-convergence lemma for `ℤ`-indexed `q`-expansions at the cusp `∞`.

The hypothesis `ha'` ensures the negative-index terms vanish, so the sum reduces to a `ℕ`-sum.
-/
lemma tendsto_int (a : ℤ → ℂ) (ha : Summable fun n : ℤ ↦ ‖a n‖ * rexp (-2 * π * n))  -- PORT: dropped `public`
    (ha' : ∀ n, n < 0 → a n = 0) :
    Tendsto (fun z : ℍ ↦ ∑' n, a n * cexp (2 * π * I * z * n)) atImInfty (𝓝 (a 0)) := by
  -- ∑' (n : ℕ), f ↑n + ∑' (n : ℕ), f (-(↑n + 1))
  have : Tendsto
    (fun z : ℍ ↦ (∑' n : ℕ, (a n * cexp (2 * π * I * z * n)
      + a (-(n + 1 : ℤ)) * cexp (2 * π * I * z * (-(n + 1) : ℤ))))) atImInfty (𝓝 (a 0)) := by
    have := tendsto_nat (fun n ↦ a n) ?_
    · apply this.congr
      exact fun _ ↦ tsum_congr (by simpa using fun _ ↦ ha' _ (by omega))
    · exact (summable_int_iff_summable_nat_and_neg.mp ha).left
  apply this.congr'
  rw [EventuallyEq, eventually_atImInfty]
  use 1, fun z hz ↦ ?_
  rw [← tsum_nat_add_neg_add_one]
  · rfl
  rw [← summable_norm_iff]
  simpa using summable_norm_term_int (a := a) ha ha' (z := z) hz

end QExp

end SPPort  -- PORT: see the namespace line
