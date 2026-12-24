import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace R35.Twist

open Real

private theorem limit_lt_one {n : ℝ} (hn : 8 ≤ n) :
    n * (1-cos (π/n)) < 1 := by
  have hp : 0 < n := by linarith
  calc
    _ ≤ n * ((π/n)^2/2) :=
      mul_le_mul_of_nonneg_left (by linarith [one_sub_sq_div_two_le_cos (x := π/n)]) hp.le
    _ = π^2 / (2*n) := by field_simp
    _ < 1 := by
      apply (div_lt_one (by positivity : 0 < 2*n)).mpr
      nlinarith [pi_lt_four, pi_pos]

/-- A cylinder joining opposite central holonomies must spend this much
Wilson action. At equality its plaquette angles are all the same. -/
theorem angular_cost {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (hn : 8 ≤ s.card) (hp : ∀ i ∈ s, θ i ∈ Set.Icc 0 π)
    (hs : π ≤ ∑ i ∈ s, θ i) :
    (s.card:ℝ) * (1-cos (π/s.card)) ≤ ∑ i ∈ s, (1-cos (θ i)) ∧
      ((∑ i ∈ s, (1-cos (θ i))) ≤ (s.card:ℝ) * (1-cos (π/s.card)) →
        ∀ i ∈ s, θ i = π/s.card) := by
  let n : ℝ := s.card
  have hn' : 8 ≤ n := by unfold n; exact_mod_cast hn
  have hn₀ : 0 < n := by linarith
  let E := ∑ i ∈ s, (1-cos (θ i))
  by_cases he : E ≤ n * (1-cos (π/n))
  · have hsmall : E < 1 := he.trans_lt (limit_lt_one hn')
    have hm (i) (hi : i ∈ s) : θ i ∈ Set.Icc (-(π/2)) (π/2) := by
      have hr := hp i hi
      refine ⟨le_trans (by linarith [pi_pos]) hr.1, ?_⟩
      by_contra! h
      have hh := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hr.2 h
      rw [cos_pi_div_two] at hh
      have hi' : 1-cos (θ i) ≤ E :=
        Finset.single_le_sum (f := fun j => 1-cos (θ j))
          (fun j _ => sub_nonneg.mpr (cos_le_one _)) hi
      linarith
    have hw (i : ι) (_ : i ∈ s) : 0 < 1/n := by positivity
    have hw' : ∑ _i ∈ s, (1:ℝ)/n = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change n*(1/n)=1
      field_simp
    have hlow : n*cos (π/n) ≤ ∑ i ∈ s, cos (θ i) := by
      unfold E at he
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at he
      change n - _ ≤ _ at he
      linarith
    have hm₁ : π/n ≤ (1/n) * ∑ i ∈ s, θ i := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have hm₂ : (1/n) * ∑ i ∈ s, θ i ≤ π := by
      have hsum : (∑ i ∈ s, θ i) ≤ n*π := by
        simpa only [Finset.sum_const, nsmul_eq_mul, n] using
          (Finset.sum_le_sum (fun i hi => (hp i hi).2))
      rw [one_div, inv_mul_le_iff₀ hn₀]
      exact hsum
    have hh : cos (π/n) ≤ (1/n) * ∑ i ∈ s, cos (θ i) := by
      rw [one_div, le_inv_mul_iff₀ hn₀]
      exact hlow
    have hconst := strictConcaveOn_cos_Icc.eq_of_map_sum_eq hw hw' hm (by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      exact (cos_le_cos_of_nonneg_of_le_pi (by positivity) hm₂ hm₁).trans hh)
    have heq (i) (hi : i ∈ s) : θ i = π/n := by
      have ht : (1/n) * ∑ j ∈ s, θ j = θ i := by
        rw [Finset.sum_congr rfl (fun j hj => hconst hj hi), Finset.sum_const, nsmul_eq_mul]
        change (1/n) * (n * θ i) = θ i
        field_simp
      have ht' : (1/n) * ∑ j ∈ s, cos (θ j) = cos (θ i) := by
        rw [Finset.sum_congr rfl (fun j hj => congrArg cos (hconst hj hi)),
          Finset.sum_const, nsmul_eq_mul]
        change (1/n) * (n * cos (θ i)) = cos (θ i)
        field_simp
      rw [ht'] at hh
      refine le_antisymm (le_of_not_gt ?_) (hm₁.trans_eq ht)
      intro h
      exact (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (hp i hi).2 h).not_ge hh
    refine ⟨?_, fun _ => heq⟩
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun u => 1-cos u) (heq i hi)),
      Finset.sum_const, nsmul_eq_mul]
  · exact ⟨(lt_of_not_ge he).le, fun h => (he h).elim⟩

end R35.Twist
