import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter MeasureTheory
noncomputable section
namespace R35.Twist

private theorem cold_bound {t d K β : ℝ} (ht : t ≤ max d 0) (hd : -K ≤ d)
    (hK : 0 ≤ K) (hb : 0 ≤ β) :
    β * (max t 0)^2 - K ≤ d * Real.exp (β * t) := by
  rcases le_or_gt t 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub]
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb h)
    calc
      -K = -K * 1 := (mul_one _).symm
      _ ≤ -K * Real.exp (β * t) := mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hK)
      _ ≤ d * Real.exp (β * t) := mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
  · have htd : t ≤ d := (le_max_iff.mp ht).resolve_right h.not_ge
    have he : β * t ≤ Real.exp (β * t) := by linarith [Real.add_one_le_exp (β * t)]
    rw [max_eq_left h.le]
    calc
      β * t^2 - K ≤ β * t^2 := sub_le_self _ hK
      _ = t * (β * t) := by ring
      _ ≤ t * Real.exp (β * t) := mul_le_mul_of_nonneg_left he h.le
      _ ≤ d * Real.exp (β * t) := mul_le_mul_of_nonneg_right htd (Real.exp_pos _).le

/-- A continuous signed observable positive at every action minimum has positive
Boltzmann integral for all sufficiently large inverse temperatures. -/
theorem cold_sign {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] {A D : X → ℝ} (hA : Continuous A) (hD : Continuous D)
    (hmin : ∀ x, (∀ y, A x ≤ A y) → 0 < D x) :
    ∀ᶠ β : ℝ in atTop, 0 < ∫ x, D x * Real.exp (-β * A x) ∂μ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hA.continuousOn
  have hz' := isMinOn_univ_iff.mp hz
  have hgap (x : X) (_ : x ∈ Set.univ) : A z < A x + max (D x) 0 := by
    rcases (hz' x).eq_or_lt with h | h
    · have hx := hmin x (fun y => h ▸ hz' y)
      exact h.trans_lt (lt_add_of_pos_right _ (hx.trans_le (le_max_left _ _)))
    · exact h.trans_le (le_add_of_nonneg_right (le_max_right _ _))
  obtain ⟨a, ha, hcut⟩ := isCompact_univ.exists_forall_le'
    (hA.add (hD.max continuous_const)).continuousOn hgap
  -- After shifting by a, the favorable region supplies a growing quadratic lower bound.
  let P (x : X) : ℝ := (max (a - A x) 0)^2
  have hP : Continuous P := ((continuous_const.sub hA).max continuous_const).pow 2
  have hi : Integrable P μ :=
    hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpz : 0 < P z := pow_pos ((sub_pos.mpr ha).trans_le (le_max_left _ _)) _
  have hp : 0 < ∫ x, P x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hP hi (fun _ => sq_nonneg _) hpz.ne'
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hD.continuousOn
  let K := |D w|
  have hK (x : X) : -K ≤ D x :=
    (neg_abs_le (D w)).trans (isMinOn_univ_iff.mp hw x)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_gt_atTop (K / (∫ x, P x ∂μ))] with β hb hβ
  have hpos : 0 < ∫ x, β * P x - K ∂μ := by
    rw [integral_sub (hi.const_mul β) (integrable_const K), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact sub_pos.mpr ((div_lt_iff₀ hp).mp hβ)
  have hc : Continuous (fun x => D x * Real.exp (-β * A x)) :=
    hD.mul (continuous_const.mul hA).rexp
  have hI : Integrable (fun x => D x * Real.exp (-β * A x)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  suffices 0 < Real.exp (β * a) * (∫ x, D x * Real.exp (-β * A x) ∂μ) from
    pos_of_mul_pos_right this (Real.exp_pos _).le
  rw [← integral_const_mul]
  refine hpos.trans_le (integral_mono ((hi.const_mul β).sub (integrable_const K))
    (hI.const_mul _) ?_)
  intro x
  have ht : a - A x ≤ max (D x) 0 := by
    have hx : a ≤ A x + max (D x) 0 := hcut x (Set.mem_univ _)
    linarith
  refine (cold_bound ht (hK x) (abs_nonneg _) hb).trans_eq ?_
  dsimp only
  rw [mul_left_comm (Real.exp (β * a)), ← Real.exp_add]
  ring_nf

end R35.Twist
