import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.OSGapSchedule

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 YMSpec YMCentre.LogConvexGap YMCentre.OSGapConverter YMCentre.OSGapSchedule

namespace R35.Block

variable {N : ℕ} {os : EuclideanOSPackage N}

private theorem grid_antitone (R : OSHilbertReconstruction N os) (ψ : R.HilbertState)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    connectedGram R ψ t ≤ connectedGram R ψ s := by
  have half (u : ℝ) (hu : 0 ≤ u) :
      ‖R.T (u / 2) (vacPerp R ψ)‖ ^ 2 = connectedGram R ψ u := by
    rw [semigroup_norm_sq R.T R.T_add R.T_selfAdjoint (by positivity : 0 ≤ u / 2),
      show 2 * (u / 2) = u by ring, inner_vacPerp_T R ψ hu]
  have hd : 0 ≤ t / 2 - s / 2 := by linarith
  have hc := R.T_contraction _ (R.T (s / 2) (vacPerp R ψ)) hd
  rw [← ContinuousLinearMap.comp_apply, ← R.T_add _ _ hd (by positivity : 0 ≤ s / 2),
    sub_add_cancel] at hc
  rw [← half t (hs.trans hst), ← half s hs]
  exact pow_le_pow_left₀ (norm_nonneg _) hc 2

/-- The first sample is at τ. Rounding down costs less than one additional
stride, so the window prefactor can be chosen independently of the window. -/
theorem grid_schedule (R : OSHilbertReconstruction N os) {τ Δ : ℝ}
    (hτ : 0 < τ) (hd : 0 < Δ)
    (hg : ∀ (r : ℕ) (ops : Fin r → os.Obs) (xs : Fin r → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) → ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
        connectedGram R (R.osState r ops xs) (((m : ℝ) + 1) * τ) ≤
          B * Real.exp (-(Δ * τ * m))) :
    ScheduleOneSidedRPDecay os Δ := by
  apply (scheduleOneSided_iff R Δ).mpr
  intro r ops xs hi hp δ hδ
  obtain ⟨B, hB, hb⟩ := hg r ops xs hi hp
  refine ⟨B * Real.exp (2 * Δ * τ), fun T₀ => ⟨max T₀ τ, le_max_left _ _, ?_⟩⟩
  intro t ht
  have htτ : τ ≤ t := (le_max_right _ _).trans ht.1
  let m := ⌊t / τ - 1⌋₊
  have hm : (m : ℝ) ≤ t / τ - 1 :=
    Nat.floor_le (sub_nonneg.mpr ((le_div_iff₀ hτ).mpr (by simpa using htτ)))
  have hm' : t / τ - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : ((m : ℝ) + 1) * τ ≤ t := (le_div_iff₀ hτ).mp (by linarith only [hm])
  have hhi : t ≤ ((m : ℝ) + 2) * τ := (div_le_iff₀ hτ).mp (by linarith only [hm'])
  refine (grid_antitone R _ (by positivity) hlo).trans ((hb m).trans ?_)
  rw [mul_assoc B (Real.exp _) (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hhi hd.le, mul_nonneg hδ.le (hτ.le.trans htτ)]

end R35.Block
