import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGGrid
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGDecay

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter StatementsV3 YMSpec YMCentre.Reflection YMCentre.OSGapConverter YMCentre.OSGapSchedule
noncomputable section
namespace R35.Block.Reflected

open YMCentre.Literature

private theorem grid_rate {a τ Δ : ℝ} (ha : 0 < a) (hd : Δ*τ ≤ 2*Real.log (1+a)) (m : ℕ) :
    ((1+a)⁻¹ ^ 2)^m ≤ Real.exp (-(Δ * τ * m)) := by
  have he : (1+a)⁻¹ ^ 2 = Real.exp (-(2 * Real.log (1+a))) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity), sq, mul_inv]
  rw [he, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)])

theorem schedule_of_pins (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hc : ∀ (p : ℕ) (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) →
      SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    {Δ : ℝ} (hd : 0 < Δ) (hr : Δ * τ ≤ 2 * Real.log (1+a)) :
    ScheduleOneSidedRPDecay (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2) Δ := by
  apply grid_schedule R hτ hd
  intro p ops xs hi hp
  have hlim := matched_grid E isNonAbelianSU2 R ops xs hi hp
    (fun k => 2^(r k)*H k) hτ hal
  obtain ⟨B,hB,he⟩ := diagonal_word E n H r hτ ha hh hl hal ht ops xs hp
    (hc p ops xs hi hp) (G := fun m =>
      connectedGram R (R.osState p ops xs) (((m:ℝ)+1)*τ)) hlim
  exact ⟨B,hB,fun m => (he m).trans (mul_le_mul_of_nonneg_left (grid_rate ha hr m) hB)⟩

/-- A finite-volume route to the vacuum-orthogonal semigroup inequality
for every state in the given reconstruction. -/
theorem gap_of_pins (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hc : ∀ (p : ℕ) (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) →
      SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    {Δ : ℝ} (hd : 0 < Δ) (hr : Δ * τ ≤ 2 * Real.log (1+a)) :
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
  semigroup_mass_gap_of_schedule R
    (schedule_of_pins E n H r hτ ha hh hl hal ht hc R hd hr)

/-- Exact rate for every vacuum-orthogonal state from a single-site growth
condition per observable and the same positive gain on arbitrarily late boxes. -/
theorem gap_of_site (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hs : ∀ O : E.Obs, ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, ∀ U,
      |E.latObs k O 0 U| ≤ c^(horizon (E.M_k k) (2^(r k)*H k)))
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2)) :
    0 < 2 * Real.log (1+a) / τ ∧
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-(2 * Real.log (1+a) / τ) * t) * ‖ψ‖ := by
  have hd : 0 < 2 * Real.log (1+a) / τ :=
    div_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))) hτ
  refine ⟨hd, gap_of_pins E n H r hτ ha hh hl hal ht ?_ R hd
    (div_mul_cancel₀ _ hτ.ne').le⟩
  intro p ops xs _ _
  exact cost_single E _ (horizon_grows E.M_k (fun k => 2^(r k)*H k) E.a_k
    E.a_pos E.phys_vol_tendsto_top hτ hal) hs ops xs

/-- Conditional only. E includes exponential pair clustering, a non-Gaussian
action sector and the vanishing reflection discrepancy. The two reconstruction
and mass shell implications in lit are hypotheses. -/
theorem conditional_su2 (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hc : ∀ (p : ℕ) (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) →
      SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    (hr : E.Δ * τ ≤ 2 * Real.log (1+a))
    (hCompat : OSReflectRotateCompatible (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    (hReg : OSRegular (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    (lit : OpenLiteratureStatements) : ClayYangMillsSU2 := by
  obtain ⟨R⟩ := lit.os_hilbert_reconstruction 2 _ (E.osReflectionInvariant isNonAbelianSU2) hReg
  exact clay_su2_of_even_continuum_literature_and_schedule E hCompat hReg lit
    (schedule_of_pins E n H r hτ ha hh hl hal ht hc R E.Δ_pos hr)

end R35.Block.Reflected
