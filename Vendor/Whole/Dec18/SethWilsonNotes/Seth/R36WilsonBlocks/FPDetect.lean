import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

private theorem haar_detect (f : Ω → ℝ) (hc : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (x : Ω) (hx : f x ≠ 0) : 0 < ∫ y, f y ∂H := by
  let : (latticeHaar 2 L).IsOpenPosMeasure := by
    unfold latticeHaar
    infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hx

/-- The positive part of an exterior function witnesses any pointwise violation. -/
theorem local_le (S : Finset (Link L)) (D : C(Ω, ℝ)) (hs : Supports Sᶜ D)
    (hi : ∀ J : C(Ω, ℝ), Supports Sᶜ J → (∫ x, (J x)^2 * D x ∂H) ≤ 0)
    (x : Ω) : D x ≤ 0 := by
  apply le_of_not_gt
  intro hx
  let J : C(Ω, ℝ) := ⟨fun y => max (D y) 0, D.continuous.max continuous_const⟩
  have hj : Supports Sᶜ J := fun y z he => congrArg (fun t : ℝ => max t 0) (hs y z he)
  have hp : 0 < J x := lt_of_lt_of_le hx (le_max_left (D x) 0)
  apply (hi J hj).not_gt
  refine haar_detect (fun y => (J y)^2 * D y) ((J.continuous.pow 2).mul D.continuous)
    ?_ x (mul_pos (pow_pos hp 2) hx).ne'
  intro y
  rcases le_total 0 (D y) with hy | hy
  · exact mul_nonneg (sq_nonneg _) hy
  · change 0 ≤ (max (D y) 0)^2 * D y
    rw [max_eq_right hy]
    simp

/-- Exterior centering is equivalent to vanishing of every weighted fiber integral. -/
theorem centered_iff (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) :
    CenteredOff d β S F ↔ ∀ x, refresh S (F * mass β) x = 0 := by
  constructor
  · intro hc x
    let J := refresh S (F * mass β)
    have hj : Supports Sᶜ J := refresh_support S _
    have he := hc J hj
    rw [pairing d β S J F hj] at he
    have hz : (∫ y, J y * J y ∂H) = 0 :=
      (div_eq_zero_iff.mp he).resolve_right (wilsonPartitionFunction_pos 2 L β).ne'
    change J x = 0
    by_contra hx
    exact hz.le.not_gt (haar_detect (fun y => J y * J y) (J.continuous.mul J.continuous)
      (fun y => mul_self_nonneg (J y)) x (mul_ne_zero hx hx))
  · intro he J hj
    rw [pairing d β S J F hj]
    simp [he]

end R35.Block
