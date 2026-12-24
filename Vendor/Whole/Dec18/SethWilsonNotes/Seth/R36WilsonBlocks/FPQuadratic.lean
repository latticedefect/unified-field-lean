import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPDetect

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- The signed quadratic test on a single fiber, before normalization. -/
def deficit (β : ℝ) (S : Finset (Link L)) (c : ℝ) (U V : C(Ω, ℝ)) : C(Ω, ℝ) :=
  (2 : ℝ) • refresh S ((U * V) * mass β) -
    c • (refresh S ((U * U) * mass β) + refresh S ((V * V) * mass β))

theorem deficit_apply (β : ℝ) (S : Finset (Link L)) (c : ℝ) (U V : C(Ω, ℝ)) (x : Ω) :
    deficit β S c U V x = 2 * refresh S ((U * V) * mass β) x -
      c * (refresh S ((U * U) * mass β) x + refresh S ((V * V) * mass β) x) := rfl

theorem deficit_support (β : ℝ) (S : Finset (Link L)) (c : ℝ) (U V : C(Ω, ℝ)) :
    Supports Sᶜ (deficit β S c U V) := by
  intro x y he
  rw [deficit_apply, deficit_apply, refresh_support S ((U * V) * mass β) x y he,
    refresh_support S ((U * U) * mass β) x y he,
    refresh_support S ((V * V) * mass β) x y he]

theorem deficit_integral (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (c : ℝ)
    (U V J : C(Ω, ℝ)) (hj : Supports Sᶜ J) :
    (∫ x, (J x)^2 * deficit β S c U V x ∂H) = wilsonPartitionFunction 2 L β *
      (2 * ⟪physical d β (J * U), physical d β (J * V)⟫ -
        c * (‖physical d β (J * U)‖^2 + ‖physical d β (J * V)‖^2)) := by
  let E (F G : C(Ω, ℝ)) (x : Ω) := (J x)^2 * refresh S ((F * G) * mass β) x
  have hi (F G : C(Ω, ℝ)) : Integrable (E F G) H := by
    have hc : Continuous (E F G) :=
      (J.continuous.pow 2).mul (refresh S ((F * G) * mass β)).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjj : Supports Sᶜ (J * J) :=
    fun x y h => congrArg₂ (fun a b : ℝ => a * b) (hj x y h) (hj x y h)
  have he (F G : C(Ω, ℝ)) : (∫ x, E F G x ∂H) =
      wilsonPartitionFunction 2 L β * ⟪physical d β (J * F), physical d β (J * G)⟫ := by
    have hp : ⟪physical d β (J * F), physical d β (J * G)⟫ =
        ⟪physical d β (J * J), physical d β (F * G)⟫ := by
      rw [physical_entry, physical_entry]
      apply congrArg (wilsonExpectation 2 L β)
      funext x
      simp only [ContinuousMap.mul_apply]
      ring
    rw [hp, pairing d β S (J * J) (F * G) hjj,
      mul_div_cancel₀ _ (wilsonPartitionFunction_pos 2 L β).ne']
    simp only [E, sq, ContinuousMap.mul_apply]
  calc
    _ = ∫ x, 2 * E U V x - c * (E U U x + E V V x) ∂H := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [deficit_apply, E]
      ring
    _ = _ := by
      have hs : Integrable (fun x => E U U x + E V V x) H := (hi U U).add (hi V V)
      rw [integral_sub ((hi U V).const_mul 2) (hs.const_mul c),
        integral_const_mul (2 : ℝ), integral_const_mul c, integral_add (hi U U) (hi V V),
        he U V, he U U, he V V, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring

end R35.Block
