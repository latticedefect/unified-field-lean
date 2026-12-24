import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPQuadratic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPPin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPScale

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


private theorem local_mul {S T : Finset (Link L)} {F J : C(Ω, ℝ)}
    (h : Supports T F) (he : Sᶜ ⊆ T) (hj : Supports Sᶜ J) : Supports T (J * F) :=
  fun x y hw => congrArg₂ (· * ·) (hj x y fun k hk => hw k (he hk)) (h x y hw)

private theorem local_center {d : Fin 4} {β : ℝ} {S : Finset (Link L)} {F J : C(Ω, ℝ)}
    (h : CenteredOff d β S F) (hj : Supports Sᶜ J) : CenteredOff d β S (J * F) := by
  apply (centered_iff d β S _).mpr
  intro x
  rw [mul_assoc, pull S J _ hj, ContinuousMap.mul_apply, (centered_iff d β S F).mp h x,
    mul_zero]

/-- A continuous exterior multiplier detects even a violation at a single
exterior configuration. No lower bound on the probability of a neighborhood
of that exterior is needed. -/
theorem rim_point (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) {c : ℝ}
    (hc : 0 ≤ c) (ht : RimTest d β A B c) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B) U) (hv : Supports (rim B A) V)
    (hu0 : CenteredOff d β (A ∪ B) U) (hv0 : CenteredOff d β (A ∪ B) V)
    (x : Ω) : deficit β (A ∪ B) c U V x ≤ 0 := by
  apply local_le (A ∪ B) _ (deficit_support β _ c U V) _ x
  intro J hj
  have ht' : (A ∪ B)ᶜ ⊆ rim B A := by rw [Finset.union_comm]; exact rim_common B A
  have h := rim_energy d β A B hc ht (J*U) (J*V)
    (local_mul hu (rim_common A B) hj) (local_mul hv ht' hj)
    (local_center hu0 hj) (local_center hv0 hj)
  rw [deficit_integral d β (A ∪ B) c U V J hj]
  exact mul_nonpos_of_nonneg_of_nonpos (wilsonPartitionFunction_pos 2 L β).le (sub_nonpos.mpr h)

theorem fiber_congr (β : ℝ) (S : Finset (Link L)) (x : Ω)
    {U V : C(Ω, ℝ)} (hu : ∀ y, U (splice S x y) = V (splice S x y)) :
    refresh S (U * mass β) x = refresh S (V * mass β) x := by
  change (∫ y, U (splice S x y) * mass β (splice S x y) ∂H) =
    ∫ y, V (splice S x y) * mass β (splice S x y) ∂H
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (· * mass β (splice S x y)) (hu y))

theorem deficit_congr (β : ℝ) (S : Finset (Link L)) (c : ℝ) (x : Ω)
    {U V U' V' : C(Ω, ℝ)} (hu : ∀ y, U (splice S x y) = U' (splice S x y))
    (hv : ∀ y, V (splice S x y) = V' (splice S x y)) :
    deficit β S c U V x = deficit β S c U' V' x := by
  rw [deficit_apply, deficit_apply,
    fiber_congr β S x (U := U*V) (V := U'*V') (fun y => congrArg₂ (· * ·) (hu y) (hv y)),
    fiber_congr β S x (U := U*U) (V := U'*U') (fun y => congrArg₂ (· * ·) (hu y) (hu y)),
    fiber_congr β S x (U := V*V) (V := V'*V') (fun y => congrArg₂ (· * ·) (hv y) (hv y))]

/-- In this necessary test neither input needs any dependence on the exterior.
Only its single frozen weighted mean is required to vanish. -/
theorem frozen_necessary (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) {c : ℝ}
    (hc : 0 ≤ c) (ht : RimTest d β A B c) (x : Ω) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B ∩ (A ∪ B)) U) (hv : Supports (rim B A ∩ (A ∪ B)) V)
    (hu0 : refresh (A ∪ B) (U * mass β) x = 0)
    (hv0 : refresh (A ∪ B) (V * mass β) x = 0) :
    deficit β (A ∪ B) c U V x ≤ 0 := by
  let S := A ∪ B
  have ht' : Sᶜ ⊆ rim B A := by unfold S; rw [Finset.union_comm]; exact rim_common B A
  rw [← deficit_congr β S c x (remove_pin β S U x hu0) (remove_pin β S V x hv0)]
  exact rim_point d β A B hc ht _ _
    (remove_support β S _ U (rim_common A B) hu)
    (remove_support β S _ V ht' hv)
    ((centered_iff d β _ _).mpr (remove_zero β S U))
    ((centered_iff d β _ _).mpr (remove_zero β S V)) x

theorem of_fiber_bound (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (c : ℝ)
    (U V : C(Ω, ℝ)) (h : ∀ x, deficit β S c U V x ≤ 0) :
    2 * ⟪physical d β U, physical d β V⟫ ≤ c * (‖physical d β U‖ ^ 2 + ‖physical d β V‖ ^ 2) := by
  have hj : Supports Sᶜ (1 : C(Ω, ℝ)) := fun _ _ _ => rfl
  have hn : (∫ x, (1 : C(Ω, ℝ)) x ^ 2 * deficit β S c U V x ∂H) ≤ 0 := by
    apply integral_nonpos
    intro x
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h x)
  rw [deficit_integral d β S c U V 1 hj, one_mul, one_mul] at hn
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (wilsonPartitionFunction_pos 2 L β))

end R35.Block
