import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchRecover

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def channel (P : Patch) (β : ℝ) (x : LatticeSite L) (S : Finset E) : C(Ω, ℝ) :=
  ⟨fun U => P.correction β x U S (z U x), by
    simpa only [Function.comp_def, id] using
      (P.continuous_correction β x S).comp (continuous_id.prodMk (continuous_z x))⟩

theorem channel_ext (hL : 2 ≤ L) (P : Patch) (β : ℝ) (x : LatticeSite L) (S : Finset E) :
    Exterior x (channel P β x S) := by
  intro U g
  simp only [channel, ContinuousMap.coe_mk, Patch.correction, tilted, z_refill_eq hL,
    refill_refill, temporal_ext β x U g]

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (x : LatticeSite L)

def liftOp : C(Ω, ℝ) →+ (Space L →L[ℝ] Space L) where
  toFun A := multiplier (adjusted hL hβ h x A)
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change (⇑(multiplier (adjusted hL hβ h x 0) f)) =ᵐ[latticeHaar 2 L] ⇑(0 : Space L)
    filter_upwards [multiplier_ae (adjusted hL hβ h x 0) f, Lp.coeFn_zero ℝ 2 (latticeHaar 2 L)] with U hu hz
    rw [hu, hz]
    simp [adjusted]
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    let T := fun C => multiplier (adjusted hL hβ h x C) f
    change ⇑(T (A+B)) =ᵐ[latticeHaar 2 L] ⇑(T A + T B)
    have ht (C) : ∀ᵐ U ∂(latticeHaar 2 L), T C U = adjusted hL hβ h x C U * f U :=
      multiplier_ae _ _
    filter_upwards [ht (A+B), ht A, ht B, Lp.coeFn_add (T A) (T B)] with U hu ha hb hsum
    simp only [hu, hsum, Pi.add_apply, ha, hb, adjusted, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, add_mul, add_div]

def maskOp (P : Patch) (S : Finset E) : Space L →L[ℝ] Space L :=
  liftOp hL hβ h x (channel P β x S)

def signedOp (P : Patch) (w : Finset E → C(Ω, ℝ)) : Space L →L[ℝ] Space L :=
  liftOp hL hβ h x (P.signed β x w)

include hL hβ h

theorem signed_bound (P : Patch) (w : Finset E → C(Ω, ℝ))
    (hw : ∀ S ∈ P.masks, ∀ U, |w S U| ≤ 1) :
    ‖signedOp hL hβ h x P w‖ ≤ 1/39 :=
  adjusted_small hL hβ h x (P.signed β x w) fun U =>
    P.correction_signed hL hβ h x U (z U x) (w := fun S => w S U) (fun S hS => hw S hS U)

/-- Exterior weights give the matrix entry for the actual signed sum. -/
theorem signed_entry (P : Patch) (w : Finset E → C(Ω, ℝ))
    (hw : ∀ S ∈ P.masks, Exterior x (w S))
    (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    ⟪state β F, signedOp hL hβ h x P w (state β J)⟫ =
      reference β x (fun U => F U * J U * P.signed β x w U) := by
  apply adjusted_entry hL hβ h x (P.signed β x w) F J _ hF hJ
  intro U g
  apply Finset.sum_congr rfl
  intro S hS
  exact congrArg₂ (· * ·) (hw S hS U g) (channel_ext hL P β x S U g)

theorem norm_total (P : Patch) :
    (∑ S ∈ P.masks, ‖maskOp hL hβ h x P S‖) ≤ 40/39 * ∑ S ∈ P.masks, P.mixedCost S := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hc (U : Ω) : |channel P β x S U| ≤ P.mixedCost S :=
    P.correction_le hL hβ h x U hS (z U x)
  exact adjusted_le hL hβ h x _ ((abs_nonneg _).trans (hc 1)) hc

theorem mask_total (P : Patch) :
    (∑ S ∈ P.masks, ‖maskOp hL hβ h x P S‖) ≤ 1/39 :=
  (norm_total hL hβ h x P).trans (by linarith only [P.mixed_total_le])

theorem mask_threshold (P : Patch) {A : Finset V} {d : ℕ}
    (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d) :
    (∑ S ∈ P.masks, ‖maskOp hL hβ h x P S‖) ≤ 16/39 * dst d :=
  (norm_total hL hβ h x P).trans (by linarith only [P.mixed_threshold hA ha hd])

/-- No cut on the topology or size of the subgraph. The empty contribution
is zero and all nonempty supports enter the exact operator identity. -/
theorem site_sum :
    siteOp hL hβ h x = ∑ S ∈ Patch.every.masks, maskOp hL hβ h x Patch.every S := by
  unfold maskOp
  rw [← map_sum]
  change liftOp hL hβ h x (response hL β x) = _
  apply congrArg (liftOp hL hβ h x)
  ext U
  rw [ContinuousMap.sum_apply]
  exact (Patch.recover_ratio β x U).symm

end R35.Spokes
