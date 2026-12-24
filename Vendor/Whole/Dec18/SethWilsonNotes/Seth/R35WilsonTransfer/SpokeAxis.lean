import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.AxisPerm

set_option autoImplicit false
set_option maxHeartbeats 230000

open StatementsV3 MeasureTheory YMCentre.Twist.ElectricRP
open YMCentre.Compactified (halfReTr)
open YMCentre.Toy2D (halfReTr_inv)
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "μ" => latticeHaar 2 L

theorem continuous_axis (σ : Equiv.Perm (Fin 4)) :
    Continuous (axisConfig (N := 2) (L := L) σ) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro i
  exact (continuous_apply (σ i)).comp (continuous_apply (axisSite σ y))

theorem density_axis (σ : Equiv.Perm (Fin 4)) (U : Ω) (x : LatticeSite L) :
    localWilsonDensity 2 L (axisConfig σ U) x = localWilsonDensity 2 L U (axisSite σ x) := by
  let G := fun i j => 1 - halfReTr (plaquetteHolonomy U (axisSite σ x) i j)
  have hs (i j : Fin 4) : G i j = G j i := by
    unfold G
    rw [plaquetteHolonomy_swap U _ i j, halfReTr_inv]
  simpa only [localWilsonDensity, plaquetteHolonomy_axisConfig, G, halfReTr, Nat.cast_ofNat]
    using sum_lt_perm σ G hs

/-- The axis d marked as time is carried to direction 3 of the local calculation. -/
def swapTime (d : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap d 3

theorem time_site (d : Fin 4) (x : LatticeSite L) : axisSite (swapTime d) x 3 = x d := by
  simp [axisSite_apply, swapTime]

theorem twice (d : Fin 4) (U : Ω) :
    axisConfig (swapTime d) (axisConfig (swapTime d) U) = U := by
  have h (x : LatticeSite L) : axisSite (swapTime d) (axisSite (swapTime d) x) = x := by
    funext i
    simp [axisSite_apply, swapTime]
  funext x i
  simp only [axisConfig, h]
  simp [swapTime]

def orient (d : Fin 4) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U => F (axisConfig (swapTime d) U), F.continuous.comp (continuous_axis _)⟩

variable [NeZero L]

theorem action_axis (σ : Equiv.Perm (Fin 4)) (β : ℝ) (U : Ω) :
    wilsonAction 2 L β (axisConfig σ U) = wilsonAction 2 L β U := by
  simp only [wilsonAction, density_axis, Equiv.sum_comp]

theorem expectation_axis (σ : Equiv.Perm (Fin 4)) (β : ℝ) {F : Ω → ℝ} (hf : Continuous F) :
    wilsonExpectation 2 L β (fun U => F (axisConfig σ U)) = wilsonExpectation 2 L β F := by
  have hc : Continuous (fun U => F U * Real.exp (-wilsonAction 2 L β U)) :=
    hf.mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)
  have ha := integral_axisConfig 2 L σ _ hc
  simp only [action_axis] at ha
  rw [wilsonExpectation, wilsonExpectation, ha]

/-- State at the original choice of time, represented in the axis-3 chart. -/
def physical (d : Fin 4) (β : ℝ) (F : C(Ω, ℝ)) := state β (orient d F)

theorem physical_entry (d : Fin 4) (β : ℝ) (F J : C(Ω, ℝ)) :
    ⟪physical d β F, physical d β J⟫ =
      wilsonExpectation 2 L β (fun U => F U * J U) := by
  rw [physical, physical, state_inner]
  exact expectation_axis (swapTime d) β (F := fun U => F U * J U)
    (F.continuous.mul J.continuous)

theorem physical_norm (d : Fin 4) (β : ℝ) (F : C(Ω, ℝ)) :
    ‖physical d β F‖ = Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) := by
  simp only [sq, ← physical_entry d]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The reference in original coordinates uses the same Haar law and partition
function. The twelve incident spatial densities are removed at the specified site. -/
def referenceAt (d : Fin 4) (β : ℝ) (x : LatticeSite L) (F : Ω → ℝ) : ℝ :=
  (prefactor β * ∫ U, F U * weight β (bulk (axisSite (swapTime d) x))
    (axisConfig (swapTime d) U) ∂μ) / wilsonPartitionFunction 2 L β

theorem reference_axis (d : Fin 4) (β : ℝ) (x : LatticeSite L) (F J : C(Ω, ℝ)) :
    reference β (axisSite (swapTime d) x) (fun U => orient d F U * orient d J U) =
      referenceAt d β x (fun U => F U * J U) := by
  let s := bulk (axisSite (swapTime d) x)
  have hc : Continuous (fun U => F U * J U * weight β s (axisConfig (swapTime d) U)) :=
    (F.continuous.mul J.continuous).mul ((continuous_weight β s).comp (continuous_axis _))
  have ha := integral_axisConfig 2 L (swapTime d) _ hc
  simp only [twice] at ha
  unfold reference referenceAt
  exact congrArg (fun a => prefactor β * a / wilsonPartitionFunction 2 L β) ha

end R35.Spokes
