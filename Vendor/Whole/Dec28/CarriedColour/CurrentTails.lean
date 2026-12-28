import Vendor.Whole.Nov17.YmGapNewer.CurrentMoment
import Vendor.Whole.Dec28.CarriedColour.Ceiling
import Vendor.Whole.Dec28.CarriedColour.Speed
import Vendor.Whole.Dec28.FreeTurns.LightAndGluons

/-!
# ym_gap's current of an exact twist has Gaussian tails, for every gauge group and for light

Tom, 2026-12-28: "make it part of the tree". ym_gap's nine modules from `CornerTwist` to `CurrentMoment` (2026-11-17 and 18) are in this build since today, beside `LadderGap`. `CurrentMoment.current_moment` bounds the second moment of the current `Lg C W (exactSp φ ψ)` of an exact twist: for every
gauge group, direction, volume and pinning, `β E J² ≤ ‖C‖² speedSq`. It is joined here to `subgaussian_of_motion`.

* `exactTwist`: the links turned by `exp(tφC)` on the left and `exp(tψC)` on the right. `energy_exactTwist`: its energy is ym_gap's `axE` at every `t`. **`exactTwist_bend`**: the energy bends along it by at most `‖C‖² speedSq`, at every `t` and not only at the start, because the twists compose.
* **`current_tails`**: so the current has Gaussian tails of width `‖C‖ √(speedSq/β)`: for every `s`, `E e^{sJ} ≤ e^{‖C‖² speedSq s²/2β}`.
* **`light_tails`**: the same for U(1) (`RH.FreeTurns.u1Group`), with the direction `i` (`light_axis`). The ceiling on the size of a twist's current does not tell light from gluons.

**Triviality check.** The second moment is ym_gap's; the tails are new. The price is that of the corners, so what cancels between neighbours is already taken off, which `price` in `Lattice` does not do. **Not here:** colours carried by the field on this lattice; anything about a gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CarriedColour

open MeasureTheory ProbabilityTheory YangMills
open YangMills.TwistCalculus YangMills.CornerTwist YangMills.PinnedStiffness YangMills.CommutatorBound YangMills.MixedWard
open scoped NNReal Matrix.Norms.L2Operator

section exact

variable {g : GaugeGroup} {l : ℕ+} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hC : C ∈ g.lieAlgebra) (φ ψ : Site l × Axis → ℝ)

/-- The links turned by `exp(tφC)` on the left and `exp(tψC)` on the right. -/
def exactTwist (t : ℝ) : Configuration g l → Configuration g l := biTwist (fun e => expAt C hC (t * φ e)) (fun e => expAt C hC (t * ψ e))

/-- The twists compose. -/
theorem exactTwist_add (s t : ℝ) (U : Configuration g l) : exactTwist C hC φ ψ (s + t) U = exactTwist C hC φ ψ s (exactTwist C hC φ ψ t U) := by
  funext e
  show expAt C hC ((s + t) * φ e) * U e * (expAt C hC ((s + t) * ψ e))⁻¹ =
    expAt C hC (s * φ e) * (expAt C hC (t * φ e) * U e * (expAt C hC (t * ψ e))⁻¹) * (expAt C hC (s * ψ e))⁻¹
  rw [add_mul, add_mul, expAt_add, expAt_add]
  group

/-- **The energy along the twist is ym_gap's `axE`.** -/
theorem energy_exactTwist (t : ℝ) (W : Configuration g l) : wilsonEnergy (exactTwist C hC φ ψ t W) = axE C (exactSp φ ψ) 0 t W := by
  have h0 : ∀ U : Configuration g l, cornerEnergy (fun _ => axisCorners C hC (fun _ => 0) t) U = wilsonEnergy U := fun U => by
    have e1 : expAt C hC (t * 0) = 1 := by rw [mul_zero, expAt_zero]
    have e : (fun _ : Site l × Directions => axisCorners C hC (fun _ => 0) t) = fun _ => Corners.base 1 := funext fun _ => Corners.ext e1 e1 e1 e1
    rw [e, cornerEnergy_base, twistEnergy_one]
  rw [← h0, exactTwist, cornerEnergy_biTwist, axE_eq C hC]
  congr 1
  funext p
  have h := move_axis_two C hC (fun _ _ => 0) φ ψ t p
  simp only [zero_add] at h
  exact h

/-- **The energy bends along the twist by at most `‖C‖² speedSq`, at every `t`.** -/
theorem exactTwist_bend (W : Configuration g l) : Bend (‖C‖ ^ 2 * speedSq (exactSp φ ψ)) fun t => wilsonEnergy (exactTwist C hC φ ψ t W) := by
  have d : ∀ (k : ℕ) (t : ℝ) (W : Configuration g l), HasDerivAt (fun t => axE C (exactSp φ ψ) k t W) (axE C (exactSp φ ψ) (k + 1) t W) t := fun k t W =>
    (axis_family C hC (exactSp φ ψ)).deriv k W t
  refine ⟨fun t => axE C (exactSp φ ψ) 1 t W, fun t => axE C (exactSp φ ψ) 2 t W, fun t => ?_, fun t => d 1 t W, fun t => ?_⟩
  · simp only [energy_exactTwist]; exact d 0 t W
  · -- the field at `t` is a starting field
    set W' := exactTwist C hC φ ψ t W with hW'
    have s0 : (fun s => axE C (exactSp φ ψ) 0 s W') = fun s => axE C (exactSp φ ψ) 0 (s + t) W := funext fun s => by
      rw [← energy_exactTwist C hC, ← energy_exactTwist C hC, exactTwist_add]
    have s1 : (fun s => axE C (exactSp φ ψ) 1 s W') = fun s => axE C (exactSp φ ψ) 1 (s + t) W := funext fun s => by
      have a := d 0 s W'
      rw [s0] at a
      exact a.unique ((d 0 (s + t) W).comp_add_const s t)
    have s2 : axE C (exactSp φ ψ) 2 0 W' = axE C (exactSp φ ψ) 2 (0 + t) W := by
      have a := d 1 0 W'
      rw [s1] at a
      exact a.unique ((d 1 (0 + t) W).comp_add_const 0 t)
    rw [zero_add] at s2
    show |axE C (exactSp φ ψ) 2 t W| ≤ _
    rw [← s2]
    exact abs_axE_two_le C _ W'

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

/-- A twist of the free links keeps the law of the pinned cell. -/
theorem exactTwist_preserving (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) (t : ℝ) :
    MeasurePreserving (exactTwist C hC φ ψ t) (pinnedLaw Λ haar V) (pinnedLaw Λ haar V) := by
  have hγ : ∀ e, e ∉ Λ → expAt C hC (t * φ e) = 1 := fun e he => by rw [hφ e he, mul_zero, expAt_zero]
  have hδ : ∀ e, e ∉ Λ → expAt C hC (t * ψ e) = 1 := fun e he => by rw [hψ e he, mul_zero, expAt_zero]
  have hT : MeasurePreserving (exactTwist C hC φ ψ t) (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) := measurePreserving_biTwist haar _ _
  refine ⟨hT.measurable, ?_⟩
  have hcomp : exactTwist C hC φ ψ t ∘ pin Λ V = pin Λ (exactTwist C hC φ ψ t V) ∘ exactTwist C hC φ ψ t := funext fun U => (pin_biTwist Λ _ _ V U).symm
  calc (pinnedLaw Λ haar V).map (exactTwist C hC φ ψ t) = ((Measure.pi fun _ : Site l × Axis => haar).map (exactTwist C hC φ ψ t)).map (pin Λ (exactTwist C hC φ ψ t V)) := by
        rw [pinnedLaw, Measure.map_map hT.measurable (measurable_pin Λ V), hcomp, ← Measure.map_map (measurable_pin Λ _) hT.measurable]
    _ = pinnedLaw Λ haar (exactTwist C hC φ ψ t V) := by rw [hT.map_eq]; rfl
    _ = pinnedLaw Λ haar V := pinnedLaw_biTwist Λ haar hγ hδ V

/-- The square of the size of the direction times the squares of the speeds: the bound of `current_moment`. -/
def cornerPrice : ℝ≥0 := ⟨‖C‖ ^ 2 * speedSq (exactSp φ ψ), mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

include hC in
/-- **The current of an exact twist has Gaussian tails**, for every gauge group, direction, volume and pinning, and every `β > 0`. -/
theorem current_tails (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) {β : ℝ≥0} (hβ : 0 < β) :
    HasSubgaussianMGF (fun W => Lg C W (exactSp φ ψ)) (cornerPrice C φ ψ / β) ((pinnedLaw Λ haar V).tilted fun W => -(β * wilsonEnergy W)) := by
  refine subgaussian_of_motion (S := wilsonEnergy) YangMills.continuous_wilsonEnergy.measurable (exactTwist_preserving C hC φ ψ Λ haar hφ hψ V) hβ ?_ fun t W => ?_
  · simpa only [neg_mul] using integrable_wilson (β : ℝ) (pinnedLaw Λ haar V)
  · have h := (exactTwist_bend C hC φ ψ W).tangent t
    have e0 : wilsonEnergy (exactTwist C hC φ ψ 0 W) = wilsonEnergy W := by rw [energy_exactTwist, axE_zero]
    have e1 : deriv (fun t => wilsonEnergy (exactTwist C hC φ ψ t W)) 0 = Lg C W (exactSp φ ψ) := by
      simp only [energy_exactTwist]
      rw [← axE_one_Lg]
      exact ((axis_family C hC (exactSp φ ψ)).deriv 0 W 0).deriv
    rw [e0, e1] at h
    exact h

end exact

/-! ## Light -/

section light

open RH.FreeTurns

/-- The direction of light: `i`, in the Lie algebra of U(1). -/
theorem light_axis : (Complex.I • (1 : Matrix (Fin (u1Group.n + 1)) (Fin (u1Group.n + 1)) ℂ)) ∈ u1Group.lieAlgebra := by
  refine (u1Group.generates _).2 fun t => ⟨phase t, ?_⟩
  show Complex.exp (t * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = NormedSpace.exp (t • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
  have e : t • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = Matrix.diagonal fun _ => (t : ℂ) * Complex.I := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [e, Matrix.exp_diagonal]
  ext i j
  fin_cases i; fin_cases j
  simp [Complex.exp_eq_exp_ℂ]

variable {l : ℕ+}

/-- **Light has the same ceiling**: the current of any twist of U(1) links has Gaussian tails of the same width. -/
theorem light_tails (φ ψ : Site l × Axis → ℝ) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure u1Group.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration u1Group l) {β : ℝ≥0} (hβ : 0 < β) :
    HasSubgaussianMGF (fun W => Lg (Complex.I • (1 : Matrix (Fin (u1Group.n + 1)) (Fin (u1Group.n + 1)) ℂ)) W (exactSp φ ψ))
      (cornerPrice (Complex.I • (1 : Matrix (Fin (u1Group.n + 1)) (Fin (u1Group.n + 1)) ℂ)) φ ψ / β) ((pinnedLaw Λ haar V).tilted fun W => -(β * wilsonEnergy W)) :=
  current_tails _ light_axis φ ψ Λ haar hφ hψ V hβ

end light

end RH.CarriedColour

end

#print axioms YangMills.CurrentMoment.current_moment
#print axioms YangMills.CurrentMoment.ward_current
#print axioms RH.CarriedColour.exactTwist_bend
#print axioms RH.CarriedColour.exactTwist_preserving
#print axioms RH.CarriedColour.current_tails
#print axioms RH.CarriedColour.light_axis
#print axioms RH.CarriedColour.light_tails
