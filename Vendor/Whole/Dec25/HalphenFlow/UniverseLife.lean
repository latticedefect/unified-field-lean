import Vendor.Whole.Dec25.HalphenFlow.ClosedUniverse
import Vendor.Whole.Dec25.PenroseFocusing.RicciFocus

/-!
# The life of an uneven closed universe under the Ricci flow

`RH.PenroseFocusing.ricci_life` takes `R' = 2|Ric|²` as a hypothesis. `RH.HalphenFlow.scal_rate` proves it for the closed universe with three
sides, from the Ricci flow of the tree's metric. **`universe_life`** is the two together: if the scalar curvature starts at `R(0) > 0` the flow
lasts less than `3/(2R(0))`, whether the sides are equal or not.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.VortexJoins
open Real (exp log)

/-- **A closed universe of positive curvature, uneven or not, does not survive the flow**: it lasts less than `3/(2R(0))`. -/
theorem universe_life {c : ℝ → Fin 3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : IsRicciFlow (fun s => still (c s)) (Set.Icc 0 L) {x | Real.sin (x 1) ≠ 0}) (h0 : 0 < scal (c 0)) :
    L < 3 / (2 * scal (c 0)) := by
  rw [isRicciFlow_still_iff] at h
  have hf : ∀ s ∈ Set.Icc 0 L, ∀ i, HasDerivAt (fun s => c s i) (-ricSide (c s) i) s := fun s hs i => by
    simpa only [ricSide, neg_neg] using h s hs i
  have e : ∀ s, ∑ i, Matrix.diagonal (ricSide (c s)) i i = scal (c s) := fun s => by simp [scal]
  have e2 : ∀ s, ∑ i, ∑ j, Matrix.diagonal (ricSide (c s)) i j ^ 2 = ∑ i, ricSide (c s) i ^ 2 := fun s => by
    simp [Matrix.diagonal_apply, Fin.sum_univ_three]
  have hr := RH.PenroseFocusing.ricci_life (Ric := fun s => Matrix.diagonal (ricSide (c s))) (n := 3) (by norm_num) hL
    (fun s hs => by simp only [e, e2]; exact scal_rate (hf s hs)) (by simpa only [e] using h0)
  simpa only [e, Nat.cast_ofNat] using hr

end RH.HalphenFlow

#print axioms RH.HalphenFlow.universe_life
