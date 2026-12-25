import Vendor.Whole.Dec25.HurwitzGauge.ObsTension
import Vendor.Whole.Dec25.ToricCode.SheetBridge

/-!
# The loop and the expectation of `ObsLoop.lean` are the tree's

* **`faceExp_wilson`**: with Wilson's weight `e^{β · ½ tr}` on every face, `faceExp L` is the tree's `wilsonExpectation 2 L β`
  (`StatementsV3`), so the 4D theory of `ObsLoop.lean` is the tree's 4D lattice with the weight as a parameter.
* **`loopHol_eq_rectHol`**: `loopHol U x μ ν T` is the tree's rectangle `RH.ToricCode.rectHol U x μ ν T 1`
  (`Vendor/Whole/Dec25/ToricCode/SheetBridge.lean`); `rectHol_swap`: the `1 × T` rectangle is the `T × 1` one of the other order of the
  plane, run backwards.
* `SheetLeads s u n R T`: the statement for a general rectangle that its loop is `c_n^{kRT}` to leading order as `k → ∞`, uniformly in
  the volume. **`sheetLeads_width_one`**: it is proved at `R × 1` and `1 × T`, for a dominant spin.

**`SheetLeads` is not expected for large rectangles.** At even `n` the representation `n` occurs in `n ⊗ n`, so a tube of flux
`n` with cross-section one plaquette, laid along the perimeter, screens the source. It has about `8 (R + T)` faces, fewer than `R T` when both
sides are above `16`, and its amplitude, of order `c_n^{8k(R+T)}`, is then larger than `c_n^{kRT}`. This is an argument, not a theorem of this file. The definition is stated for each `R`, `T` and is used at
width one only.

Used by name: `wilson_weight` (`Dec23/CubeGlue/FluxSum.lean`), `rectHol`, `rowHol` (`SheetBridge.lean`), `step_loop_ratio`
(`ObsTension.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.CubeGlue RH.ToricCode
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]

/-- **With Wilson's weight the expectation is the tree's.** -/
theorem faceExp_wilson (β : ℝ) (F : LatticeConfig 2 L → ℝ) : faceExp L (plaqWeight β) F = wilsonExpectation 2 L β F := by
  have hne : Real.exp (-β) ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have h1 : ∫ U, F U * Real.exp (-wilsonAction 2 L β U) ∂latticeHaar 2 L =
      Real.exp (-β) ^ Fintype.card (Face L) * ∫ U, F U * ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => by simp only; rw [wilson_weight]; ring)
  have h2 : wilsonPartitionFunction 2 L β =
      Real.exp (-β) ^ Fintype.card (Face L) * ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
    rw [wilsonPartitionFunction, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => wilson_weight β U)
  rw [wilsonExpectation, h1, h2, mul_div_mul_left _ _ hne, faceExp]

theorem row_eq_rowHol {l : ℕ → Link L} (U : LatticeConfig 2 L) {y : LatticeSite L} {μ : Fin 4}
    (h : ∀ j : ℕ, l j = (y + Pi.single μ (j : ZMod L), μ)) : ∀ T, Strip.row l T U = rowHol U y μ T
  | 0 => rfl
  | T + 1 => by rw [Strip.row, rowHol, row_eq_rowHol U h T, lk, h T]

/-- **The loop is the tree's rectangle.** -/
theorem loopHol_eq_rectHol (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) :
    loopHol U x μ ν T = rectHol U x μ ν T 1 := by
  have h1 := row_eq_rowHol (l := bL x μ) U (y := x) (μ := μ) (fun j => rfl) T
  have h2 := row_eq_rowHol (l := tL x μ ν) U (y := x + Pi.single ν ((1 : ℕ) : ZMod L)) (μ := μ) (fun j => by
    simp only [tL, st, latticeShift, Nat.cast_one]; rw [add_right_comm]) T
  rw [loopHol, rectHol, h1, h2]
  simp [rowHol, lk, eL, st]

/-- The rectangle with its two directions exchanged is the same loop run backwards. -/
theorem rectHol_swap (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) :
    rectHol U x ν μ T R = (rectHol U x μ ν R T)⁻¹ := by
  simp only [rectHol]; group

/-- The normalised character of the `R × T` rectangle. -/
def rectVar (n : ℕ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  chiK n (rectHol U x μ ν R T) / ((n : ℝ) + 1)

theorem rectVar_width_one (n : ℕ) (x : LatticeSite L) (μ ν : Fin 4) (T : ℕ) :
    rectVar n x μ ν T 1 = loopVar n x μ ν T ∧ rectVar n x ν μ 1 T = loopVar n x μ ν T := by
  constructor <;> funext U
  · rw [rectVar, loopVar, loopHol_eq_rectHol]
  · rw [rectVar, loopVar, loopHol_eq_rectHol, rectHol_swap, chiK_inv]

variable {ι : Type*}

/-- **The sheet leads at the rectangle `R × T`**: with the density of `k` steps on every face, its loop of spin `n/2` over
`c_n^{kRT}` tends to `1` as `k → ∞`, uniformly in the side `L ≥ 3`, `R, T ≤ L`, the place and the plane. -/
def SheetLeads (s : Finset ι) (u : ι → SUN 2) (n R T : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L], 3 ≤ L → R ≤ L → T ≤ L →
    ∀ (x : LatticeSite L) (μ ν : Fin 4), μ ≠ ν →
      |faceExp L (dens s u k) (rectVar n x μ ν R T) / coef s u n ^ (k * (R * T)) - 1| ≤ η

/-- **The sheet leads at width one**, at every length, for a spin whose coefficient is above the square of all the others. -/
theorem sheetLeads_width_one {s : Finset ι} {u : ι → SUN 2} (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {M : ℝ} (hM : ∀ m, 1 ≤ m → |coef s u m| ≤ M) {n : ℕ} (hn : 1 ≤ n)
    (hMn : M ^ 2 < |coef s u n|) (T : ℕ) : SheetLeads s u n T 1 ∧ SheetLeads s u n 1 T := by
  constructor <;> intro η hη <;> obtain ⟨k₀, h4, hk⟩ := step_loop_ratio hs hσ h hM hn hMn T hη
  · refine ⟨k₀, h4, fun k hk' L _ hL hT _ x μ ν hμν => ?_⟩
    rw [(rectVar_width_one n x μ ν T).1, mul_one]
    exact hk k hk' L hL hT x μ ν hμν
  · refine ⟨k₀, h4, fun k hk' L _ hL _ hT x μ ν hμν => ?_⟩
    rw [(rectVar_width_one n x ν μ T).2, one_mul]
    exact hk k hk' L hL hT x ν μ hμν.symm

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.faceExp_wilson
#print axioms RH.HurwitzGauge.loopHol_eq_rectHol
#print axioms RH.HurwitzGauge.sheetLeads_width_one
