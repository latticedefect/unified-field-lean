import Vendor.Whole.Dec25.CircleBox.Physical
import Vendor.Whole.Dec28.CircleTime.WordEnergy
import Vendor.Whole.Dec28.CircleTime.FieldModulus
import Vendor.Whole.Dec28.BoundedExcess.BoundedExcess
import Vendor.Whole.Dec27.WallDrop.Plaquette
import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# Two feeds: CircleTime into CircleBox, and WallDrop into the cube bound

* **Many points on a circle** (Root I's open input `ContinuumCore`). `RH.GravityLaw.CircleBox.core_gap_bounded` (Dec25) bounds
  the physical gap of the coupled points from two uniform bounds, `UniformTime` and `UniformField`, taken as hypotheses.
  `RH.GravityLaw.CircleTime` (Dec28) proves both for centred insertions of slope `C/g` (`uniformTime_of_normalised`,
  `uniformField_of_gap`), and its docstring names CircleBox, but no theorem fed one into the other.
  `core_gap_bounded_of_centred`: a uniform lower gap, centred insertions of slope `C/g` and signals in every limit pin the
  physical gap in `[γ, B]`. `factorises_of_centred`: a gap running to infinity forces every limit to factorise, with no
  `UniformTime` assumed.
* **Alpöge and Sussman's cube constant** (`RH.CubeExcess`, Dec28). `CubeBoundAt` with `K = 12 β ℓ⁴` is the bound that holds
  outright (`cubeBoundAt_trivial`); their theorem is a constant independent of `β` and `ℓ`. `RH.WallDrop.Z_typical` (Dec27)
  bounds Wilson's SU(2) partition function below by the nearly flat fields, `exp(−L⁴(72 + 6 log β))`.
  `logZ_ge_log`, `cubeBoundAt_log`: the constant grows only like `log β`, `K = ℓ⁴(72 + 6 log β)`; what is left of their
  theorem is the removal of `ℓ⁴` and `log β`.
-/

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root
  RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox RH.GravityLaw.CircleTime
open scoped Topology InnerProductSpace NNReal

namespace RH.TreeStitch.FeedJoins

/-! ## CircleTime feeds CircleBox -/

/-- **The physical gap of the coupled points is bounded** when it is bounded below, the insertions are centred with slopes
`C/g`, and every limit carries a signal: CircleTime's two uniform bounds are CircleBox's two hypotheses. -/
theorem core_gap_bounded_of_centred {κ : Type*} (T : WaveSystem κ) {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs} (hL : 0 < L)
    (h0 : ∀ n, 0 < g n) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) (hc : Centred T g A) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ n, γ ≤ physGap T L g n)
    (H : ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
      SpeedOne K ∨ Interacting K) :
    ∃ B : ℝ, ∀ n, physGap T L g n ≤ B :=
  core_gap_bounded T hL h0 (uniformTime_of_normalised T hL h0 hA) (uniformField_of_gap T hL h0 hγ hgap hA hc) H

/-- **A physical gap running to infinity forces every limit to factorise**, for insertions of slope `C/g`. -/
theorem factorises_of_centred {κ : Type*} (T : WaveSystem κ) {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs} (hL : 0 < L)
    (h0 : ∀ n, 0 < g n) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) {p : ℕ → ℕ}
    {K : List (Letter L) → List (Letter L) → ℂ} (hgap : Tendsto (fun n => physGap T L g (p n)) atTop atTop)
    (hK : Converges L T g A p K) : Factorised K :=
  factorises_of_gap_top T (uniformTime_of_normalised T hL h0 hA) hgap hK

/-! ## WallDrop feeds the cube bound -/

/-- **`log Z ≥ −L⁴(72 + 6 log β)`** for Wilson's SU(2) box at `β ≥ 1`, from WallDrop's nearly flat fields. -/
theorem logZ_ge_log {β : ℝ} (hβ : 1 ≤ β) (L : ℕ) :
    -((L : ℝ) ^ 4 * (72 + 6 * Real.log β)) ≤ RH.CubeExcess.logZ 2 β L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have := (RH.CubeExcess.logZ_bounds 2 (by linarith : (0 : ℝ) ≤ β) 0).1
    simpa using this
  · have : NeZero L := ⟨hL.ne'⟩
    unfold RH.CubeExcess.logZ
    rw [RH.OneBox.boxZ_wilson]
    have h := RH.WallDrop.Z_typical (L := L) hβ
    calc -((L : ℝ) ^ 4 * (72 + 6 * Real.log β))
        = Real.log (Real.exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β)))) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) h

/-- **Alpöge and Sussman's cube bound with a constant growing like `log β`**: `K = ℓ⁴(72 + 6 log β)` for SU(2) at `β ≥ 1`,
in place of `cubeBoundAt_trivial`'s `12 β ℓ⁴`. -/
theorem cubeBoundAt_log {β : ℝ} (hβ : 1 ≤ β) (q n₀ n₁ ℓ : ℕ) :
    RH.CubeExcess.CubeBoundAt 2 β ((ℓ : ℝ) ^ 4 * (72 + 6 * Real.log β)) q n₀ n₁ ℓ := by
  intro n m _ _ _ _ _ _
  have h1 := (RH.CubeExcess.logZ_bounds 2 (by linarith : (0 : ℝ) ≤ β) (n * ℓ)).2
  have h2 := logZ_ge_log hβ (m * ℓ)
  have h3 : 0 ≤ (m : ℝ) ^ 4 / (n : ℝ) ^ 4 := by positivity
  have h4 : RH.CubeExcess.logZ 2 β (n * ℓ) * ((m : ℝ) ^ 4 / (n : ℝ) ^ 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h3
  have e : (((m * ℓ : ℕ) : ℝ)) ^ 4 * (72 + 6 * Real.log β) = (ℓ : ℝ) ^ 4 * (72 + 6 * Real.log β) * (m : ℝ) ^ 4 := by
    push_cast; ring
  linarith

end RH.TreeStitch.FeedJoins

#print axioms RH.TreeStitch.FeedJoins.core_gap_bounded_of_centred
#print axioms RH.TreeStitch.FeedJoins.factorises_of_centred
#print axioms RH.TreeStitch.FeedJoins.logZ_ge_log
#print axioms RH.TreeStitch.FeedJoins.cubeBoundAt_log
