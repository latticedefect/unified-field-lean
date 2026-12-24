import Vendor.Whole.Dec23.CubeGlue.CubeFlux
set_option autoImplicit false
noncomputable section
namespace RH.CubeGlue
open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
theorem prod_two {γ : Type} {u : ℕ → ℝ} {v : γ → ℝ} {s : ℝ} (hu : Summable fun n => |u n|) (hv : Summable fun k => |v k|) (h : HasSum v s) :
    (Summable fun x : ℕ × γ => |u x.1| * |v x.2|) ∧ HasSum (fun x : ℕ × γ => u x.1 * v x.2) ((∑' n, u n) * s) := by
  constructor
  · exact Summable.mul_of_nonneg (f := fun n => |u n|) (g := fun k => |v k|) hu hv (fun n => abs_nonneg (u n)) (fun k => abs_nonneg (v k))
  · exact HasSum.mul (Summable.of_abs hu).hasSum h (summable_mul_of_summable_norm hu (hv : Summable fun k => ‖v k‖))
