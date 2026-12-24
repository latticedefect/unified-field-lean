import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTAbstract
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "K" => (exterior (n := n) (h := h) d β)
local notation "W" => Space (n*h)
local notation "T" => ZMod (n*h)

theorem tilt_wilson (hn : 8 ≤ n) (hh : 2 ≤ h) {t : ℝ} (ht : 0 < t)
    (htest : PinnedTest d β n h (stepC (t^2))) (s m : ℕ) (f g : W)
    (hk : f ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (ha : ∀ i, depth s m i = 0 ∨ f ∈ K i)
    (hb : ∀ i, depth s m i = m ∨ g ∈ K i) :
    (1+t)^m * |⟪f,g⟫| ≤ Real.sqrt 2 * ‖f‖ * ‖g‖ := by
  have hc := stepC_nonneg (sq_nonneg t)
  have hm := interface_neighbor d β hc ((pinned_iff d β hh hc).mp htest)
  have hs := neighbor_signed d β hn hh hc (by linarith only [stepC_lt (pow_pos ht 2)]) hm
  refine weighted_comparison K ht hn hs ?_ ?_ s m f g hk ha hb
  · intro x i j hfar
    rw [separated_square d β hn hh hfar x]
    exact sq_nonneg _
  · intro x i j hne hnear
    exact edge_product (U := K i) (V := K j) (Submodule.isClosed_topologicalClosure _)
      (Submodule.isClosed_topologicalClosure _) hc (mean_angle d β i j hc (hm i j hne hnear)) x

/-- The estimate applies at every lag with room on both periodic arcs.
No semigroup composition of finite-volume rows is used. -/
theorem tilt_row (hn : 8 ≤ n) (hh : 2 ≤ h) {t : ℝ} (ht : 0 < t)
    (htest : PinnedTest d β n h (stepC (t^2))) (m p : ℕ)
    (hp : (m+1)*h ≤ p) (hq : p < (n-m)*h) :
    ‖rowTransfer d β (0 : T) (p : T)‖ ≤ Real.sqrt 2 / (1+t)^m := by
  have hc : 0 ≤ Real.sqrt 2 / (1+t)^m := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro y hy
  let z := rowTransfer d β (0 : T) (p : T) y
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · simpa [hz] using hc
  have hpos := norm_pos_iff.mpr hz
  let x := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have ha (i : Fin n) : depth 0 m i = 0 ∨ (x.val.val : W) ∈ K i := by
    by_cases hi : Hits h i 0
    · left
      simpa only [depth, zero_add, Nat.sub_zero] using ramp_zero hn hh m i hi
    · exact Or.inr (boundary_le_exterior d β hi x.val.property)
  have hb (i : Fin n) : depth 0 m i = m ∨ (y.val.val : W) ∈ K i := by
    by_cases hi : Hits h i (p : T)
    · left
      simpa only [depth, zero_add, Nat.sub_zero] using ramp_target hn hh m p hp hq i hi
    · exact Or.inr (boundary_le_exterior d β hi y.val.property)
  have he := tilt_wilson d β hn hh ht htest 0 m x.val.val y.val.val
    (wilson_vacuum d β hn hh 0 x) ha hb
  have hx' : ‖(x.val.val : W)‖ = 1 := hx
  have hy' : ‖(y.val.val : W)‖ = 1 := hy
  rw [hx', hy', mul_one, mul_one, ← transfer_pair d β _ _ x.val y.val] at he
  change (1+t)^m * |⟪x, z⟫| ≤ Real.sqrt 2 at he
  unfold x at he
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hpos.ne',
    abs_of_pos hpos] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he

end R35.Block
