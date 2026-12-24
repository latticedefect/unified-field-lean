import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {n : ℕ} (K : Fin n → Submodule ℝ E)

private theorem rc_select_pair (x f : E) (w : Fin n → ℝ) (a : ℝ)
    (hf : ∀ i, w i = a ∨ f ∈ K i) :
    ⟪f, ∑ i, w i • (lossMap K i x)⟫ = a * ⟪f, generator K x⟫ := by
  simp only [generator, sum_apply, inner_sum, Finset.mul_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf i with hi | hi
  · rw [hi]
  · have hz : ⟪f, lossMap K i x⟫ = 0 :=
      (K i)ᗮ.starProjection_apply_mem x f hi
    simp [hz]

/-- Weighted comparison for a possibly large source and target.
No count of the blocks meeting either observable appears in the conclusion. -/
theorem compensated_comparison {t : ℝ} (ht : 0 < t) (hn : 8 ≤ n)
    (hf : FarSquare K) (hx : Compensated K (stepC (t^2)))
    (s m : ℕ) (f g : E) (hk : f ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (ha : ∀ i, depth s m i = 0 ∨ f ∈ K i)
    (hb : ∀ i, depth s m i = m ∨ g ∈ K i) :
    (1+t)^m * |⟪f,g⟫| ≤ Real.sqrt 2 * ‖f‖ * ‖g‖ := by
  have hρ : 0 < 1 - 2 * stepC (t^2) := by
    linarith only [stepC_lt (pow_pos ht 2)]
  have hs := signed_compensated K hn (stepC_nonneg (sq_nonneg t)) (stepC_le (sq_nonneg t)) hf hx
  obtain ⟨x, he⟩ := gen_preimage K hρ hs f hk
  let w := tilt t s m (n := n)
  let z := ∑ i, w i • lossMap K i x
  have hs₁ : ⟪f, ∑ i, (w i)^2 • lossMap K i x⟫ = 1 * ⟪f, generator K x⟫ := by
    apply rc_select_pair
    intro i
    exact (ha i).imp_left fun e => by simp only [w, tilt, e, pow_zero, one_pow]
  have hs₂ : ⟪g, z⟫ = (1+t)^m * ⟪g, generator K x⟫ := by
    apply rc_select_pair
    intro i
    exact (hb i).imp_left fun e => by simp only [w, tilt, e]
  have hu : ∑ i, lossMap K i x = f := by simpa only [generator, sum_apply] using he
  have hsq := weighted_compensated K hn ht hf hx s m x
  dsimp only at hsq
  rw [hu, hs₁, he, one_mul, real_inner_self_eq_norm_sq] at hsq
  have hz : ‖z‖ ≤ Real.sqrt 2 * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact hsq
  rw [he, real_inner_comm f g] at hs₂
  calc
    _ = |⟪g,z⟫| := by rw [hs₂, abs_mul, abs_of_pos (by positivity : 0 < (1+t)^m)]
    _ ≤ ‖g‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by rw [mul_comm ‖g‖]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg g)



open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
variable {h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "K" => (exterior (n := n) (h := h) d β)
local notation "W" => Space (n*h)
local notation "T" => ZMod (n*h)

theorem avg_wilson (hn : 8 ≤ n) (hh : 2 ≤ h) {t : ℝ} (ht : 0 < t)
    (htest : AveragedTest d β n h (stepC (t^2))) (s m : ℕ) (f g : W)
    (hk : f ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (ha : ∀ i, depth s m i = 0 ∨ f ∈ K i)
    (hb : ∀ i, depth s m i = m ∨ g ∈ K i) :
    (1+t)^m * |⟪f,g⟫| ≤ Real.sqrt 2 * ‖f‖ * ‖g‖ := by
  exact compensated_comparison K ht hn (wilson_far d β hn hh)
    (averaged_compensated d β (stepC_nonneg (sq_nonneg t)) htest) s m f g hk ha hb

/-- The estimate applies at every lag with room on both periodic arcs.
No semigroup composition of finite-volume rows is used. -/
theorem avg_row (hn : 8 ≤ n) (hh : 2 ≤ h) {t : ℝ} (ht : 0 < t)
    (htest : AveragedTest d β n h (stepC (t^2))) (m p : ℕ)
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
  have he := avg_wilson d β hn hh ht htest 0 m x.val.val y.val.val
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
