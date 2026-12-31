import Vendor.Whole.Dec31.CurvatureGap.StepMeasure
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The walk of one link in the field of its neighbours

`walk A s f U = ∫ [f(U) + σ(w) (f(U g) − f(U))]`, `g` one step of `stepM s`, `w = Re Tr (A U (g − 1))` what the step gains from the action,
`σ(x) = 1/(1 + e^{−x})`: propose the turn `g`, take it with probability `σ(w)`. It keeps the law with density `e^{Re Tr (A U)}` exactly
(`walk_inv`, in `Contraction.lean`).

* `sg_*`: the few facts on `σ`.
* `Smooth.diff_le`, `Smooth.taylor`, `Smooth.psi`: what a bounded Lipschitz derivative gives.
* **`walk_smooth`**: one step sends a smooth function with constant `M` to one with constant `M (1 + C s²)`, `C` a function of `‖A‖` and `N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix NormedSpace RH.SpectralWeight Real
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-! ## The acceptance `σ` -/

theorem sg_bound {φ φ' : ℝ → ℝ} {C : ℝ} (h : ∀ t, HasDerivAt φ (φ' t) t) (x y : ℝ) (hb : ∀ t, |t| ≤ |x| + |y| → |φ' t| ≤ C) :
    |φ x - φ y| ≤ C * |x - y| := by
  have h1 := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := C)
    (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hb t ?_) Set.left_mem_uIcc Set.right_mem_uIcc
  · simpa [Real.norm_eq_abs] using h1
  · rcases Set.mem_uIcc.1 ht with h | h <;> rw [abs_le] <;>
      constructor <;> linarith [neg_abs_le x, neg_abs_le y, le_abs_self x, le_abs_self y, abs_nonneg x, abs_nonneg y]

theorem sg_quarter (x : ℝ) : 0 ≤ sigmoid x * (1 - sigmoid x) ∧ sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
  have h1 := sigmoid_pos x
  have h2 := sigmoid_lt_one x
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (sigmoid x - 1 / 2)]

theorem sg_lip (x y : ℝ) : |sigmoid x - sigmoid y| ≤ 1 / 4 * |x - y| :=
  sg_bound (fun t => hasDerivAt_sigmoid t) x y fun t _ => by
    rw [abs_of_nonneg (sg_quarter t).1]; exact (sg_quarter t).2

theorem sg_half (x : ℝ) : |sigmoid x - 1 / 2| ≤ 1 / 4 * |x| := by
  have h := sg_lip x 0
  rw [sigmoid_zero, sub_zero] at h
  rwa [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]

theorem sg_lin (x y : ℝ) : |sigmoid x - sigmoid y - 1 / 4 * (x - y)| ≤ 1 / 4 * (|x| + |y|) * |x - y| := by
  have h := sg_bound (φ := fun t => sigmoid t - 1 / 4 * t) (φ' := fun t => sigmoid t * (1 - sigmoid t) - 1 / 4 * 1)
    (C := 1 / 4 * (|x| + |y|)) (fun t => (hasDerivAt_sigmoid t).sub ((hasDerivAt_id t).const_mul _)) x y fun t ht => by
      have h1 := sg_half t
      have h2 : |sigmoid t - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [sigmoid_pos t, sigmoid_lt_one t]
      have e : sigmoid t * (1 - sigmoid t) - 1 / 4 * 1 = -(sigmoid t - 1 / 2) ^ 2 := by ring
      rw [e, abs_neg, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (sigmoid t - 1 / 2)]
  have e : sigmoid x - sigmoid y - 1 / 4 * (x - y) = sigmoid x - 1 / 4 * x - (sigmoid y - 1 / 4 * y) := by ring
  rw [e]; exact h

theorem sg_der_lip (x y : ℝ) : |sigmoid x * (1 - sigmoid x) - sigmoid y * (1 - sigmoid y)| ≤ 1 / 4 * |x - y| := by
  have e : sigmoid x * (1 - sigmoid x) - sigmoid y * (1 - sigmoid y) = (sigmoid x - sigmoid y) * (1 - sigmoid x - sigmoid y) := by ring
  rw [e, abs_mul]
  have h : |1 - sigmoid x - sigmoid y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sigmoid_pos x, sigmoid_pos y, sigmoid_lt_one x, sigmoid_lt_one y]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (sg_lip x y)

/-- **Detailed balance.** -/
theorem sg_balance (x y : ℝ) : sigmoid (x - y) * Real.exp y = sigmoid (y - x) * Real.exp x := by
  have h := sigmoid_mul_rexp_neg (x - y)
  rw [neg_sub] at h
  rw [← h, mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ## Smooth functions -/

theorem cont_of_gd {F : SUN N → ℝ} {C : ℝ} (h : ∀ g g₀, |F g - F g₀| ≤ C * gd g g₀) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro g₀
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun g => C * gd g g₀)
    (fun g => by rw [Real.dist_eq]; exact h g g₀) ?_)
  have hc : Continuous fun g : SUN N => C * gd g g₀ := continuous_const.mul (continuous_gd g₀)
  have h1 : Filter.Tendsto (fun g : SUN N => C * gd g g₀) (nhds g₀) (nhds (C * gd g₀ g₀)) := hc.tendsto g₀
  rwa [gd_self, mul_zero] at h1

theorem norm_mul_coe_sub (U : Mat N) (g g₀ : SUN N) : ‖U * (g : Mat N) - U * (g₀ : Mat N)‖ ≤ ‖U‖ * gd g g₀ := by
  rw [← mul_sub]; exact norm_mul_le _ _

theorem mul_coe_sub_self (U : Mat N) (g : SUN N) : U * (g : Mat N) - U = U * ((g : Mat N) - 1) := by rw [mul_sub, mul_one]

namespace Smooth

variable {f : Mat N → ℝ} {f' : Mat N → Mat N → ℝ} {M : ℝ}

theorem line (h : Smooth f f' M) {U H : Mat N} {t : ℝ} (ht : U + t • H ∈ Dom N) :
    HasDerivAt (fun u : ℝ => f (U + u • H)) (f' (U + t • H) H) t := by
  have h1 := h.der _ ht H
  have h2 : HasDerivAt (fun v : ℝ => f (U + t • H + v • H)) (f' (U + t • H) H) (t - t) := by rwa [sub_self]
  refine (h2.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  show f (U + u • H) = f (U + t • H + (u - t) • H)
  congr 1; rw [sub_smul]; abel

theorem seg_mem {U V : Mat N} (hU : U ∈ Dom N) (hV : V ∈ Dom N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : U + t • (V - U) ∈ Dom N :=
  (convex_dom N).add_smul_sub_mem hU hV ht

/-- The mean value inequality along a segment of the ball. -/
theorem segment {φ φ' : ℝ → ℝ} {C : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ C) : |φ 1 - φ 0| ≤ C :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => (h t ht).hasDerivWithinAt) fun t ht => hb t ⟨ht.1, ht.2.le⟩

theorem diff_le (h : Smooth f f' M) {U V : Mat N} (hU : U ∈ Dom N) (hV : V ∈ Dom N) : |f V - f U| ≤ M * ‖V - U‖ := by
  have h1 := segment (φ := fun t => f (U + t • (V - U))) (fun t ht => h.line (seg_mem hU hV ht))
    fun t ht => h.bd _ (seg_mem hU hV ht) _
  simpa using h1

theorem taylor (h : Smooth f f' M) (hM : 0 ≤ M) {U V : Mat N} (hU : U ∈ Dom N) (hV : V ∈ Dom N) :
    |f V - f U - f' U (V - U)| ≤ M * ‖V - U‖ ^ 2 := by
  have h1 := segment (φ := fun t => f (U + t • (V - U)) - t * f' U (V - U))
    (φ' := fun t => f' (U + t • (V - U)) (V - U) - 1 * f' U (V - U)) (C := M * ‖V - U‖ ^ 2)
    (fun t ht => (h.line (seg_mem hU hV ht)).sub ((hasDerivAt_id t).mul_const _)) fun t ht => by
      rw [one_mul]
      refine (h.lip _ (seg_mem hU hV ht) _ hU _).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg (V - U)) ht.2) hM)
        (norm_nonneg (V - U))
      calc _ ≤ _ := h2
        _ = _ := by ring
  have e : f V - f U - f' U (V - U) =
      f (U + (1 : ℝ) • (V - U)) - 1 * f' U (V - U) - (f (U + (0 : ℝ) • (V - U)) - 0 * f' U (V - U)) := by
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel]; ring
  rw [e]; exact h1

/-- The derivative seen after a step. -/
theorem der_step (h : Smooth f f' M) (hM : 0 ≤ M) {U : Mat N} (hU : U ∈ Dom N) (H : Mat N) (g : SUN N) :
    |f' (U * (g : Mat N)) (H * (g : Mat N)) - f' U H| ≤ M * (Real.sqrt N + 2) * ‖(g : Mat N) - 1‖ * ‖H‖ := by
  have hUn := (mem_dom.1 hU).le
  have h1 := h.lip _ (mul_mem_dom hU g) _ hU (H * (g : Mat N))
  have h2 := h.bd U hU (H * ((g : Mat N) - 1))
  have e : f' U (H * ((g : Mat N) - 1)) = f' U (H * (g : Mat N)) - f' U H := by
    rw [mul_sub, mul_one, sub_eq_add_neg, h.add U hU, ← neg_one_smul ℝ H, h.smul U hU]; ring
  rw [e] at h2
  rw [mul_coe_sub_self, norm_mul_unitary] at h1
  have hg := norm_nonneg ((g : Mat N) - 1)
  have hH := norm_nonneg H
  have b1 : M * ‖U * ((g : Mat N) - 1)‖ * ‖H‖ ≤ M * ((Real.sqrt N + 1) * ‖(g : Mat N) - 1‖) * ‖H‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hUn hg)) hM) hH
  have b2 : M * ‖H * ((g : Mat N) - 1)‖ ≤ M * (‖H‖ * ‖(g : Mat N) - 1‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hM
  have e2 : f' (U * (g : Mat N)) (H * (g : Mat N)) - f' U H =
      (f' (U * (g : Mat N)) (H * (g : Mat N)) - f' U (H * (g : Mat N))) + (f' U (H * (g : Mat N)) - f' U H) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add (h1.trans b1) (h2.trans b2)).trans (le_of_eq ?_))
  ring

theorem psi (h : Smooth f f' M) (hM : 0 ≤ M) {U V : Mat N} (hU : U ∈ Dom N) (hV : V ∈ Dom N) (g : SUN N) :
    |(f (V * (g : Mat N)) - f V) - (f (U * (g : Mat N)) - f U)| ≤ M * (Real.sqrt N + 2) * ‖(g : Mat N) - 1‖ * ‖V - U‖ := by
  have e : ∀ t : ℝ, (U + t • (V - U)) * (g : Mat N) = U * (g : Mat N) + t • ((V - U) * (g : Mat N)) := fun t => by
    rw [add_mul, smul_mul_assoc]
  have h1 := segment (φ := fun t => f (U * (g : Mat N) + t • ((V - U) * (g : Mat N))) - f (U + t • (V - U)))
    (φ' := fun t => f' ((U + t • (V - U)) * (g : Mat N)) ((V - U) * (g : Mat N)) - f' (U + t • (V - U)) (V - U))
    (C := M * (Real.sqrt N + 2) * ‖(g : Mat N) - 1‖ * ‖V - U‖)
    (fun t ht => by
      have hm := mul_mem_dom (seg_mem hU hV ht) g
      have h2 := h.line (U := U * (g : Mat N)) (H := (V - U) * (g : Mat N)) (t := t) (by rw [← e]; exact hm)
      rw [← e] at h2
      exact h2.sub (h.line (seg_mem hU hV ht)))
    fun t ht => h.der_step hM (seg_mem hU hV ht) _ g
  have e2 : (f (V * (g : Mat N)) - f V) - (f (U * (g : Mat N)) - f U) =
      f (U * (g : Mat N) + (1 : ℝ) • ((V - U) * (g : Mat N))) - f (U + (1 : ℝ) • (V - U)) -
        (f (U * (g : Mat N) + (0 : ℝ) • ((V - U) * (g : Mat N))) - f (U + (0 : ℝ) • (V - U))) := by
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel]
    rw [← add_mul, add_sub_cancel]
  rw [e2]; exact h1

theorem step_le (h : Smooth f f' M) (hM : 0 ≤ M) {U : Mat N} (hU : U ∈ Dom N) (g : SUN N) :
    |f (U * (g : Mat N)) - f U| ≤ M * (Real.sqrt N + 2) * ‖(g : Mat N) - 1‖ := by
  refine (h.diff_le hU (mul_mem_dom hU g)).trans ?_
  rw [mul_coe_sub_self, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) hM
  linarith [mem_dom.1 hU]

theorem cont_mul (h : Smooth f f' M) (hM : 0 ≤ M) {U : Mat N} (hU : U ∈ Dom N) : Continuous fun g : SUN N => f (U * (g : Mat N)) :=
  cont_of_gd (C := M * ‖U‖) fun g g₀ => by
    refine (h.diff_le (mul_mem_dom hU g₀) (mul_mem_dom hU g)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_coe_sub U g g₀) hM

theorem cont_coe (h : Smooth f f' M) : Continuous fun g : SUN N => f (g : Mat N) :=
  cont_of_gd (C := M) fun g g₀ => h.diff_le (coe_mem_dom g₀) (coe_mem_dom g)

theorem cont_der (h : Smooth f f' M) (hM : 0 ≤ M) {U : Mat N} (hU : U ∈ Dom N) (H : Mat N) :
    Continuous fun g : SUN N => f' (U * (g : Mat N)) (H * (g : Mat N)) :=
  cont_of_gd (C := M * ‖U‖ * ‖H‖ + M * ‖H‖) fun g g₀ => by
    have h1 := h.lip _ (mul_mem_dom hU g) _ (mul_mem_dom hU g₀) (H * (g : Mat N))
    have h2 := h.bd _ (mul_mem_dom hU g₀) (H * (g : Mat N) - H * (g₀ : Mat N))
    have e : f' (U * (g₀ : Mat N)) (H * (g : Mat N) - H * (g₀ : Mat N)) =
        f' (U * (g₀ : Mat N)) (H * (g : Mat N)) - f' (U * (g₀ : Mat N)) (H * (g₀ : Mat N)) := by
      rw [sub_eq_add_neg, h.add _ (mul_mem_dom hU g₀), ← neg_one_smul ℝ (H * (g₀ : Mat N)), h.smul _ (mul_mem_dom hU g₀)]; ring
    rw [e] at h2
    rw [norm_mul_unitary] at h1
    have b1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_mul_coe_sub U g g₀) hM) (norm_nonneg H)
    have b2 := mul_le_mul_of_nonneg_left (norm_mul_coe_sub H g g₀) hM
    have e2 : f' (U * (g : Mat N)) (H * (g : Mat N)) - f' (U * (g₀ : Mat N)) (H * (g₀ : Mat N)) =
        (f' (U * (g : Mat N)) (H * (g : Mat N)) - f' (U * (g₀ : Mat N)) (H * (g : Mat N))) +
          (f' (U * (g₀ : Mat N)) (H * (g : Mat N)) - f' (U * (g₀ : Mat N)) (H * (g₀ : Mat N))) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ((add_le_add (h1.trans b1) (h2.trans b2)).trans (le_of_eq ?_))
    ring

end Smooth

/-! ## The walk -/

/-- What the step `g` gains from the action. -/
def gain (A U : Mat N) (g : SUN N) : ℝ := tr A (U * ((g : Mat N) - 1))

theorem abs_gain_le (A U : Mat N) (g : SUN N) : |gain A U g| ≤ ‖A‖ * ‖U‖ * ‖(g : Mat N) - 1‖ := by
  refine (abs_tr_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

theorem gain_line (A U H : Mat N) (t : ℝ) (g : SUN N) : gain A (U + t • H) g = gain A U g + t * gain A H g := by
  unfold gain; rw [add_mul, smul_mul_assoc, (lin_tr A).add, (lin_tr A).smul]

theorem gain_sub (A U V : Mat N) (g : SUN N) : gain A U g - gain A V g = gain A (U - V) g := by
  unfold gain; rw [sub_mul, (lin_tr A).sub]

theorem continuous_gain (A U : Mat N) : Continuous (gain A U) :=
  (lin_tr A).continuous.comp (continuous_const.mul continuous_coe_sub_one)

/-- The value after one proposed step. -/
def stepV (A : Mat N) (f : Mat N → ℝ) (U : Mat N) (g : SUN N) : ℝ :=
  f U + sigmoid (gain A U g) * (f (U * (g : Mat N)) - f U)

/-- **One step of the walk.** -/
def walk (hN : N ≠ 0) (s : ℝ) (A : Mat N) (f : Mat N → ℝ) (U : Mat N) : ℝ := ∫ g, stepV A f U g ∂stepM hN s

/-- Its derivative before the average. -/
def stepD (A : Mat N) (f : Mat N → ℝ) (f' : Mat N → Mat N → ℝ) (U H : Mat N) (g : SUN N) : ℝ :=
  f' U H + sigmoid (gain A U g) * (f' (U * (g : Mat N)) (H * (g : Mat N)) - f' U H) +
    sigmoid (gain A U g) * (1 - sigmoid (gain A U g)) * gain A H g * (f (U * (g : Mat N)) - f U)

section walk

variable {f : Mat N → ℝ} {f' : Mat N → Mat N → ℝ} {M : ℝ}

theorem cont_stepV (h : Smooth f f' M) (hM : 0 ≤ M) (A : Mat N) {U : Mat N} (hU : U ∈ Dom N) : Continuous (stepV A f U) :=
  continuous_const.add ((continuous_sigmoid.comp (continuous_gain A U)).mul ((h.cont_mul hM hU).sub continuous_const))

theorem cont_stepD (h : Smooth f f' M) (hM : 0 ≤ M) (A : Mat N) {U : Mat N} (hU : U ∈ Dom N) (H : Mat N) :
    Continuous (stepD A f f' U H) := by
  have c1 := continuous_sigmoid.comp (continuous_gain A U)
  exact (continuous_const.add (c1.mul ((h.cont_der hM hU H).sub continuous_const))).add
    (((c1.mul (continuous_const.sub c1)).mul (continuous_gain A H)).mul ((h.cont_mul hM hU).sub continuous_const))

theorem hasDerivAt_stepV (h : Smooth f f' M) (A : Mat N) {U H : Mat N} {t : ℝ} (ht : U + t • H ∈ Dom N) (g : SUN N) :
    HasDerivAt (fun u : ℝ => stepV A f (U + u • H) g) (stepD A f f' (U + t • H) H g) t := by
  have e : ∀ u : ℝ, (U + u • H) * (g : Mat N) = U * (g : Mat N) + u • (H * (g : Mat N)) := fun u => by rw [add_mul, smul_mul_assoc]
  have h1 := h.line ht
  have h2 := h.line (U := U * (g : Mat N)) (H := H * (g : Mat N)) (t := t) (by rw [← e]; exact mul_mem_dom ht g)
  rw [← e] at h2
  have h3 : HasDerivAt (fun u : ℝ => gain A (U + u • H) g) (gain A H g) t := by
    simp only [gain_line]
    simpa using ((hasDerivAt_id t).mul_const (gain A H g)).const_add (gain A U g)
  have h4 := (hasDerivAt_sigmoid (gain A (U + t • H) g)).comp t h3
  have h5 := h1.add (h4.mul (h2.sub h1))
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  · unfold stepD
    simp only [Function.comp, Pi.sub_apply, ← e]; ring
  · show stepV A f (U + u • H) g = f (U + u • H) + sigmoid (gain A (U + u • H) g) * (f (U * (g : Mat N) + u • (H * (g : Mat N))) - f (U + u • H))
    rw [← e]; rfl

/-- The constant of one step. -/
def cW (A : Mat N) : ℝ := ‖A‖ * (1 + ‖A‖) * (Real.sqrt N + 2)

theorem cW_nonneg (A : Mat N) : 0 ≤ cW A := by unfold cW; positivity

theorem abs_mix_le {p a b B : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) : |a + p * (b - a)| ≤ B := by
  have e : a + p * (b - a) = (1 - p) * a + p * b := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - p), mul_le_mul_of_nonneg_left hb h0]

theorem abs_stepD_le (h : Smooth f f' M) (hM : 0 ≤ M) (A : Mat N) {U : Mat N} (hU : U ∈ Dom N) (H : Mat N) (g : SUN N) :
    |stepD A f f' U H g| ≤ M * (1 + cW A * ‖(g : Mat N) - 1‖ ^ 2) * ‖H‖ := by
  set r := ‖(g : Mat N) - 1‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hA := norm_nonneg A
  have hH := norm_nonneg H
  have hq := Real.sqrt_nonneg (N : ℝ)
  have b1 := abs_mix_le (sigmoid_pos (gain A U g)).le (sigmoid_lt_one (gain A U g)).le (h.bd U hU H)
    (by have := h.bd _ (mul_mem_dom hU g) (H * (g : Mat N)); rwa [norm_mul_unitary] at this)
  have b2 : |sigmoid (gain A U g) * (1 - sigmoid (gain A U g)) * gain A H g * (f (U * (g : Mat N)) - f U)| ≤
      1 / 4 * (‖A‖ * ‖H‖ * r) * (M * (Real.sqrt N + 2) * r) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sg_quarter _).1]
    exact mul_le_mul (mul_le_mul (sg_quarter _).2 (abs_gain_le A H g) (abs_nonneg _) (by norm_num)) (h.step_le hM hU g)
      (abs_nonneg _) (by positivity)
  unfold stepD
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have h3 : 0 ≤ M * ‖H‖ * r ^ 2 * (Real.sqrt N + 2) * ‖A‖ := by positivity
  have h4 : 0 ≤ M * ‖H‖ * r ^ 2 * (Real.sqrt N + 2) * ‖A‖ * ‖A‖ := by positivity
  unfold cW
  nlinarith

theorem abs_add3_le {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) : |x + y + z| ≤ a + b + c :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)

theorem abs_mul_le_mul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The arithmetic of `abs_stepD_sub_le`. -/
theorem stepD_arith {M u v q r w : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : 0 ≤ w) :
    M * u * v + 1 / 4 * (w * u * r) * (M * q * r * v) +
      (1 / 4 * (w * u * r) * (M * q * r) + 1 / 4 * (M * q * r * u)) * (w * v * r) ≤ M * (1 + w * (1 + w) * q * r ^ 2) * u * v := by
  have hr3 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr hr1 (by norm_num)
  have hK0 : 0 ≤ M * u * v * q := by positivity
  have c1 : 0 ≤ M * u * v * q * w * r ^ 2 := by positivity
  have c2 : 0 ≤ M * u * v * q * (w * w) * r ^ 2 := by positivity
  have c3 : M * u * v * q * (w * w) * r ^ 3 ≤ M * u * v * q * (w * w) * r ^ 2 := mul_le_mul_of_nonneg_left hr3 (by positivity)
  nlinarith

theorem abs_stepD_sub_le (h : Smooth f f' M) (hM : 0 ≤ M) (A : Mat N) {U V : Mat N} (hU : U ∈ Dom N) (hV : V ∈ Dom N) (H : Mat N)
    (g : SUN N) (hg : ‖(g : Mat N) - 1‖ ≤ 1) :
    |stepD A f f' U H g - stepD A f f' V H g| ≤ M * (1 + cW A * ‖(g : Mat N) - 1‖ ^ 2) * ‖U - V‖ * ‖H‖ := by
  have hq : 0 ≤ Real.sqrt N + 2 := by positivity
  have hw : |gain A U g - gain A V g| ≤ ‖A‖ * ‖U - V‖ * ‖(g : Mat N) - 1‖ := by rw [gain_sub]; exact abs_gain_le A _ g
  have hpp : |sigmoid (gain A U g) - sigmoid (gain A V g)| ≤ 1 / 4 * (‖A‖ * ‖U - V‖ * ‖(g : Mat N) - 1‖) :=
    (sg_lip _ _).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hth := (sg_der_lip (gain A U g) (gain A V g)).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have a0 : |f' (U * (g : Mat N)) (H * (g : Mat N)) - f' (V * (g : Mat N)) (H * (g : Mat N))| ≤ M * ‖U - V‖ * ‖H‖ := by
    have := h.lip _ (mul_mem_dom hU g) _ (mul_mem_dom hV g) (H * (g : Mat N))
    rwa [norm_mul_unitary, ← sub_mul, norm_mul_unitary] at this
  have a1 := abs_mix_le (sigmoid_pos (gain A U g)).le (sigmoid_lt_one (gain A U g)).le (h.lip U hU V hV H) a0
  have a2 := abs_mul_le_mul hpp (h.der_step hM hV H g)
  have b1 := abs_mul_le_mul hth (h.step_le hM hU g)
  have hp' : |sigmoid (gain A V g) * (1 - sigmoid (gain A V g))| ≤ 1 / 4 := by
    rw [abs_of_nonneg (sg_quarter _).1]; exact (sg_quarter _).2
  have b2 := abs_mul_le_mul hp' (h.psi hM hV hU g)
  have b3 := abs_mul_le_mul ((abs_add_le _ _).trans (add_le_add b1 b2)) (abs_gain_le A H g)
  have key := (abs_add3_le a1 a2 b3).trans
    (stepD_arith hM (norm_nonneg (U - V)) (norm_nonneg H) hq (norm_nonneg ((g : Mat N) - 1)) hg (norm_nonneg A))
  refine le_of_eq_of_le (congrArg abs ?_) key
  unfold stepD; ring

/-- **One step keeps a function smooth**: the constant grows by the factor `1 + C s²` at most. -/
theorem walk_smooth (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (A : Mat N) (h : Smooth f f' M) (hM : 0 ≤ M) :
    Smooth (walk hN s A f) (fun U H => ∫ g, stepD A f f' U H g ∂stepM hN s) (M * (1 + cW A * s ^ 2)) where
  add U hU H K := by
    rw [← integral_add (integrable_cont _ (cont_stepD h hM A hU H)) (integrable_cont _ (cont_stepD h hM A hU K))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show stepD A f f' U (H + K) g = stepD A f f' U H g + stepD A f f' U K g
    have e : gain A (H + K) g = gain A H g + gain A K g := by unfold gain; rw [add_mul, (lin_tr A).add]
    unfold stepD
    rw [add_mul, h.add U hU, h.add _ (mul_mem_dom hU g), e]; ring
  smul U hU c H := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show stepD A f f' U (c • H) g = c * stepD A f f' U H g
    have e : gain A (c • H) g = c * gain A H g := by unfold gain; rw [smul_mul_assoc, (lin_tr A).smul]
    unfold stepD
    rw [smul_mul_assoc, h.smul U hU, h.smul _ (mul_mem_dom hU g), e]; ring
  der U hU H := by
    have hopen : {t : ℝ | U + t • H ∈ Dom N} ∈ nhds (0 : ℝ) := by
      have hc : Continuous fun t : ℝ => U + t • H := continuous_const.add (continuous_id.smul continuous_const)
      exact (isOpen_dom N).preimage hc |>.mem_nhds (by simpa using hU)
    have h0 : U + (0 : ℝ) • H ∈ Dom N := by simpa using hU
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stepM hN s) (𝕜 := ℝ) (x₀ := (0 : ℝ))
      (F := fun t g => stepV A f (U + t • H) g) (F' := fun t g => stepD A f f' (U + t • H) H g)
      (bound := fun _ => M * (1 + cW A * (2 * Real.sqrt N) ^ 2) * ‖H‖) hopen
      (Filter.eventually_of_mem hopen fun t ht => (cont_stepV h hM A ht).aestronglyMeasurable)
      (integrable_cont _ (cont_stepV h hM A h0)) (cont_stepD h hM A h0 H).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g t ht => by
        refine (abs_stepD_le h hM A ht H g).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (norm_nonneg _))
        have h2 : ‖(g : Mat N) - 1‖ ≤ 2 * Real.sqrt N := gd_le g 1
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (cW_nonneg A)
        linarith)
      (integrable_const _) (Filter.Eventually.of_forall fun g t ht => hasDerivAt_stepV h A ht g)).2
    simp only [zero_smul, add_zero] at h1
    exact h1
  bd U hU H := by
    refine stepM_abs_le hN hs (cont_stepD h hM A hU H) fun g hg => (abs_stepD_le h hM A hU H g).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) (cW_nonneg A)
    linarith
  lip U hU V hV H := by
    rw [← integral_sub (integrable_cont _ (cont_stepD h hM A hU H)) (integrable_cont _ (cont_stepD h hM A hV H))]
    refine stepM_abs_le hN hs ((cont_stepD h hM A hU H).sub (cont_stepD h hM A hV H)) fun g hg =>
      (abs_stepD_sub_le h hM A hU hV H g (hg.trans hs1)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (norm_nonneg _)) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) (cW_nonneg A)
    linarith

end walk

end RH.CurvatureGap

end
