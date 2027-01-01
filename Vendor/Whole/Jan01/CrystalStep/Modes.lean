import Vendor.Whole.Jan01.CrystalStep.Colours
import Vendor.Whole.Jan01.CrystalStep.GaussChain

/-!
# The Gaussian integral of the crystal with flux, colour by colour

For one colour the cost of two layers is to second order `Qc c x y = ∑_{i<j} |x_i − x_j + α_i y_j − α_j y_i|²`, `x`, `y` three complex numbers for each layer.

* **`modes`**: in the coordinates `mX`, `mY` it is the sum of three parts: a change of axes `g`, which only costs its difference, and two modes `p`, `q` with a pull towards zero, joined with strength `|S|`:
  `1` for two colours, `2` for the other two.
* `lg`: the coordinate of the change of axes, linear in the field.
* **`colour_int`**: so the integral of one colour over `n` steps forward and back is a constant to the power `n`, over the square of `det circ n`, times one Gaussian integral.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory Real RH.TwistedTorus
open scoped ENNReal ComplexConjugate

abbrev T3 := Fin 3 → ℂ

/-- With a zero in front. -/
def ez (x : T3) : Fin 4 → ℂ := Fin.cons 0 x

/-- The cost of two layers, one colour. -/
def Qc (c : Fin 4) (x y : T3) : ℝ := ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), ‖ez x i - ez x j + al i c * ez y j - al j c * ez y i‖ ^ 2

/-- The strength of the join: `|S|`. -/
def sS : Fin 4 → ℝ := ![1, 1, 2, 2]
/-- The sizes of the two modes. -/
def nA : Fin 4 → ℝ := ![2, 2, 2, 2]
def nB : Fin 4 → ℝ := ![5 / 2, 5 / 2, 2, 2]

/-- A layer of the first kind in the three coordinates. -/
def mXf (c : Fin 4) (z : T3) : T3 :=
  (![![-2 * z 0, om ^ 2 * (om * z 1) - z 0 - om ^ 2 / 2 * z 1 + (1 - om ^ 2) * z 2, om * z 1 - z 0 - om ^ 2 / 2 * z 1 + (1 - om) * z 2],
    ![om * (om * z 1) - z 1 + (1 - om) * z 2, om ^ 2 * (z 0 + om ^ 2 / 2 * z 1) - z 1 + (1 - om ^ 2) * z 2, om ^ 2 * (-z 0 + om ^ 2 / 2 * z 1) - z 1 + (1 - om ^ 2) * z 2],
    ![-(om * z 1) + z 0 + (1 - om) * z 2, om * z 1 + z 0 + (1 - om) * z 2, 2 * z 0],
    ![-(om ^ 2 * z 1) + z 0 + (1 - om ^ 2) * z 2, 2 * z 0, om ^ 2 * z 1 + z 0 + (1 - om ^ 2) * z 2]] : Fin 4 → T3) c

/-- A layer of the second kind. -/
def mYf (c : Fin 4) (z : T3) : T3 :=
  (![![-2 * z 0, om ^ 2 * (om * z 1 - z 0 - om ^ 2 / 2 * z 1) + (1 - om ^ 2) * z 2, om * (z 1 - z 0 - om ^ 2 / 2 * z 1) + (1 - om) * z 2],
    ![om ^ 2 * (om * z 1 - z 1) + (1 - om) * z 2, (z 0 + om ^ 2 / 2 * z 1 - z 1) + (1 - om ^ 2) * z 2, (-z 0 + om ^ 2 / 2 * z 1 - z 1) + (1 - om ^ 2) * z 2],
    ![om ^ 2 * (z 1 - z 0) + (1 - om) * z 2, om ^ 2 * (-z 1 - z 0) + (1 - om) * z 2, om * (-2 * z 0)],
    ![om * (z 1 - z 0) + (1 - om ^ 2) * z 2, om ^ 2 * (-2 * z 0), om * (-z 1 - z 0) + (1 - om ^ 2) * z 2]] : Fin 4 → T3) c

def mX (c : Fin 4) : T3 →ₗ[ℝ] T3 where
  toFun := mXf c
  map_add' x y := by
    funext k; fin_cases c <;> fin_cases k <;> simp only [mXf, Pi.add_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  map_smul' r x := by
    funext k; fin_cases c <;> fin_cases k <;> simp only [mXf, Pi.smul_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, RingHom.id_apply, Complex.real_smul] <;> ring

def mY (c : Fin 4) : T3 →ₗ[ℝ] T3 where
  toFun := mYf c
  map_add' x y := by
    funext k; fin_cases c <;> fin_cases k <;> simp only [mYf, Pi.add_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  map_smul' r x := by
    funext k; fin_cases c <;> fin_cases k <;> simp only [mYf, Pi.smul_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, RingHom.id_apply, Complex.real_smul] <;> ring

theorem nsc (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem nsc' (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by rw [← nsc]; push_cast; rfl
theorem rec2 (z w : ℂ) : (((conj z * w).re : ℝ) : ℂ) = (conj z * w + z * conj w) / 2 := by
  have := Complex.add_conj (conj z * w)
  rw [map_mul, Complex.conj_conj] at this
  rw [this]; push_cast; ring

theorem Qc_six (c : Fin 4) (x y : T3) : Qc c x y = ‖x 0 - y 0‖ ^ 2 + ‖x 1 - y 1‖ ^ 2 + ‖x 2 - y 2‖ ^ 2 + ‖x 0 - x 1 + al 1 c * y 1 - al 2 c * y 0‖ ^ 2 + ‖x 0 - x 2 + al 1 c * y 2 - al 3 c * y 0‖ ^ 2 +
    ‖x 1 - x 2 + al 2 c * y 2 - al 3 c * y 1‖ ^ 2 := by
  have a0 : al 0 c = 1 := by fin_cases c <;> rfl
  have e0 : ∀ x : T3, ez x 0 = 0 := fun _ => rfl
  have e1 : ∀ x : T3, ez x 1 = x 0 := fun _ => rfl
  have e2 : ∀ x : T3, ez x 2 = x 1 := fun _ => rfl
  have e3 : ∀ x : T3, ez x 3 = x 2 := fun _ => rfl
  have n : ∀ a b : ℂ, ‖0 - a + 1 * b - 0‖ ^ 2 = ‖a - b‖ ^ 2 := fun a b => by rw [← norm_neg]; congr 2; ring
  unfold Qc
  simp only [Finset.sum_filter, Fin.sum_univ_four, Fin.isValue, lt_irrefl, if_false, show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 2 by decide,
    show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide, show ¬ (1 : Fin 4) < 0 by decide, show ¬ (2 : Fin 4) < 0 by decide, show ¬ (3 : Fin 4) < 0 by decide, show ¬ (2 : Fin 4) < 1 by decide,
    show ¬ (3 : Fin 4) < 1 by decide, show ¬ (3 : Fin 4) < 2 by decide, if_true, e0, e1, e2, e3, a0, mul_zero, n]
  ring

/-- **The cost of two layers in its modes.** -/
theorem modes (c : Fin 4) (z u : T3) : Qc c (mX c z) (mY c u) = (16 - sS c ^ 2) * ‖z 2 - u 2‖ ^ 2 +
    nA c * (4 * ‖z 0‖ ^ 2 + 4 * ‖u 0‖ ^ 2 - 2 * sS c * (conj (z 0) * u 0).re) + nB c * (4 * ‖z 1‖ ^ 2 + 4 * ‖u 1‖ ^ 2 - 2 * sS c * (conj (z 1) * u 1).re) := by
  have hs := om_sum
  have hc := om_conj
  have h : ((Qc c (mX c z) (mY c u) : ℝ) : ℂ) = (((16 - sS c ^ 2) * ‖z 2 - u 2‖ ^ 2 +
      nA c * (4 * ‖z 0‖ ^ 2 + 4 * ‖u 0‖ ^ 2 - 2 * sS c * (conj (z 0) * u 0).re) + nB c * (4 * ‖z 1‖ ^ 2 + 4 * ‖u 1‖ ^ 2 - 2 * sS c * (conj (z 1) * u 1).re) : ℝ) : ℂ) := by
    rw [Qc_six]
    have hX : mX c z = mXf c z := rfl
    have hY : mY c u = mYf c u := rfl
    rw [hX, hY]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, nsc', rec2]
    generalize hz0 : conj (z 0) = a0
    generalize hz1 : conj (z 1) = a1
    generalize hz2 : conj (z 2) = a2
    generalize hu0 : conj (u 0) = b0
    generalize hu1 : conj (u 1) = b1
    generalize hu2 : conj (u 2) = b2
    fin_cases c <;>
      simp only [mXf, mYf, al, sS, nA, nB, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, map_add, map_sub, map_mul, map_neg, map_pow, map_div₀, map_one, map_ofNat, hc, hz0, hz1, hz2, hu0, hu1, hu2] <;>
      push_cast <;> grind
  exact_mod_cast h

/-- The coordinate of the change of axes. -/
def lg (c : Fin 4) (x : T3) : ℂ := -(∑ j, (4 * conj (al j.succ c) - (![1, om, om, om ^ 2] : Fin 4 → ℂ) c * (![1, 1, -2, -2] : Fin 4 → ℂ) c) * x j) / (16 - (sS c : ℂ) ^ 2)

theorem lg_mX (c : Fin 4) (z : T3) : lg c (mX c z) = z 2 := by
  have hs := om_sum
  have hc := om_conj
  have hX : mX c z = mXf c z := rfl
  have n1 : (16 : ℂ) - 1 ^ 2 ≠ 0 := by norm_num
  have n2 : (16 : ℂ) - 2 ^ 2 ≠ 0 := by norm_num
  rw [hX]; unfold lg
  rw [Fin.sum_univ_three]
  fin_cases c <;>
    simp only [mXf, al, sS, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, map_pow, map_one, hc, Complex.ofReal_one, Complex.ofReal_ofNat] <;>
    (rw [div_eq_iff (by first | exact n1 | exact n2)]; grind)

/-- A change of axes is the third coordinate. -/
theorem mX_shift (c : Fin 4) (z : T3) (g : ℂ) : (fun j : Fin 3 => mX c z j + (1 - al j.succ c) * g) = mX c (z + Pi.single 2 g) := by
  have h1 : mX c (Pi.single 2 g) = fun j : Fin 3 => (1 - al j.succ c) * g := by
    show mXf c _ = _
    funext j
    fin_cases c <;> fin_cases j <;> simp [mXf, al]
  rw [map_add, h1]; rfl

theorem sS_mem (c : Fin 4) : 0 < sS c ∧ sS c < 4 := by fin_cases c <;> norm_num [sS]
theorem nA_pos (c : Fin 4) : 0 < nA c := by fin_cases c <;> norm_num [nA]
theorem nB_pos (c : Fin 4) : 0 < nB c := by fin_cases c <;> norm_num [nB]
theorem kp_pos (c : Fin 4) : 0 < 16 - sS c ^ 2 := by have := sS_mem c; nlinarith [this.1, this.2]

theorem re_self (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A layer and the next of no cost have the same coordinates, all zero but the axes. -/
theorem Qc_zero_left {c : Fin 4} {u : T3} (h : Qc c 0 (mY c u) = 0) : u = 0 := by
  have h1 := modes c 0 u
  rw [map_zero, h] at h1
  have a1 := kp_pos c
  have a2 := nA_pos c
  have a3 := nB_pos c
  simp only [Pi.zero_apply, zero_sub, norm_neg, norm_zero, map_zero, zero_mul, Complex.zero_re] at h1
  have b1 : ‖u 2‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 2‖]
  have b2 : ‖u 0‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 0‖]
  have b3 : ‖u 1‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 1‖]
  funext k
  fin_cases k
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b2)
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b3)
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b1)

theorem Qc_zero_right {c : Fin 4} {u : T3} (h : Qc c (mX c u) 0 = 0) : u = 0 := by
  have h1 := modes c u 0
  rw [map_zero, h] at h1
  have a1 := kp_pos c
  have a2 := nA_pos c
  have a3 := nB_pos c
  simp only [Pi.zero_apply, sub_zero, norm_zero, mul_zero, Complex.zero_re] at h1
  have b1 : ‖u 2‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 2‖]
  have b2 : ‖u 0‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 0‖]
  have b3 : ‖u 1‖ ^ 2 = 0 := by nlinarith [mul_nonneg a1.le (sq_nonneg ‖u 2‖), mul_nonneg a2.le (sq_nonneg ‖u 0‖), mul_nonneg a3.le (sq_nonneg ‖u 1‖), sq_nonneg ‖u 1‖]
  funext k
  fin_cases k
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b2)
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b3)
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b1)

theorem Qc_zero (c : Fin 4) : Qc c 0 0 = 0 := by rw [Qc_six]; simp

theorem mX_inj (c : Fin 4) : Function.Injective (mX c) := (injective_iff_map_eq_zero _).2 fun z h => Qc_zero_right (by rw [h]; exact Qc_zero c)
theorem mY_inj (c : Fin 4) : Function.Injective (mY c) := (injective_iff_map_eq_zero _).2 fun z h => Qc_zero_left (by rw [h]; exact Qc_zero c)

def mXe (c : Fin 4) : T3 ≃L[ℝ] T3 := (LinearEquiv.ofInjectiveEndo (mX c) (mX_inj c)).toContinuousLinearEquiv
def mYe (c : Fin 4) : T3 ≃L[ℝ] T3 := (LinearEquiv.ofInjectiveEndo (mY c) (mY_inj c)).toContinuousLinearEquiv
theorem mXe_apply (c : Fin 4) (z : T3) : mXe c z = mX c z := rfl
theorem mYe_apply (c : Fin 4) (z : T3) : mYe c z = mY c z := rfl

/-! ## The whole chain -/

variable {m : ℕ}

/-- The layers of the first kind after one step: the next one, and after the last the first in other axes. -/
def nxt (c : Fin 4) (γ : ℂ) (X : Fin (m + 1) → T3) : Fin (m + 1) → T3 := Fin.snoc (Fin.tail X) fun j => X 0 j + (1 - al j.succ c) * γ

/-- The quadratic form of one colour: the costs, and the change of axes fixed at the first layer. -/
def qC (c : Fin 4) (γ : ℂ) (W : Fin (m + 1) ⊕ Fin (m + 1) → T3) : ℝ :=
  3 * ∑ t, (Qc c (W (Sum.inl t)) (W (Sum.inr t)) + Qc c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t))) + 1 / 2 * ‖lg c (W (Sum.inl 0))‖ ^ 2

theorem snoc_rot {A : Type} (f : Fin (m + 1) → A) : (Fin.snoc (Fin.tail f) (f 0) : Fin (m + 1) → A) = fun t => f (finRotate (m + 1) t) := by
  funext t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last, finRotate_last]
  · rw [Fin.snoc_castSucc, finRotate_succ_apply, Fin.coeSucc_eq_succ]; rfl

theorem nxt_modes (c : Fin 4) (γ : ℂ) (Z : Fin (m + 1) → T3) (t : Fin (m + 1)) :
    nxt c γ (fun t => mX c (Z t)) t = mX c ((Fin.snoc (Fin.tail Z) (Z 0 + Pi.single 2 γ) : Fin (m + 1) → T3) t) := by
  unfold nxt
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last, Fin.snoc_last, mX_shift]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-- The three factors. -/
def fk (c : Fin 4) (γ : ℂ) : Fin 3 → (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) → ℝ≥0∞ :=
  ![fun w => ENNReal.ofReal (exp (-(3 * nA c * cf2 (m + 1) (sS c) w))), fun w => ENNReal.ofReal (exp (-(3 * nB c * cf2 (m + 1) (sS c) w))),
    fun w => ENNReal.ofReal (exp (-(1 / 2 * ‖w (Sum.inl 0)‖ ^ 2))) * ∏ t : Fin (m + 1), (fe (3 * (16 - sS c ^ 2)) (w (Sum.inl t) - w (Sum.inr t)) *
      fe (3 * (16 - sS c ^ 2)) (nsn γ (fun i => w (Sum.inl i)) t - w (Sum.inr t)))]

theorem cf2_eq (n : ℕ) (s : ℝ) (w : Fin n ⊕ Fin n → ℂ) : cf2 n s w = ∑ t, ((4 * ‖w (Sum.inl t)‖ ^ 2 + 4 * ‖w (Sum.inr t)‖ ^ 2 - 2 * s * (conj (w (Sum.inl t)) * w (Sum.inr t)).re) +
    (4 * ‖w (Sum.inl (finRotate n t))‖ ^ 2 + 4 * ‖w (Sum.inr t)‖ ^ 2 - 2 * s * (conj (w (Sum.inl (finRotate n t))) * w (Sum.inr t)).re)) := by
  unfold cf2 rf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **In the modes the chain of one colour is a product of three.** -/
theorem qC_modes (c : Fin 4) (γ : ℂ) (Z : Fin (m + 1) ⊕ Fin (m + 1) → T3) :
    ENNReal.ofReal (exp (-qC c γ (fun b => (Sum.elim (fun _ => mXe c) (fun _ => mYe c) b : T3 ≃L[ℝ] T3) (Z b)))) = ∏ k, fk c γ k fun b => Z b k := by
  have key : qC c γ (fun b => (Sum.elim (fun _ => mXe c) (fun _ => mYe c) b : T3 ≃L[ℝ] T3) (Z b)) =
      3 * nA c * cf2 (m + 1) (sS c) (fun b => Z b 0) + 3 * nB c * cf2 (m + 1) (sS c) (fun b => Z b 1) +
        (1 / 2 * ‖Z (Sum.inl 0) 2‖ ^ 2 + ∑ t : Fin (m + 1), (3 * (16 - sS c ^ 2) * ‖Z (Sum.inl t) 2 - Z (Sum.inr t) 2‖ ^ 2 +
          3 * (16 - sS c ^ 2) * ‖(Fin.snoc (Fin.tail fun i => Z (Sum.inl i) 2) (Z (Sum.inl 0) 2 + γ) : Fin (m + 1) → ℂ) t - Z (Sum.inr t) 2‖ ^ 2)) := by
    unfold qC
    show 3 * ∑ t, (Qc c (mX c (Z (Sum.inl t))) (mY c (Z (Sum.inr t))) + Qc c (nxt c γ (fun t => mX c (Z (Sum.inl t))) t) (mY c (Z (Sum.inr t)))) + 1 / 2 * ‖lg c (mX c (Z (Sum.inl 0)))‖ ^ 2 = _
    rw [lg_mX]
    have hn := nxt_modes c γ fun t => Z (Sum.inl t)
    simp only [hn, modes]
    set N : Fin (m + 1) → T3 := Fin.snoc (Fin.tail fun t => Z (Sum.inl t)) (Z (Sum.inl 0) + Pi.single 2 γ) with hN
    have n0 : ∀ t, N t 0 = Z (Sum.inl (finRotate (m + 1) t)) 0 := fun t => by
      have h1 := congrFun (snoc_rot fun t => Z (Sum.inl t) 0) t
      rw [← h1, hN]
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, Fin.snoc_last]; simp
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have n1 : ∀ t, N t 1 = Z (Sum.inl (finRotate (m + 1) t)) 1 := fun t => by
      have h1 := congrFun (snoc_rot fun t => Z (Sum.inl t) 1) t
      rw [← h1, hN]
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, Fin.snoc_last]; simp
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have n2 : ∀ t, N t 2 = (Fin.snoc (Fin.tail fun i => Z (Sum.inl i) 2) (Z (Sum.inl 0) 2 + γ) : Fin (m + 1) → ℂ) t := fun t => by
      rw [hN]
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, Fin.snoc_last]; simp
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    simp only [n0, n1, n2, cf2_eq, Finset.mul_sum]
    rw [add_comm (1 / 2 * _) (∑ t : Fin (m + 1), _), ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [key, Fin.prod_univ_three]
  show _ = ENNReal.ofReal (exp (-(3 * nA c * cf2 (m + 1) (sS c) fun b => Z b 0))) * ENNReal.ofReal (exp (-(3 * nB c * cf2 (m + 1) (sS c) fun b => Z b 1))) *
    (ENNReal.ofReal (exp (-(1 / 2 * ‖Z (Sum.inl 0) 2‖ ^ 2))) * ∏ t : Fin (m + 1), (fe (3 * (16 - sS c ^ 2)) (Z (Sum.inl t) 2 - Z (Sum.inr t) 2) *
      fe (3 * (16 - sS c ^ 2)) ((Fin.snoc (Fin.tail fun i => Z (Sum.inl i) 2) (Z (Sum.inl 0) 2 + γ) : Fin (m + 1) → ℂ) t - Z (Sum.inr t) 2)))
  simp only [fe]
  have hp : ∀ a b : ℝ, ENNReal.ofReal (exp a) * ENNReal.ofReal (exp b) = ENNReal.ofReal (exp (a + b)) := fun a b => by rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  simp only [hp]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, hp, hp]
  congr 2
  rw [neg_add, neg_add, neg_add, ← Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

theorem measurable_snoc {A : Type} [MeasurableSpace A] {m : ℕ} {Y : Type} [MeasurableSpace Y] {f : Y → Fin m → A} {g : Y → A} (hf : Measurable f) (hg : Measurable g) (t : Fin (m + 1)) :
    Measurable fun y => (Fin.snoc (f y) (g y) : Fin (m + 1) → A) t := by
  refine Fin.lastCases ?_ (fun i => ?_) t
  · simp only [Fin.snoc_last]; exact hg
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hf

theorem measurable_fk (c : Fin 4) (γ : ℂ) (k : Fin 3) : Measurable (fk (m := m) c γ k) := by
  have hc : Continuous (cf2 (m + 1) (sS c)) := by unfold cf2 rf; fun_prop
  have h1 := hc.measurable
  have h2 := measurable_fe (3 * (16 - sS c ^ 2))
  fin_cases k
  · show Measurable fun w => ENNReal.ofReal (exp (-(3 * nA c * cf2 (m + 1) (sS c) w))); fun_prop
  · show Measurable fun w => ENNReal.ofReal (exp (-(3 * nB c * cf2 (m + 1) (sS c) w))); fun_prop
  · refine Measurable.mul (by fun_prop) (Finset.measurable_fun_prod _ fun t _ => ?_)
    refine (h2.comp (by fun_prop)).mul (h2.comp (Measurable.sub ?_ (by fun_prop)))
    exact measurable_snoc (f := fun w : Fin (m + 1) ⊕ Fin (m + 1) → ℂ => Fin.tail fun i => w (Sum.inl i)) (by unfold Fin.tail; fun_prop) (by fun_prop) t

theorem continuous_Qc (c : Fin 4) : Continuous fun p : T3 × T3 => Qc c p.1 p.2 := by simp only [Qc_six]; fun_prop

/-- The constant of one step forward and back, for one colour. -/
def kC (c : Fin 4) : ℝ≥0∞ := (vc (mXe c) * vc (mYe c)) * (ENNReal.ofReal (rK (3 * nA c) (sS c)) * ENNReal.ofReal (rK (3 * nB c) (sS c)) * oK (3 * (16 - sS c ^ 2)) ^ 2)

attribute [local irreducible] Qc nxt lg in
theorem continuous_qC (c : Fin 4) : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => qC c p.1 p.2 := by
  have hQ : Continuous fun p : T3 × T3 => Qc c p.1 p.2 := by
    exact continuous_Qc c
  have hl : Continuous (lg c) := by unfold lg; fun_prop
  have hn : ∀ t, Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => nxt c p.1 (fun t => p.2 (Sum.inl t)) t := fun t => by
    unfold nxt
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; unfold Fin.tail; fun_prop
  have hW : ∀ b, Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => p.2 b := fun b => (continuous_apply b).comp continuous_snd
  have h1 : ∀ t, Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => Qc c (p.2 (Sum.inl t)) (p.2 (Sum.inr t)) := fun t => by
    have h0 : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => (p.2 (Sum.inl t), p.2 (Sum.inr t)) := (hW _).prodMk (hW _)
    exact hQ.comp h0
  have h2 : ∀ t, Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => Qc c (nxt c p.1 (fun t => p.2 (Sum.inl t)) t) (p.2 (Sum.inr t)) := fun t => by
    have h0 : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => (nxt c p.1 (fun t => p.2 (Sum.inl t)) t, p.2 (Sum.inr t)) := (hn t).prodMk (hW _)
    exact hQ.comp h0
  have h3 : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => lg c (p.2 (Sum.inl 0)) := hl.comp (hW _)
  have h4 : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => ∑ t, (Qc c (p.2 (Sum.inl t)) (p.2 (Sum.inr t)) + Qc c (nxt c p.1 (fun t => p.2 (Sum.inl t)) t) (p.2 (Sum.inr t))) :=
    continuous_finsetSum _ fun t _ => (h1 t).add (h2 t)
  have h5 : Continuous fun p : ℂ × (Fin (m + 1) ⊕ Fin (m + 1) → T3) => ‖lg c (p.2 (Sum.inl 0))‖ ^ 2 := h3.norm.pow 2
  unfold qC
  exact (continuous_const.mul h4).add (continuous_const.mul h5)

/-- **The Gaussian integral of one colour over `m + 1` steps forward and back.** -/
theorem colour_int (c : Fin 4) : (∫⁻ γ : ℂ, ∫⁻ W : Fin (m + 1) ⊕ Fin (m + 1) → T3, ENNReal.ofReal (exp (-qC c γ W))) * (vc (mXe c) * vc (mYe c)) ^ (m + 1) =
    (ENNReal.ofReal (rK (3 * nA c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) * ENNReal.ofReal (rK (3 * nB c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det)) *
      ((oK (3 * (16 - sS c ^ 2)) ^ 2) ^ (m + 1) * ∫⁻ z : ℂ, ENNReal.ofReal (exp (-(1 / 2 * ‖z‖ ^ 2)))) := by
  obtain ⟨hs0, hs4⟩ := sS_mem c
  have hq := continuous_qC (m := m) c
  have h1 : ∀ γ : ℂ, (∏ b : Fin (m + 1) ⊕ Fin (m + 1), vc ((Sum.elim (fun _ => mXe c) (fun _ => mYe c) b : T3 ≃L[ℝ] T3))) * ∫⁻ W : Fin (m + 1) ⊕ Fin (m + 1) → T3, ENNReal.ofReal (exp (-qC c γ W)) =
      ENNReal.ofReal (rK (3 * nA c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) * ENNReal.ofReal (rK (3 * nB c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) *
        ∫⁻ w, fk c γ 2 w := fun γ => by
    have hm : Measurable fun W : Fin (m + 1) ⊕ Fin (m + 1) → T3 => ENNReal.ofReal (exp (-qC c γ W)) := by
      have := (hq.comp (Continuous.prodMk_right γ)).measurable
      exact ((Real.measurable_exp.comp this.neg)).ennreal_ofReal
    rw [← lin_pi _ hm]
    simp only [qC_modes]
    have h2 := swap_pi (B := Fin (m + 1) ⊕ Fin (m + 1)) (C := Fin 3) (G := fun V => ∏ k, fk c γ k (V k)) (Finset.measurable_fun_prod _ fun k _ => (measurable_fk c γ k).comp (measurable_pi_apply k))
    rw [h2, show (volume : Measure (Fin 3 → Fin (m + 1) ⊕ Fin (m + 1) → ℂ)) = Measure.pi fun _ => volume from rfl, lint_pi volume fun k => measurable_fk c γ k, Fin.prod_univ_three]
    congr 1
    have r1 := ring_int (n := m + 1) hs0 hs4 (show 0 < 3 * nA c by have := nA_pos c; positivity)
    have r2 := ring_int (n := m + 1) hs0 hs4 (show 0 < 3 * nB c by have := nB_pos c; positivity)
    exact congrArg₂ (· * ·) r1 r2
  have hprod : ∏ b : Fin (m + 1) ⊕ Fin (m + 1), vc ((Sum.elim (fun _ => mXe c) (fun _ => mYe c) b : T3 ≃L[ℝ] T3)) = (vc (mXe c) * vc (mYe c)) ^ (m + 1) := by
    rw [Fintype.prod_sum_type]; simp [mul_pow]
  rw [hprod] at h1
  have hv : (vc (mXe c) * vc (mYe c)) ^ (m + 1) ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (vc_ne _).2 (vc_ne _).2)
  rw [mul_comm, ← lintegral_const_mul' _ _ hv]
  simp only [h1]
  have hk : ENNReal.ofReal (rK (3 * nA c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) * ENNReal.ofReal (rK (3 * nB c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hk]
  congr 1
  exact open_int (3 * (16 - sS c ^ 2)) m (ψ := fun z => ENNReal.ofReal (exp (-(1 / 2 * ‖z‖ ^ 2)))) (by fun_prop)

end RH.CrystalStep
