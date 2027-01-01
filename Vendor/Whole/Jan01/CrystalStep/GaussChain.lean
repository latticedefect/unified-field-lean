import Vendor.Whole.Dec29.TwistedTorus.Gauss
import Vendor.Whole.Dec29.TwistedTorus.CircleDet
import Vendor.Whole.Dec29.TwistedTorus.Spec
import Vendor.Whole.Dec29.TwistedTorus.Quat
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Gaussian integrals on a closed chain of `2n` layers

* **`ring_int`**: `n` layers of one kind and `n` of the other, each joined to its two neighbours with strength `s < 4`: the integral is a constant to the power `n` over `det circ`, the determinant of the
  circle (`RH.TwistedTorus.circ`).
* **`open_int`**: with no pull towards zero, but the chain closed only up to a shift that is integrated over: a constant to the power `n`, and nothing else.
* `lin_pi`, `swap_pi`, `kap_split`: changes of variable on products.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory Real Matrix RH.TwistedTorus
open scoped ENNReal

/-! ## The closed chain -/

/-- The matrix of the closed chain. -/
def rM (n : ℕ) (s : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((8 : ℝ) • 1) (-(s • (1 + step ℝ n)ᵀ)) (-(s • (1 + step ℝ n))) ((8 : ℝ) • 1)

/-- Its quadratic form. -/
def rf (n : ℕ) (s : ℝ) (x : Fin n ⊕ Fin n → ℝ) : ℝ :=
  ∑ t, ((4 * x (Sum.inl t) ^ 2 + 4 * x (Sum.inr t) ^ 2 - 2 * s * (x (Sum.inl t) * x (Sum.inr t))) +
    (4 * x (Sum.inl (finRotate n t)) ^ 2 + 4 * x (Sum.inr t) ^ 2 - 2 * s * (x (Sum.inl (finRotate n t)) * x (Sum.inr t))))

theorem rot_sum (n : ℕ) (f : Fin n → ℝ) : ∑ t, f (finRotate n t) = ∑ t, f t := Equiv.sum_comp (finRotate n) f

theorem rf_eq (n : ℕ) (s : ℝ) (x : Fin n ⊕ Fin n → ℝ) : rf n s x = x ⬝ᵥ rM n s *ᵥ x := by
  set p : Fin n → ℝ := fun t => x (Sum.inl t) with hp
  set r : Fin n → ℝ := fun t => x (Sum.inr t) with hr
  have hx : x = Sum.elim p r := by funext k; rcases k with k | k <;> rfl
  have h1 : x ⬝ᵥ rM n s *ᵥ x = 8 * (p ⬝ᵥ p) + 8 * (r ⬝ᵥ r) - 2 * s * (r ⬝ᵥ (1 + step ℝ n) *ᵥ p) := by
    have h2 : p ⬝ᵥ (1 + step ℝ n)ᵀ *ᵥ r = r ⬝ᵥ (1 + step ℝ n) *ᵥ p := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hx]; unfold rM
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, neg_mulVec, neg_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_neg, dotProduct_neg, dotProduct_smul, dotProduct_smul, h2]
    simp only [smul_eq_mul]; ring
  have h3 : r ⬝ᵥ (1 + step ℝ n) *ᵥ p = ∑ t, r t * (p t + p (finRotate n t)) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [add_mulVec, one_mulVec, Pi.add_apply, step_mulVec]
  have h4 := rot_sum n fun t => 4 * p t ^ 2
  rw [h1, h3]
  unfold rf
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have e : ∀ t, (4 * x (Sum.inl t) ^ 2 + 4 * x (Sum.inr t) ^ 2 - 2 * s * (x (Sum.inl t) * x (Sum.inr t)) + (4 * x (Sum.inl (finRotate n t)) ^ 2 + 4 * x (Sum.inr t) ^ 2 - 2 * s * (x (Sum.inl (finRotate n t)) * x (Sum.inr t)))) =
      (8 * (p t * p t) + 8 * (r t * r t) - 2 * s * (r t * (p t + p (finRotate n t)))) + (4 * p (finRotate n t) ^ 2 - 4 * p t ^ 2) := fun t => by simp only [hp, hr]; ring
  simp only [e]
  have h5 : ∑ t, (4 * p (finRotate n t) ^ 2 - 4 * p t ^ 2) = 0 := by rw [Finset.sum_sub_distrib, h4, sub_self]
  rw [Finset.sum_add_distrib, h5, add_zero]

theorem rf_low (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (x : Fin n ⊕ Fin n → ℝ) : (8 - 2 * s) * ∑ k, x k ^ 2 ≤ rf n s x := by
  have h4 := rot_sum n fun t => x (Sum.inl t) ^ 2
  have h5 : (8 - 2 * s) * ∑ k, x k ^ 2 = ∑ t, ((4 - s) * x (Sum.inl t) ^ 2 + (4 - s) * x (Sum.inl (finRotate n t)) ^ 2 + (8 - 2 * s) * x (Sum.inr t) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h4, Fintype.sum_sum_type]; ring
  rw [h5]
  unfold rf
  refine Finset.sum_le_sum fun t _ => ?_
  nlinarith [mul_nonneg hs0 (sq_nonneg (x (Sum.inl t) - x (Sum.inr t))), mul_nonneg hs0 (sq_nonneg (x (Sum.inl (finRotate n t)) - x (Sum.inr t)))]

theorem rM_pos (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 4) : (rM n s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    unfold rM
    rw [fromBlocks_transpose, transpose_neg, transpose_neg, transpose_smul, transpose_smul, transpose_smul, transpose_transpose, transpose_one]
  · rw [star_trivial, ← rf_eq]
    refine lt_of_lt_of_le ?_ (rf_low n hs0 x)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    exact mul_pos (by linarith) (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by have h0 : x k ≠ 0 := hk; positivity⟩)

theorem det_rM (n : ℕ) {s : ℝ} (hs : s ≠ 0) : (rM n s).det = (s ^ 2) ^ n * (circ n (64 / s ^ 2 - 4)).det := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have h8 : Invertible ((8 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := ⟨(1 / 8 : ℝ) • 1, by rw [smul_mul_smul_comm, one_mul]; norm_num, by rw [smul_mul_smul_comm, one_mul]; norm_num⟩
  have hi : ⅟((8 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (1 / 8 : ℝ) • 1 := by
    refine invOf_eq_right_inv ?_; rw [smul_mul_smul_comm, one_mul]; norm_num
  have h1 := step_mul_transpose (R := ℝ) n
  unfold rM
  rw [det_fromBlocks₁₁, hi, det_smul, det_one, mul_one, Fintype.card_fin]
  have e : (8 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - -(s • (1 + step ℝ n)) * ((1 / 8 : ℝ) • 1) * -(s • (1 + step ℝ n)ᵀ) = (s ^ 2 / 8) • circ n (64 / s ^ 2 - 4) := by
    have h2 : (1 + step ℝ n) * (1 + step ℝ n)ᵀ = (2 : ℝ) • 1 + step ℝ n + (step ℝ n)ᵀ := by
      rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]; abel
    have h3 : -(s • (1 + step ℝ n)) * ((1 / 8 : ℝ) • 1) * -(s • (1 + step ℝ n)ᵀ) = (s ^ 2 / 8) • ((1 + step ℝ n) * (1 + step ℝ n)ᵀ) := by
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, neg_neg, smul_smul, smul_neg]
      congr 1; ring
    rw [h3, h2]
    unfold circ
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
    field_simp; ring
  rw [e, det_smul, Fintype.card_fin, ← mul_assoc, ← mul_pow]
  congr 2; ring

/-- The integral of the closed chain, over the reals. -/
theorem ring_real {n : ℕ} {s N : ℝ} (hs0 : 0 < s) (hs : s < 4) (hN : 0 < N) :
    ∫ x : Fin n ⊕ Fin n → ℝ, exp (-(N * rf n s x)) = √(2 * π) ^ (2 * n) / √((2 * N * s) ^ (2 * n) * (circ n (64 / s ^ 2 - 4)).det) := by
  have hp : ((2 * N) • rM n s).PosDef := (rM_pos n hs0.le hs).smul (by positivity)
  have h := gauss_form hp
  have e : ∀ x : Fin n ⊕ Fin n → ℝ, 1 / 2 * (x ⬝ᵥ ((2 * N) • rM n s) *ᵥ x) = N * rf n s x := fun x => by rw [smul_mulVec, dotProduct_smul, ← rf_eq, smul_eq_mul]; ring
  simp only [e] at h
  rw [h, det_smul, det_rM n hs0.ne', Fintype.card_sum, Fintype.card_fin, ← two_mul]
  congr 2
  rw [mul_pow (2 * N) s, pow_mul s, mul_assoc]

theorem circ_pos {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : 0 < (circ n (64 / s ^ 2 - 4)).det := by
  have h1 := (rM_pos n hs0.le hs).det_pos
  rw [det_rM n hs0.ne'] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

/-- The quadratic form on complex numbers. -/
def cf2 (n : ℕ) (s : ℝ) (w : Fin n ⊕ Fin n → ℂ) : ℝ := rf n s (fun k => (w k).re) + rf n s (fun k => (w k).im)

/-- A complex family as its real and imaginary parts. -/
theorem split_re_im {B : Type} [Fintype B] {f g : (B → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ w : B → ℂ, f (fun k => (w k).re) * g (fun k => (w k).im) = (∫⁻ x, f x) * ∫⁻ y, g y := by
  have h1 : MeasurePreserving (fun (w : B → ℂ) => (fun k => (w k).re, fun k => (w k).im)) volume ((volume : Measure (B → ℝ)).prod volume) := by
    have a1 : MeasurePreserving (fun (w : B → ℂ) k => Complex.measurableEquivRealProd (w k)) volume (volume : Measure (B → ℝ × ℝ)) :=
      measurePreserving_pi _ _ fun _ => Complex.volume_preserving_equiv_real_prod
    exact (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp a1
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable, ← h1.lintegral_comp (by fun_prop)]

/-- The constant of one pair of layers in a closed chain. -/
def rK (N s : ℝ) : ℝ := (2 * π / (2 * N * s)) ^ 2

theorem rK_pos {N s : ℝ} (hN : 0 < N) (hs : 0 < s) : 0 < rK N s := by unfold rK; positivity

/-- **The closed chain**: a constant to the power `n` over the determinant of the circle. -/
theorem ring_int {n : ℕ} {s N : ℝ} (hs0 : 0 < s) (hs : s < 4) (hN : 0 < N) :
    ∫⁻ w : Fin n ⊕ Fin n → ℂ, ENNReal.ofReal (exp (-(N * cf2 n s w))) = ENNReal.ofReal (rK N s ^ n / (circ n (64 / s ^ 2 - 4)).det) := by
  have hc : Continuous (rf n s) := by unfold rf; fun_prop
  have hm : Measurable fun x : Fin n ⊕ Fin n → ℝ => ENNReal.ofReal (exp (-(N * rf n s x))) := by have := hc.measurable; fun_prop
  have e : ∀ w : Fin n ⊕ Fin n → ℂ, ENNReal.ofReal (exp (-(N * cf2 n s w))) = ENNReal.ofReal (exp (-(N * rf n s fun k => (w k).re))) * ENNReal.ofReal (exp (-(N * rf n s fun k => (w k).im))) := fun w => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; unfold cf2; ring
  simp only [e]
  rw [split_re_im hm hm]
  have hpos := circ_pos (n := n) hs0 hs
  have hval := ring_real (n := n) hs0 hs hN
  have hi : Integrable fun x : Fin n ⊕ Fin n → ℝ => exp (-(N * rf n s x)) := by
    by_contra hcon
    rw [integral_undef hcon] at hval
    have : 0 < √(2 * π) ^ (2 * n) / √((2 * N * s) ^ (2 * n) * (circ n (64 / s ^ 2 - 4)).det) := by positivity
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (exp_pos _).le), hval, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_div_comm, mul_self_sqrt (by positivity), ← mul_pow, mul_self_sqrt (by positivity), rK, ← pow_mul, div_pow, div_div]

/-! ## The chain closed up to a shift -/

section opn

variable {h : ℂ → ℂ → ℝ≥0∞} (hh : Measurable fun p : ℂ × ℂ => h p.1 p.2) {M : ℝ≥0∞} (hM : ∀ x, ∫⁻ y, h x y = M)

/-- The factors along an open chain. -/
def oc (h : ℂ → ℂ → ℝ≥0∞) (m : ℕ) (x e : ℂ) (z : Fin m → ℂ) : ℝ≥0∞ := ∏ t : Fin (m + 1), h ((Fin.cons x z : Fin (m + 1) → ℂ) t) ((Fin.snoc z e : Fin (m + 1) → ℂ) t)

theorem oc_succ (m : ℕ) (x e : ℂ) (z : Fin (m + 1) → ℂ) : oc h (m + 1) x e z = h x (z 0) * oc h m (z 0) e (Fin.tail z) := by
  have hs : (Fin.snoc z e : Fin (m + 2) → ℂ) = Fin.cons (z 0) (Fin.snoc (Fin.tail z) e : Fin (m + 1) → ℂ) := by rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
  unfold oc
  rw [hs, Fin.prod_univ_succ (n := m + 1), Fin.cons_self_tail]
  simp only [Fin.cons_zero, Fin.cons_succ]

include hh in
theorem measurable_oc (m : ℕ) : Measurable fun p : ℂ × ℂ × (Fin m → ℂ) => oc h m p.1 p.2.1 p.2.2 := by
  unfold oc
  refine Finset.measurable_fun_prod _ fun t _ => ?_
  have h1 : Measurable fun p : ℂ × ℂ × (Fin m → ℂ) => (Fin.cons p.1 p.2.2 : Fin (m + 1) → ℂ) t := by
    refine Fin.cases ?_ (fun i => ?_) t
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun p : ℂ × ℂ × (Fin m → ℂ) => (Fin.snoc p.2.2 p.2.1 : Fin (m + 1) → ℂ) t := by
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [Fin.snoc_last]; exact measurable_fst.comp measurable_snd
    · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact hh.comp (h1.prodMk h2)

include hh hM in
/-- All the increments of an open chain integrate to the same number. -/
theorem open_chain (m : ℕ) (x : ℂ) : ∫⁻ e, ∫⁻ z : Fin m → ℂ, oc h m x e z = M ^ (m + 1) := by
  induction m generalizing x with
  | zero =>
    have h1 : ∀ e, ∫⁻ z : Fin 0 → ℂ, oc h 0 x e z = h x e := fun e => by
      rw [show (volume : Measure (Fin 0 → ℂ)) = Measure.pi fun _ => volume from rfl, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℂ)) default, lintegral_dirac]
      simp [oc, Fin.snoc]
    simp only [h1]; rw [hM, zero_add, pow_one]
  | succ m ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm
    have hv : ∀ e, ∫⁻ z : Fin (m + 1) → ℂ, oc h (m + 1) x e z = ∫⁻ y, h x y * ∫⁻ z : Fin m → ℂ, oc h m y e z := fun e => by
      have hm1 := measurable_oc hh (m + 1)
      rw [← hmp.lintegral_comp (f := fun z => oc h (m + 1) x e z) (hm1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))]
      have hp : ∀ p : ℂ × (Fin m → ℂ), oc h (m + 1) x e ((MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) 0).symm p) = h x p.1 * oc h m p.1 e p.2 := fun p => by
        have e1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm p : Fin (m + 1) → ℂ) = Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
        rw [e1, oc_succ, Fin.cons_zero, Fin.tail_cons]
      simp only [hp]
      have hm2 : Measurable fun p : ℂ × (Fin m → ℂ) => h x p.1 * oc h m p.1 e p.2 :=
        (hh.comp (measurable_const.prodMk measurable_fst)).mul ((measurable_oc hh m).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
      refine lintegral_congr fun y => ?_
      exact lintegral_const_mul (h x y) (show Measurable fun z => oc h m y e z from (measurable_oc hh m).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    simp only [hv]
    have hm3 : Measurable fun p : ℂ × ℂ => h x p.2 * ∫⁻ z : Fin m → ℂ, oc h m p.2 p.1 z :=
      (hh.comp (measurable_const.prodMk measurable_snd)).mul (Measurable.lintegral_prod_right' (f := fun q : (ℂ × ℂ) × (Fin m → ℂ) => oc h m q.1.2 q.1.1 q.2)
        ((measurable_oc hh m).comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    have h5 : ∀ y, ∫⁻ e, h x y * ∫⁻ z : Fin m → ℂ, oc h m y e z = h x y * M ^ (m + 1) := fun y => by
      rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun q : ℂ × (Fin m → ℂ) => oc h m y q.1 q.2) ((measurable_oc hh m).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))), ih]
    simp only [h5]
    rw [lintegral_mul_const _ (show Measurable fun y => h x y from hh.comp (measurable_const.prodMk measurable_id)), hM, ← pow_succ']

end opn

/-- One link of the open chain. -/
def fe (a : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(a * ‖z‖ ^ 2)))

theorem measurable_fe (a : ℝ) : Measurable (fe a) := by unfold fe; fun_prop

/-- Its integral. -/
def oK (a : ℝ) : ℝ≥0∞ := ∫⁻ z, fe a z

/-- Two kinds of places, one after the other. -/
theorem sum_split {B B' : Type} [Fintype B] [Fintype B'] {F : (B → ℂ) → (B' → ℂ) → ℝ≥0∞} (hF : Measurable fun p : (B → ℂ) × (B' → ℂ) => F p.1 p.2) :
    ∫⁻ w : B ⊕ B' → ℂ, F (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) = ∫⁻ g, ∫⁻ g', F g g' := by
  have h := (volume_measurePreserving_sumPiEquivProdPi fun _ : B ⊕ B' => ℂ).lintegral_comp hF
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable] at h
  exact h

/-- The first place, and the others. -/
theorem cons_split {m : ℕ} {F : (Fin (m + 1) → ℂ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ g, F g = ∫⁻ x, ∫⁻ z : Fin m → ℂ, F (Fin.cons x z) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm
  have h := hmp.lintegral_comp hF
  have e : ∀ p : ℂ × (Fin m → ℂ), ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm p : Fin (m + 1) → ℂ) = Fin.cons p.1 p.2 := fun p => Fin.insertNth_zero' p.1 p.2
  simp only [e] at h
  have hm : Measurable fun p : ℂ × (Fin m → ℂ) => F (Fin.cons p.1 p.2) := by
    have h1 := hF.comp hmp.measurable
    have h2 : (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm) = fun p : ℂ × (Fin m → ℂ) => F (Fin.cons p.1 p.2) := funext fun p => congrArg F (e p)
    rwa [h2] at h1
  rw [← h, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]

/-- Two neighbours of a layer of the second kind. -/
def hc2 (a : ℝ) (x y : ℂ) : ℝ≥0∞ := ∫⁻ u, fe a (x - u) * fe a (y - u)

theorem measurable_hc2 (a : ℝ) : Measurable fun p : ℂ × ℂ => hc2 a p.1 p.2 := by
  have hf := measurable_fe a
  exact Measurable.lintegral_prod_right' (f := fun q : (ℂ × ℂ) × ℂ => fe a (q.1.1 - q.2) * fe a (q.1.2 - q.2)) (by fun_prop)

theorem int_hc2 (a : ℝ) (x : ℂ) : ∫⁻ y, hc2 a x y = oK a ^ 2 := by
  have hf := measurable_fe a
  unfold hc2
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h1 : ∀ u, ∫⁻ y, fe a (x - u) * fe a (y - u) = fe a (x - u) * oK a := fun u => by
    rw [lintegral_const_mul _ (by fun_prop), oK, lintegral_sub_right_eq_self (fe a) u]
  simp only [h1]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self (fe a) x, oK, sq]

/-- The next layer, the last one shifted. -/
def nsn {m : ℕ} (γ : ℂ) (g : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ := Fin.snoc (Fin.tail g) (g 0 + γ)

theorem measurable_nsn {m : ℕ} (γ : ℂ) (t : Fin (m + 1)) : Measurable fun g : Fin (m + 1) → ℂ => nsn γ g t := by
  unfold nsn
  refine Fin.lastCases ?_ (fun i => ?_) t
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply _

attribute [local irreducible] hc2 nsn

theorem open_step (a : ℝ) (m : ℕ) {ψ : ℂ → ℝ≥0∞} (hψ : Measurable ψ) (γ : ℂ) :
    ∫⁻ w : Fin (m + 1) ⊕ Fin (m + 1) → ℂ, ψ (w (Sum.inl 0)) * ∏ t : Fin (m + 1), (fe a (w (Sum.inl t) - w (Sum.inr t)) * fe a (nsn γ (fun i => w (Sum.inl i)) t - w (Sum.inr t))) =
      ∫⁻ x, ∫⁻ z : Fin m → ℂ, ψ x * oc (hc2 a) m x (x + γ) z := by
  have hf := measurable_fe a
  have hh := measurable_hc2 a
  have hsn := measurable_nsn (m := m) γ
  have q0 : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => ψ (p.1 0) := by
    have h0 : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => p.1 0 := (measurable_pi_apply 0).comp measurable_fst
    exact hψ.comp h0
  have q1 : ∀ t, Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => fe a (p.1 t - p.2 t) := fun t => by
    have h0 : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => p.1 t - p.2 t := ((measurable_pi_apply t).comp measurable_fst).sub ((measurable_pi_apply t).comp measurable_snd)
    exact hf.comp h0
  have q2 : ∀ t, Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => fe a (nsn γ p.1 t - p.2 t) := fun t => by
    have h1 : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => nsn γ p.1 t := (hsn t).comp measurable_fst
    exact hf.comp (h1.sub ((measurable_pi_apply t).comp measurable_snd))
  have q3 : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => ∏ t : Fin (m + 1), (fe a (p.1 t - p.2 t) * fe a (nsn γ p.1 t - p.2 t)) :=
    Finset.measurable_fun_prod _ fun t _ => (q1 t).mul (q2 t)
  have hF : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) => ψ (p.1 0) * ∏ t : Fin (m + 1), (fe a (p.1 t - p.2 t) * fe a (nsn γ p.1 t - p.2 t)) := q0.mul q3
  have r0 : Measurable fun g : Fin (m + 1) → ℂ => ψ (g 0) := hψ.comp (measurable_pi_apply 0)
  have r1 : ∀ t, Measurable fun g : Fin (m + 1) → ℂ => hc2 a (g t) (nsn γ g t) := fun t => by
    have h0 : Measurable fun g : Fin (m + 1) → ℂ => (g t, nsn γ g t) := (measurable_pi_apply t).prodMk (hsn t)
    exact hh.comp h0
  have r2 : Measurable fun g : Fin (m + 1) → ℂ => ∏ t : Fin (m + 1), hc2 a (g t) (nsn γ g t) := Finset.measurable_fun_prod _ fun t _ => r1 t
  have hH : Measurable fun g : Fin (m + 1) → ℂ => ψ (g 0) * ∏ t : Fin (m + 1), hc2 a (g t) (nsn γ g t) := r0.mul r2
  calc _ = ∫⁻ g : Fin (m + 1) → ℂ, ∫⁻ g' : Fin (m + 1) → ℂ, ψ (g 0) * ∏ t : Fin (m + 1), (fe a (g t - g' t) * fe a (nsn γ g t - g' t)) :=
        sum_split (F := fun g g' => ψ (g 0) * ∏ t : Fin (m + 1), (fe a (g t - g' t) * fe a (nsn γ g t - g' t))) hF
    _ = ∫⁻ g : Fin (m + 1) → ℂ, ψ (g 0) * ∏ t : Fin (m + 1), hc2 a (g t) (nsn γ g t) := by
        refine lintegral_congr fun g => ?_
        have s1 : ∀ (c : ℂ), Measurable fun u : ℂ => fe a (c - u) := fun c => hf.comp (measurable_const.sub measurable_id)
        have s2 : Measurable fun g' : Fin (m + 1) → ℂ => ∏ t : Fin (m + 1), (fe a (g t - g' t) * fe a (nsn γ g t - g' t)) :=
          Finset.measurable_fun_prod _ fun t _ => ((s1 (g t)).comp (measurable_pi_apply t)).mul ((s1 (nsn γ g t)).comp (measurable_pi_apply t))
        rw [lintegral_const_mul (ψ (g 0)) s2]
        congr 1
        unfold hc2
        exact lint_pi (volume : Measure ℂ) (f := fun t u => fe a (g t - u) * fe a (nsn γ g t - u)) fun t => (s1 _).mul (s1 _)
    _ = ∫⁻ x, ∫⁻ z : Fin m → ℂ, ψ ((Fin.cons x z : Fin (m + 1) → ℂ) 0) * ∏ t : Fin (m + 1), hc2 a ((Fin.cons x z : Fin (m + 1) → ℂ) t) (nsn γ (Fin.cons x z) t) := cons_split hH
    _ = _ := by
        refine lintegral_congr fun x => lintegral_congr fun z => ?_
        unfold nsn oc; rw [Fin.cons_zero, Fin.tail_cons]

/-- **The chain closed up to a shift that is integrated over.** -/
theorem open_int (a : ℝ) (m : ℕ) {ψ : ℂ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ γ : ℂ, ∫⁻ w : Fin (m + 1) ⊕ Fin (m + 1) → ℂ, ψ (w (Sum.inl 0)) * ∏ t : Fin (m + 1), (fe a (w (Sum.inl t) - w (Sum.inr t)) *
      fe a (nsn γ (fun i => w (Sum.inl i)) t - w (Sum.inr t))) = (oK a ^ 2) ^ (m + 1) * ∫⁻ z, ψ z := by
  have hh := measurable_hc2 a
  simp only [open_step a m hψ]
  have t1 : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => q.1.2 := measurable_snd.comp measurable_fst
  have t2 : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => q.1.2 + q.1.1 := t1.add (measurable_fst.comp measurable_fst)
  have t3 : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => (q.1.2, q.1.2 + q.1.1, q.2) := t1.prodMk (t2.prodMk measurable_snd)
  have t4 : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => oc (hc2 a) m q.1.2 (q.1.2 + q.1.1) q.2 := (measurable_oc hh m).comp t3
  have t5 : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => ψ q.1.2 := hψ.comp t1
  have hmo : Measurable fun q : (ℂ × ℂ) × (Fin m → ℂ) => ψ q.1.2 * oc (hc2 a) m q.1.2 (q.1.2 + q.1.1) q.2 := t5.mul t4
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' (f := fun q : (ℂ × ℂ) × (Fin m → ℂ) => ψ q.1.2 * oc (hc2 a) m q.1.2 (q.1.2 + q.1.1) q.2) hmo).aemeasurable]
  have e4 : ∀ x, ∫⁻ γ, ∫⁻ z : Fin m → ℂ, ψ x * oc (hc2 a) m x (x + γ) z = ψ x * (oK a ^ 2) ^ (m + 1) := fun x => by
    have h1 : ∀ γ, ∫⁻ z : Fin m → ℂ, ψ x * oc (hc2 a) m x (x + γ) z = ψ x * ∫⁻ z : Fin m → ℂ, oc (hc2 a) m x (x + γ) z := fun γ =>
      lintegral_const_mul (ψ x) (show Measurable fun z => oc (hc2 a) m x (x + γ) z from (measurable_oc hh m).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have h2 : Measurable fun e => ∫⁻ z : Fin m → ℂ, oc (hc2 a) m x e z :=
      Measurable.lintegral_prod_right' (f := fun q : ℂ × (Fin m → ℂ) => oc (hc2 a) m x q.1 q.2) ((measurable_oc hh m).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    simp only [h1]
    rw [lintegral_const_mul (ψ x) (show Measurable fun γ => ∫⁻ z : Fin m → ℂ, oc (hc2 a) m x (x + γ) z from h2.comp (measurable_const.add measurable_id)),
      lintegral_add_left_eq_self (fun e => ∫⁻ z : Fin m → ℂ, oc (hc2 a) m x e z) x, open_chain hh (int_hc2 a)]
  simp only [e4]
  rw [lintegral_mul_const _ hψ, mul_comm]

/-! ## Changes of variable -/

section lin

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

theorem exists_vc (E : V ≃L[ℝ] V) : ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ (volume : Measure V).map E = a • (volume : Measure V) := by
  have hh : ((volume : Measure V).map E).IsAddHaarMeasure := E.isAddHaarMeasure_map volume
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure V).map E) volume, ?_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
  exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

/-- How a linear map changes volume. -/
def vc (E : V ≃L[ℝ] V) : ℝ≥0∞ := (exists_vc E).choose
theorem vc_ne (E : V ≃L[ℝ] V) : vc E ≠ 0 ∧ vc E ≠ ∞ := ⟨(exists_vc E).choose_spec.1, (exists_vc E).choose_spec.2.1⟩
theorem map_vc (E : V ≃L[ℝ] V) : (volume : Measure V).map E = vc E • (volume : Measure V) := (exists_vc E).choose_spec.2.2

theorem lin_pi {B : Type} [Fintype B] (E : B → V ≃L[ℝ] V) {F : (B → V) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ W : B → V, F (fun b => E b (W b)) = (∏ b, vc (E b)) * ∫⁻ W, F W := by
  have hsf : ∀ b, SigmaFinite ((volume : Measure V).map (E b)) := fun b => (E b).toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have h1 : (Measure.pi fun _ : B => (volume : Measure V)).map (fun W b => E b (W b)) = (∏ b, vc (E b)) • Measure.pi fun _ : B => (volume : Measure V) := by
    rw [Measure.pi_map_pi fun b => (E b).continuous.measurable.aemeasurable]
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, map_vc, Finset.prod_mul_distrib]
  have hm : Measurable fun (W : B → V) b => E b (W b) := measurable_pi_lambda _ fun b => (E b).continuous.measurable.comp (measurable_pi_apply b)
  have h2 := lintegral_map (μ := (volume : Measure (B → V))) hF hm
  rw [← h2, show (volume : Measure (B → V)).map (fun W b => E b (W b)) = _ from h1, lintegral_smul_measure]; rfl

end lin

/-- The two orders of a double family. -/
theorem swap_pi {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] {G : (C → B → ℂ) → ℝ≥0∞} (hG : Measurable G) : ∫⁻ W : B → C → ℂ, G (fun c b => W b c) = ∫⁻ V, G V := by
  have h1 : ∫⁻ V, G V = ∫⁻ q : C × B → ℂ, G (fun c b => q (c, b)) :=
    (mp_uncurry (X := C) (κ := B) (A := ℂ)).lintegral_comp (f := fun q : C × B → ℂ => G (fun c b => q (c, b)))
      (hG.comp (measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun b => measurable_pi_apply (c, b)))
  have h2 : ∫⁻ W : B → C → ℂ, G (fun c b => W b c) = ∫⁻ q : B × C → ℂ, G (fun c b => q (b, c)) :=
    (mp_uncurry (X := B) (κ := C) (A := ℂ)).lintegral_comp (f := fun q : B × C → ℂ => G (fun c b => q (b, c)))
      (hG.comp (measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun b => measurable_pi_apply (b, c)))
  have h3 := (volume_measurePreserving_piCongrLeft (fun _ : C × B => ℂ) (Equiv.prodComm B C)).lintegral_comp (f := fun q : C × B → ℂ => G (fun c b => q (c, b)))
    (hG.comp (measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun b => measurable_pi_apply (c, b)))
  rw [h1, h2, ← h3]
  refine lintegral_congr fun q => ?_
  exact congrArg G (funext fun c => funext fun b => (Equiv.piCongrLeft_apply_apply (fun _ : C × B => ℂ) (Equiv.prodComm B C) q (b, c)).symm)

/-- One factor, and a double family. -/
theorem kap_split {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] {A : Type} [MeasureSpace A] [SigmaFinite (volume : Measure A)] {F : A → (B → C → A) → ℝ≥0∞} (hF : Measurable fun p : A × (B → C → A) => F p.1 p.2) :
    ∫⁻ w : Unit ⊕ (B × C) → A, F (w (Sum.inl ())) (fun b c => w (Sum.inr (b, c))) = ∫⁻ a, ∫⁻ W, F a W := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi fun _ : Unit ⊕ (B × C) => A
  have hm : Measurable fun p : (Unit → A) × (B × C → A) => F (p.1 ()) (fun b c => p.2 (b, c)) := hF.comp (f := fun p : (Unit → A) × (B × C → A) => (p.1 (), fun b c => p.2 (b, c))) (((measurable_pi_apply ()).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun c => (measurable_pi_apply (b, c)).comp measurable_snd))
  have h2 := h1.lintegral_comp hm
  have e : ∀ w : Unit ⊕ (B × C) → A, F ((((MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ (B × C) => A) w).1) ()) (fun b c => ((MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ (B × C) => A) w).2 (b, c)) =
      F (w (Sum.inl ())) (fun b c => w (Sum.inr (b, c))) := fun _ => rfl
  simp only [e] at h2
  rw [h2, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have h3 : ∀ x : Unit → A, ∫⁻ y : B × C → A, F (x ()) (fun b c => y (b, c)) = ∫⁻ W, F (x ()) W := fun x =>
    ((mp_uncurry (X := B) (κ := C) (A := A)).lintegral_comp (f := fun y : B × C → A => F (x ()) (fun b c => y (b, c)))
      (hF.comp (measurable_const.prodMk (measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun c => measurable_pi_apply (b, c))))).symm
  simp only [h3]
  exact (volume_preserving_funUnique Unit A).lintegral_comp (f := fun a => ∫⁻ W, F a W) (Measurable.lintegral_prod_right' (f := fun p : A × (B → C → A) => F p.1 p.2) hF)

end RH.CrystalStep
