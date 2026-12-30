import Vendor.Whole.Dec29.FractalFabric.Curl

/-!
# The axis of a turn

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

A unit quaternion has a real part and an axis. `rho` keeps the axis and pushes the real part to `1` or `−1`, except in a thin layer about real part `0`.

* `rho_conj`: it does not see the frame. `rho_lip`: it moves points at most eighteen times as far. `rho_unit`, `rho_inner`: it stays on the sphere and on the same side.
* `rho_layer`: in the layer it is a rotation by the angle `ang` about the axis; `rho_far`: outside it is `1` or `−1`.
* `ax_near`: the axes of near points are near.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Quaternion Real

/-! ## Real part and axis -/

/-- The part with no real part. -/
def pim (p : Q) : Q := p - ((p.re : ℝ) : Q)

lemma pim_re (p : Q) : (pim p).re = 0 := by simp [pim]

lemma re_conj {A : Q} (hA : A ≠ 0) (q : Q) : (A * q * A⁻¹).re = q.re := by
  have h : ∀ a b : Q, (a * b).re = (b * a).re := fun a b => by simp only [Quaternion.re_mul]; ring
  rw [h, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

lemma real_comm (a : ℝ) (q : Q) : (a : Q) * q = a • q := by rw [Quaternion.coe_mul_eq_smul]
lemma real_comm' (a : ℝ) (q : Q) : q * (a : Q) = a • q := by rw [Quaternion.mul_coe_eq_smul]

lemma pim_conj {A : Q} (hA : A ≠ 0) (q : Q) : pim (A * q * A⁻¹) = A * pim q * A⁻¹ := by
  unfold pim
  rw [re_conj hA, mul_sub, sub_mul, real_comm', smul_mul_assoc, mul_inv_cancel₀ hA]
  congr 1
  rw [← mul_one ((q.re : ℝ) : Q), real_comm]

/-- The square of a real part and a multiple of a part with none. -/
lemma sq_split (a b : ℝ) {v : Q} (hv : v.re = 0) : ‖(a : Q) + b • v‖ ^ 2 = a ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [@norm_add_sq_real Q, norm_smul, Quaternion.norm_coe, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_right, Quaternion.inner_def, real_comm]
  simp [hv]

lemma split (p : Q) : p = ((p.re : ℝ) : Q) + (1 : ℝ) • pim p := by unfold pim; rw [one_smul]; abel

lemma norm_split (p : Q) : ‖p‖ ^ 2 = p.re ^ 2 + ‖pim p‖ ^ 2 := by
  conv_lhs => rw [split p]
  rw [sq_split _ _ (pim_re p)]; ring

lemma re_lip (p q : Q) : |p.re - q.re| ≤ ‖p - q‖ := by
  have h := norm_split (p - q)
  have h1 : (p - q).re = p.re - q.re := Quaternion.re_sub ..
  rw [← h1]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg ‖pim (p - q)‖]

lemma pim_sub (p q : Q) : pim p - pim q = pim (p - q) := by unfold pim; rw [Quaternion.re_sub, Quaternion.coe_sub]; abel

lemma pim_lip (p q : Q) : ‖pim p - pim q‖ ≤ ‖p - q‖ := by
  rw [pim_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_split (p - q)]; nlinarith [sq_nonneg (p - q).re]

/-! ## A rotation about an axis -/

/-- The rotation by the angle `a` about the axis `n`. -/
def E (a : ℝ) (n : Q) : Q := ((cos a : ℝ) : Q) + sin a • n

/-- An axis: length one, no real part. -/
structure IsAxis (n : Q) : Prop where
  unit : ‖n‖ = 1
  re : n.re = 0

namespace IsAxis

variable {n : Q} (h : IsAxis n)
include h

lemma sq : n * n = -1 := by
  have h1 : star n = -n := by rw [Quaternion.star_eq_neg]; exact h.re
  have h2 := Quaternion.self_mul_star n
  rw [Quaternion.normSq_eq_norm_mul_self, h.unit, h1, mul_neg] at h2
  have : n * n = -(-(n * n)) := (neg_neg _).symm
  rw [this, h2]; simp

lemma neg : IsAxis (-n) := ⟨by rw [norm_neg, h.unit], by rw [Quaternion.re_neg, h.re, neg_zero]⟩

lemma ne : n ≠ 0 := norm_ne_zero_iff.1 (by rw [h.unit]; exact one_ne_zero)

lemma inv : n⁻¹ = -n := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [neg_mul, h.sq, neg_neg]

lemma conj {A : Q} (hA : ‖A‖ = 1) : IsAxis (A * n * A⁻¹) := by
  have hA0 := ne_of_unit hA
  exact ⟨by rw [norm_mul, norm_mul, norm_inv, hA, h.unit]; norm_num, by rw [re_conj hA0, h.re]⟩

lemma E_unit (a : ℝ) : ‖E a n‖ = 1 := by
  have h1 : ‖E a n‖ ^ 2 = 1 := by unfold E; rw [sq_split _ _ h.re, h.unit]; nlinarith [sin_sq_add_cos_sq a]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

lemma E_add (a b : ℝ) : E (a + b) n = E a n * E b n := by
  have c1 : ∀ r : ℝ, (r : Q) = r • (1 : Q) := fun r => by rw [← real_comm, mul_one]
  unfold E
  rw [cos_add, sin_add]
  simp only [c1, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h.sq]
  module

lemma E_near (a : ℝ) : ‖E a n - 1‖ ≤ |a| := by
  have h1 : E a n - 1 = ((cos a - 1 : ℝ) : Q) + sin a • n := by unfold E; push_cast; abel
  have h2 : ‖E a n - 1‖ ^ 2 ≤ |a| ^ 2 := by
    rw [h1, sq_split _ _ h.re, h.unit, sq_abs]
    nlinarith [sin_sq_add_cos_sq a, one_sub_sq_div_two_le_cos (x := a)]
  exact le_of_sq_le_sq h2 (abs_nonneg _)

omit h in
lemma E_zero (n : Q) : E 0 n = 1 := by unfold E; simp

omit h in
/-- A link that carries one axis into another carries the rotations. -/
lemma E_pass {n n' A : Q} (hn : n * A = A * n') (a : ℝ) : E a n * A = A * E a n' := by
  unfold E
  rw [add_mul, mul_add, real_comm, real_comm', smul_mul_assoc, mul_smul_comm, hn]

lemma E_ne (a : ℝ) : E a n ≠ 0 := ne_of_unit (h.E_unit a)

lemma E_inv (a : ℝ) : (E a n)⁻¹ = E (-a) n := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← h.E_add, neg_add_cancel, E_zero]

end IsAxis

/-! ## The layer -/

/-- From `−1` to `1` across the layer. -/
def cl (u : ℝ) : ℝ := max (-1) (min 1 (4 * u))

/-- The angle, from `π` to `0` across the layer. -/
def ang (u : ℝ) : ℝ := π / 2 - π / 2 * cl u

lemma cl_abs (u : ℝ) : |cl u| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma cl_lip (u v : ℝ) : |cl u - cl v| ≤ 4 * |u - v| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (by positivity) (by rw [← mul_sub, abs_mul]; norm_num)

lemma cl_hi {u : ℝ} (h : 1 / 4 ≤ u) : cl u = 1 := by unfold cl; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
lemma cl_lo {u : ℝ} (h : u ≤ -(1 / 4)) : cl u = -1 := by unfold cl; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma cl_neg (u : ℝ) : cl (-u) = -cl u := by
  rcases le_total (1 / 4) u with h1 | h1
  · rw [cl_hi h1, cl_lo (by linarith)]
  · rcases le_total u (-(1 / 4)) with h2 | h2
    · rw [cl_lo h2, cl_hi (by linarith), neg_neg]
    · unfold cl
      rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ang_neg (u : ℝ) : ang (-u) = π - ang u := by unfold ang; rw [cl_neg]; ring
lemma ang_hi {u : ℝ} (h : 1 / 4 ≤ u) : ang u = 0 := by unfold ang; rw [cl_hi h]; ring
lemma ang_lo {u : ℝ} (h : u ≤ -(1 / 4)) : ang u = π := by unfold ang; rw [cl_lo h]; ring
lemma ang_lip (u v : ℝ) : |ang u - ang v| ≤ 7 * |u - v| := by
  have h1 : ang u - ang v = -(π / 2) * (cl u - cl v) := by unfold ang; ring
  rw [h1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π / 2)]
  calc π / 2 * |cl u - cl v| ≤ 3.2 / 2 * (4 * |u - v|) := by gcongr; exacts [by linarith [pi_lt_d2], cl_lip u v]
    _ ≤ _ := by linarith [abs_nonneg (u - v)]

/-- The length to divide by. -/
def xi (u : ℝ) : ℝ := (√(1 - min (u ^ 2) (1 / 16)))⁻¹

lemma xi_root (u : ℝ) : 9 / 10 ≤ √(1 - min (u ^ 2) (1 / 16)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := min_le_right (u ^ 2) (1 / 16 : ℝ); linarith

lemma xi_le (u : ℝ) : 0 ≤ xi u ∧ xi u ≤ 6 / 5 := by
  have h := xi_root u
  constructor
  · unfold xi; positivity
  · unfold xi
    exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

lemma xi_lip {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |xi u - xi v| ≤ 2 * |u - v| := by
  have h1 := xi_root u
  have h2 := xi_root v
  have s1 : √(1 - min (u ^ 2) (1 / 16)) ^ 2 = 1 - min (u ^ 2) (1 / 16) := Real.sq_sqrt (by have := min_le_right (u ^ 2) (1 / 16 : ℝ); linarith)
  have s2 : √(1 - min (v ^ 2) (1 / 16)) ^ 2 = 1 - min (v ^ 2) (1 / 16) := Real.sq_sqrt (by have := min_le_right (v ^ 2) (1 / 16 : ℝ); linarith)
  have h3 : |min (u ^ 2) (1 / 16) - min (v ^ 2) (1 / 16)| ≤ 2 * |u - v| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le ?_ (by positivity)
    rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  unfold xi
  set a := √(1 - min (u ^ 2) (1 / 16))
  set b := √(1 - min (v ^ 2) (1 / 16))
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have h4 : a⁻¹ - b⁻¹ = (min (u ^ 2) (1 / 16) - min (v ^ 2) (1 / 16)) / (a * b * (a + b)) := by
    field_simp
    linear_combination s2 - s1
  rw [h4, abs_div, abs_of_pos (show 0 < a * b * (a + b) by positivity), div_le_iff₀ (by positivity)]
  have h5 : 1 ≤ a * b * (a + b) := by
    have k1 : (9 / 10 : ℝ) * (9 / 10) ≤ a * b := mul_le_mul h1 h2 (by norm_num) ha.le
    have k2 : (9 / 10 : ℝ) + 9 / 10 ≤ a + b := add_le_add h1 h2
    have k3 := mul_le_mul k1 k2 (by norm_num) (by positivity)
    linarith
  calc _ ≤ 2 * |u - v| := h3
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h5

/-- The factor of the axis. -/
def om (u : ℝ) : ℝ := cos (π / 2 * cl u) * xi u

lemma om_le (u : ℝ) : |om u| ≤ 6 / 5 := by
  unfold om
  rw [abs_mul, abs_of_nonneg (xi_le u).1]
  calc _ ≤ 1 * (6 / 5) := mul_le_mul (abs_cos_le_one _) (xi_le u).2 (xi_le u).1 (by norm_num)
    _ = _ := one_mul _

lemma om_nonneg (u : ℝ) : 0 ≤ om u := by
  refine mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_) (xi_le u).1 <;> nlinarith [(abs_le.1 (cl_abs u)).1, (abs_le.1 (cl_abs u)).2, pi_pos]

lemma om_far {u : ℝ} (h : 1 / 4 ≤ |u|) : om u = 0 := by
  unfold om
  rcases le_abs.1 h with h1 | h1
  · rw [cl_hi h1, mul_one, cos_pi_div_two, zero_mul]
  · rw [cl_lo (by linarith), show π / 2 * (-1) = -(π / 2) by ring, cos_neg, cos_pi_div_two, zero_mul]

lemma arg_lip (u v : ℝ) : |π / 2 * cl u - π / 2 * cl v| ≤ 32 / 5 * |u - v| := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  calc π / 2 * |cl u - cl v| ≤ 3.2 / 2 * (4 * |u - v|) := by gcongr; exacts [by linarith [pi_lt_d2], cl_lip u v]
    _ = _ := by ring

lemma om_lip {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |om u - om v| ≤ 10 * |u - v| := by
  have h1 : om u - om v = (cos (π / 2 * cl u) - cos (π / 2 * cl v)) * xi u + cos (π / 2 * cl v) * (xi u - xi v) := by unfold om; ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (xi_le u).1]
  have h2 : |cos (π / 2 * cl u) - cos (π / 2 * cl v)| ≤ 32 / 5 * |u - v| := (Real.abs_cos_sub_cos_le _ _).trans (arg_lip u v)
  calc _ ≤ 32 / 5 * |u - v| * (6 / 5) + 1 * (2 * |u - v|) := by
        refine add_le_add (mul_le_mul h2 (xi_le u).2 (xi_le u).1 (by positivity)) (mul_le_mul (abs_cos_le_one _) (xi_lip hu hv) (abs_nonneg _) (by norm_num))
    _ ≤ _ := by linarith [abs_nonneg (u - v)]

/-! ## Pushing the turn to `±1` -/

/-- **The turn pushed to `±1`, but for a layer.** -/
def rho (p : Q) : Q := ((sin (π / 2 * cl p.re) : ℝ) : Q) + om p.re • pim p

lemma re_le_one {p : Q} (hp : ‖p‖ = 1) : |p.re| ≤ 1 := by
  have h := norm_split p
  rw [hp] at h
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg ‖pim p‖])

lemma pim_le_one {p : Q} (hp : ‖p‖ = 1) : ‖pim p‖ ≤ 1 := by
  have h := norm_split p
  rw [hp] at h
  nlinarith [sq_nonneg p.re, norm_nonneg (pim p)]

lemma rho_conj {A : Q} (hA : A ≠ 0) (q : Q) : rho (A * q * A⁻¹) = A * rho q * A⁻¹ := by
  unfold rho
  rw [re_conj hA, pim_conj hA, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, real_comm', smul_mul_assoc, mul_inv_cancel₀ hA]
  congr 1
  rw [← mul_one ((_ : ℝ) : Q), real_comm]

lemma rho_lip {p q : Q} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖rho p - rho q‖ ≤ 18 * ‖p - q‖ := by
  have h1 : rho p - rho q = ((sin (π / 2 * cl p.re) - sin (π / 2 * cl q.re) : ℝ) : Q) + (om p.re - om q.re) • pim p + om q.re • (pim p - pim q) := by
    unfold rho; push_cast; module
  have h2 := re_lip p q
  have h3 : |sin (π / 2 * cl p.re) - sin (π / 2 * cl q.re)| ≤ 32 / 5 * |p.re - q.re| := (Real.abs_sin_sub_sin_le _ _).trans (arg_lip _ _)
  have h4 := om_lip (re_le_one hp) (re_le_one hq)
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [Quaternion.norm_coe, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have k0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  calc _ ≤ 32 / 5 * ‖p - q‖ + 10 * ‖p - q‖ * 1 + 6 / 5 * ‖p - q‖ := by
        refine add_le_add (add_le_add (h3.trans (by gcongr)) (mul_le_mul (h4.trans (by gcongr)) (pim_le_one hp) (norm_nonneg _) (by positivity))) (mul_le_mul (om_le _) (pim_lip p q) (norm_nonneg _) (by norm_num))
    _ ≤ _ := by linarith

/-- The axis of a turn. -/
def ax (p : Q) : Q := ‖pim p‖⁻¹ • pim p

lemma ax_axis {p : Q} (h : pim p ≠ 0) : IsAxis (ax p) := by
  constructor
  · unfold ax; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  · unfold ax; rw [Quaternion.re_smul, pim_re, smul_zero]

lemma pim_big {p : Q} (hp : ‖p‖ = 1) (h : |p.re| ≤ 7 / 8) : 12 / 25 ≤ ‖pim p‖ := by
  have h1 := norm_split p
  rw [hp] at h1
  have h2 : p.re ^ 2 ≤ (7 / 8) ^ 2 := by rw [← sq_abs]; gcongr
  nlinarith [norm_nonneg (pim p)]

lemma pim_ne {p : Q} (hp : ‖p‖ = 1) (h : |p.re| ≤ 7 / 8) : pim p ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (pim_big hp h))

lemma ax_conj {A : Q} (hA : ‖A‖ = 1) (q : Q) : ax (A * q * A⁻¹) = A * ax q * A⁻¹ := by
  unfold ax
  rw [pim_conj (ne_of_unit hA), norm_mul, norm_mul, norm_inv, hA, mul_smul_comm, smul_mul_assoc]; norm_num

lemma ax_near {p q : Q} (hp : ‖p‖ = 1) (h : |p.re| ≤ 7 / 8) (hq : pim q ≠ 0) : ‖ax p - ax q‖ ≤ 5 * ‖p - q‖ := by
  have hb := pim_big hp h
  set a := pim p with ha
  set b := pim q with hbd
  have ha0 : 0 < ‖a‖ := by linarith
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hq
  have h1 : ax p - ax q = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ * (‖b‖ - ‖a‖)) • (‖b‖⁻¹ • b) := by
    unfold ax
    rw [← ha, ← hbd, smul_smul, smul_sub, sub_add_eq_add_sub, sub_eq_sub_iff_add_eq_add]
    have : ‖a‖⁻¹ * (‖b‖ - ‖a‖) * ‖b‖⁻¹ = ‖a‖⁻¹ - ‖b‖⁻¹ := by field_simp
    rw [this]; module
  have h2 : ‖a - b‖ ≤ ‖p - q‖ := pim_lip p q
  have h3 : |‖b‖ - ‖a‖| ≤ ‖p - q‖ := (abs_norm_sub_norm_le b a).trans (by rw [norm_sub_rev]; exact h2)
  have h4 : ‖‖b‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
  have h5 : ‖a‖⁻¹ ≤ 25 / 12 := (inv_anti₀ (by norm_num) hb).trans (by norm_num)
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h4, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha0)]
  calc _ ≤ 25 / 12 * ‖p - q‖ + 25 / 12 * ‖p - q‖ := by gcongr
    _ ≤ _ := by linarith [norm_nonneg (p - q)]

lemma rho_far_hi {p : Q} (h : 1 / 4 ≤ p.re) : rho p = 1 := by
  unfold rho
  rw [om_far (h.trans (le_abs_self _)), zero_smul, add_zero, cl_hi h, mul_one, sin_pi_div_two, Quaternion.coe_one]

lemma rho_far_lo {p : Q} (h : p.re ≤ -(1 / 4)) : rho p = -1 := by
  unfold rho
  rw [om_far (by rw [abs_of_nonpos (by linarith)]; linarith), zero_smul, add_zero, cl_lo h, show π / 2 * (-1) = -(π / 2) by ring, sin_neg, sin_pi_div_two, Quaternion.coe_neg, Quaternion.coe_one]

/-- In the layer it is a rotation about the axis. -/
lemma rho_layer {p : Q} (hp : ‖p‖ = 1) (h : |p.re| ≤ 1 / 4) : rho p = E (ang p.re) (ax p) := by
  have h1 := norm_split p
  rw [hp] at h1
  have h2 : p.re ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg p.re]
  have h3 : √(1 - min (p.re ^ 2) (1 / 16)) = ‖pim p‖ := by
    rw [min_eq_left h2, show 1 - p.re ^ 2 = ‖pim p‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  unfold rho E om xi ax ang
  rw [h3, cos_pi_div_two_sub, sin_pi_div_two_sub, smul_smul]

lemma rho_unit {p : Q} (hp : ‖p‖ = 1) : ‖rho p‖ = 1 := by
  rcases le_total (|p.re|) (1 / 4) with h | h
  · rw [rho_layer hp h]; exact (ax_axis (pim_ne hp (h.trans (by norm_num)))).E_unit _
  · rcases le_abs.1 h with h1 | h1
    · rw [rho_far_hi h1, norm_one]
    · rw [rho_far_lo (by linarith), norm_neg, norm_one]

lemma rho_inner {p : Q} : 0 ≤ inner ℝ p (rho p) := by
  have h1 : inner ℝ p (rho p) = p.re * sin (π / 2 * cl p.re) + om p.re * ‖pim p‖ ^ 2 := by
    have e0 : inner ℝ ((p.re : ℝ) : Q) (pim p) = 0 := by rw [Quaternion.inner_def, real_comm]; simp [pim_re]
    have e1 : inner ℝ (pim p) ((sin (π / 2 * cl p.re) : ℝ) : Q) = 0 := by rw [real_inner_comm, Quaternion.inner_def, real_comm]; simp [pim_re]
    have e2 : inner ℝ ((p.re : ℝ) : Q) ((sin (π / 2 * cl p.re) : ℝ) : Q) = p.re * sin (π / 2 * cl p.re) := by rw [Quaternion.inner_def, real_comm]; simp
    have hp : ((p.re : ℝ) : Q) + pim p = p := by unfold pim; abel
    have e3 : inner ℝ p (rho p) = inner ℝ (((p.re : ℝ) : Q) + pim p) (((sin (π / 2 * cl p.re) : ℝ) : Q) + om p.re • pim p) := by rw [hp]; rfl
    rw [e3, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, e0, e1, e2, real_inner_self_eq_norm_sq]; ring
  rw [h1]
  refine add_nonneg ?_ (mul_nonneg (om_nonneg _) (sq_nonneg _))
  rcases le_total 0 p.re with h | h
  · refine mul_nonneg h (sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · have : 0 ≤ cl p.re := le_max_of_le_right (le_min (by norm_num) (by linarith)); positivity
    · nlinarith [(abs_le.1 (cl_abs p.re)).2, pi_pos]
  · refine mul_nonneg_of_nonpos_of_nonpos h (sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
    · have : cl p.re ≤ 0 := max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      nlinarith [pi_pos]
    · nlinarith [(abs_le.1 (cl_abs p.re)).1, pi_pos]

end RH.ClogLimit

end

#print axioms RH.ClogLimit.rho_lip
#print axioms RH.ClogLimit.rho_layer
#print axioms RH.ClogLimit.rho_inner
#print axioms RH.ClogLimit.ax_near
