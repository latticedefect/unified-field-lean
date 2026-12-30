import Vendor.Whole.Dec29.FractalFabric.Straight
import Vendor.Whole.Dec29.FractalFabric.Odd

/-!
# The phases of the straight slice

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

Near the layer every link of the straight slice is a rotation, once the axes are all turned to one. So it has a phase, and a face has a flux.

* `frame_exists`: an axis can be turned to `i`.
* **`phases`**: for a loop on the double of a slice, with one unit of flux in the plane `0, 1` and a turn that changes sign half way round in the direction `2`: phases `φ` and fluxes `f` with all that `odd_flux` asks for, that give the faces of the straight slice near the layer.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real

/-! ## Turning an axis to `i` -/

/-- The axis `i`. -/
def qi : Q := ⟨0, 1, 0, 0⟩
/-- The axis `j`. -/
def qj : Q := ⟨0, 0, 1, 0⟩

lemma qi_re : qi.re = 0 := rfl
lemma qi_i : qi.imI = 1 := rfl
lemma qi_j : qi.imJ = 0 := rfl
lemma qi_k : qi.imK = 0 := rfl
lemma qj_re : qj.re = 0 := rfl
lemma qj_i : qj.imI = 0 := rfl
lemma qj_j : qj.imJ = 1 := rfl
lemma qj_k : qj.imK = 0 := rfl

lemma qi_axis : IsAxis qi := by
  refine ⟨?_, rfl⟩
  have h : ‖qi‖ * ‖qi‖ = 1 := by rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [qi]
  nlinarith [norm_nonneg qi]

lemma qj_axis : IsAxis qj := by
  refine ⟨?_, rfl⟩
  have h : ‖qj‖ * ‖qj‖ = 1 := by rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [qj]
  nlinarith [norm_nonneg qj]

lemma qij : qj * qi = -(qi * qj) := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k] <;> ring

lemma frame_exists {n : Q} (h : IsAxis n) : ∃ γ : Q, ‖γ‖ = 1 ∧ γ * n = qi * γ := by
  by_cases h0 : 1 - qi * n = 0
  · have h1 : n = -qi := by
      have h2 : qi * n = 1 := (sub_eq_zero.1 h0).symm
      have h3 : qi * (qi * n) = qi := by rw [h2, mul_one]
      rw [← mul_assoc, qi_axis.sq] at h3
      rw [← h3]; simp
    refine ⟨qj, qj_axis.unit, ?_⟩
    rw [h1, mul_neg, qij, neg_neg]
  · refine ⟨nrm (1 - qi * n), norm_nrm h0, ?_⟩
    unfold nrm
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [sub_mul, mul_sub, mul_assoc, h.sq, ← mul_assoc, qi_axis.sq]; simp; abel

open Classical in
/-- A frame that turns the axis to `i`. -/
def frm (n : Q) : Q := if h : IsAxis n then (frame_exists h).choose else 1

lemma frm_unit (n : Q) : ‖frm n‖ = 1 := by
  unfold frm; split_ifs with h
  · exact (frame_exists h).choose_spec.1
  · exact norm_one

lemma frm_turn {n : Q} (h : IsAxis n) : frm n * n = qi * frm n := by unfold frm; rw [dif_pos h]; exact (frame_exists h).choose_spec.2

/-! ## The phase of a rotation about `i` -/

/-- The part along `1` and `i`, as a complex number. -/
def cpx (q : Q) : ℂ := ⟨q.re, q.imI⟩

lemma cpx_smul (r : ℝ) (q : Q) : cpx (r • q) = (r : ℂ) * cpx q := by apply Complex.ext <;> simp [cpx]
lemma cpx_neg (q : Q) : cpx (-q) = -cpx q := by apply Complex.ext <;> simp [cpx]
lemma cpx_conj (q : Q) : cpx (qj * q * qj⁻¹) = (starRingEnd ℂ) (cpx q) := by
  rw [qj_axis.inv]
  apply Complex.ext
  · show (qj * q * -qj).re = q.re
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k]; ring
  · show (qj * q * -qj).imI = -q.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k]; ring

lemma phase_E {q : Q} (hq : ‖q‖ = 1) (h : qi * q = q * qi) : cpx q ≠ 0 ∧ q = E (Complex.arg (cpx q)) qi := by
  have h1 : (qi * q).imJ = (q * qi).imJ := by rw [h]
  have h2 : (qi * q).imK = (q * qi).imK := by rw [h]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k] at h1 h2
  have j0 : q.imJ = 0 := by linarith
  have k0 : q.imK = 0 := by linarith
  have h3 : q.re ^ 2 + q.imI ^ 2 = 1 := by
    have := Quaternion.normSq_def' q
    rw [Quaternion.normSq_eq_norm_mul_self, hq, j0, k0] at this; linarith
  have h4 : ‖cpx q‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; show √(q.re ^ 2 + q.imI ^ 2) = 1; rw [h3, Real.sqrt_one]
  have h5 : cpx q ≠ 0 := norm_ne_zero_iff.1 (by rw [h4]; exact one_ne_zero)
  refine ⟨h5, ?_⟩
  unfold E
  rw [Complex.cos_arg h5, Complex.sin_arg, h4, div_one, div_one]
  ext
  · simp [cpx, qi_re]
  · simp [cpx, qi_i]
  · simp [cpx, qi_j, j0]
  · simp [cpx, qi_k, k0]

/-! ## Whole turns, as angles -/

lemma turns_angle {a : ℝ} : a ∈ turns ↔ (a : Real.Angle) = 0 := by
  rw [mem_turns, ← Real.Angle.coe_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact exists_congr fun n => by rw [sub_zero, mul_comm]

/-- The turn nearest to none. -/
def pv (y : ℝ) : ℝ := y - round (y / (2 * π)) * (2 * π)

lemma pv_turns (y : ℝ) : pv y - y ∈ turns := mem_turns.2 ⟨-round (y / (2 * π)), by unfold pv; push_cast; ring⟩

lemma pv_le (y : ℝ) : |pv y| ≤ π := by
  have h := abs_sub_round (y / (2 * π))
  have e1 : pv y = (y / (2 * π) - round (y / (2 * π))) * (2 * π) := by unfold pv; field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  nlinarith [pi_pos]

lemma pv_congr {a b : ℝ} (h : a - b ∈ turns) : pv a = pv b := by
  obtain ⟨n, hn⟩ := mem_turns.1 h
  have h1 : a = b + n * (2 * π) := by linarith
  have h2 : a / (2 * π) = b / (2 * π) + n := by rw [h1]; field_simp
  unfold pv
  rw [h2, round_add_intCast, h1]; push_cast; ring

lemma IsAxis.E_turns {n : Q} {a b : ℝ} (h : a - b ∈ turns) : E a n = E b n := by
  obtain ⟨k, hk⟩ := mem_turns.1 h
  have h1 : a = b + k * (2 * π) := by linarith
  unfold E
  rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A rotation near none is by a small angle. -/
lemma IsAxis.E_small {n : Q} (h : IsAxis n) {a : ℝ} (ha : |a| ≤ π) : |a| ≤ 2 * ‖E a n - 1‖ := by
  have e1 : E a n - 1 = ((cos a - 1 : ℝ) : Q) + sin a • n := by unfold E; push_cast; abel
  have h1 : ‖E a n - 1‖ ^ 2 = (2 * |sin (a / 2)|) ^ 2 := by
    have h0 : sin (a / 2) ^ 2 = 1 / 2 - cos a / 2 := by rw [sin_sq_eq_half_sub, show 2 * (a / 2) = a by ring]
    rw [e1, sq_split _ _ h.re, h.unit, mul_pow, sq_abs, h0]
    nlinarith [sin_sq_add_cos_sq a]
  have h2 : ‖E a n - 1‖ = 2 * |sin (a / 2)| := (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have h3 := Real.mul_abs_le_abs_sin (x := a / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  rw [h2]
  have h4 : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_le_four]
  have h5 : 1 / 2 * (|a| / 2) ≤ 2 / π * (|a| / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

/-! ## The loop on the double of a slice -/

section phase

variable {L : ℕ} [NeZero L] {c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q} {P : (Fin 3 → ZMod (2 * L)) → Q} {lam : (Fin 3 → ZMod (2 * L)) → ℝ} {Λ : ℝ} {w : ZMod L}

/-- **One unit of flux in the plane `0, 1`, and a turn that changes sign half way round in the direction `2`.** -/
structure Deck (w : ZMod L) (A : (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) : Prop where
  a0 : ∀ x k, A (x + L • st3 (2 * L) 0) k = sgn (k = 1 ∧ hf L (x 1) = w) • A x k
  a1 : ∀ x k, A (x + L • st3 (2 * L) 1) k = A x k
  a2 : ∀ x k, A (x + L • st3 (2 * L) 2) k = A x k
  p0 : ∀ x, P (x + L • st3 (2 * L) 0) = P x
  p1 : ∀ x, P (x + L • st3 (2 * L) 1) = P x
  p2 : ∀ x, P (x + L • st3 (2 * L) 2) = -P x

lemma twice (k : Fin 3) (x : Fin 3 → ZMod (2 * L)) : x + L • st3 (2 * L) k + L • st3 (2 * L) k = x := by
  funext i
  rw [Pi.add_apply, Pi.add_apply, nst3]
  have := ZMod.natCast_self (2 * L); push_cast at this
  split_ifs
  · linear_combination this
  · simp

lemma pim_neg (p : Q) : pim (-p) = -pim p := by unfold pim; rw [Quaternion.re_neg]; push_cast; abel

lemma axg_neg {p : Q} (h : pim p ≠ 0) : axg (-p) = -axg p := by
  unfold axg
  rw [pim_neg, if_neg h, if_neg (neg_ne_zero.2 h)]
  unfold ax
  rw [pim_neg, norm_neg, smul_neg]

variable (h : Loop (st3 (2 * L)) L c P lam Λ) (hΛ : Λ ≤ 1 / 1500) (d : Deck w (c 0) P)
include d

omit h in
lemma Deck.u0 (x : Fin 3 → ZMod (2 * L)) : ure P (x + L • st3 (2 * L) 0) = ure P x := by unfold ure; rw [d.p0]
omit h in
lemma Deck.u1 (x : Fin 3 → ZMod (2 * L)) : ure P (x + L • st3 (2 * L) 1) = ure P x := by unfold ure; rw [d.p1]
omit h in
lemma Deck.u2 (x : Fin 3 → ZMod (2 * L)) : ure P (x + L • st3 (2 * L) 2) = -ure P x := by unfold ure; rw [d.p2, Quaternion.re_neg]

lemma Deck.b0 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : str (st3 (2 * L)) (c 0) P (x + L • st3 (2 * L) 0) k = sgn (k = 1 ∧ hf L (x 1) = w) • str (st3 (2 * L)) (c 0) P x k := by
  unfold str
  rw [← nrm_sign (sgn_abs _)]
  congr 1
  unfold smid gauge
  beta_reduce
  rw [d.u0, d.a0, add_right_comm x, d.p0, d.p0]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
  rw [smul_comm (sgn _), smul_comm (sgn _)]

lemma Deck.b1 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : str (st3 (2 * L)) (c 0) P (x + L • st3 (2 * L) 1) k = str (st3 (2 * L)) (c 0) P x k := by
  unfold str smid gauge
  beta_reduce
  rw [d.u1, d.a1, add_right_comm x, d.p1, d.p1]

include h hΛ in
lemma Deck.b2 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : str (st3 (2 * L)) (c 0) P (x + L • st3 (2 * L) 2) k = str (st3 (2 * L)) (c 0) P x k := by
  have hb : bump (ure P (x + L • st3 (2 * L) 2)) = bump (ure P x) := by rw [d.u2]; unfold bump; rw [abs_neg]
  unfold str smid
  rw [hb, d.a2]
  congr 2
  rcases le_total (|ure P x|) (5 / 8) with hx | hx
  · have q1 := pim_ure (st3 (2 * L)) h (hx.trans (by norm_num))
    have q2 := pim_ure (st3 (2 * L)) h (x := x + st3 (2 * L) k) ((ure_le (st3 (2 * L)) h hΛ hx k).trans (by norm_num))
    unfold gauge
    beta_reduce
    rw [d.a2, add_right_comm x, d.p2, d.p2, axg_neg q1, axg_neg q2, inv_neg]
    congr 2; noncomm_ring
  · rw [bump_zero hx]; simp

omit d in
/-- The frames. -/
def Gam (P : (Fin 3 → ZMod (2 * L)) → Q) (x : Fin 3 → ZMod (2 * L)) : Q := if (x 2).val < L then frm (axg (P x)) else qj * frm (axg (P (x + L • st3 (2 * L) 2)))

omit d in
lemma Gam_unit (x : Fin 3 → ZMod (2 * L)) : ‖Gam P x‖ = 1 := by
  unfold Gam; split_ifs
  · exact frm_unit _
  · rw [norm_mul, qj_axis.unit, frm_unit, one_mul]

omit h in
lemma Gam_turn {x : Fin 3 → ZMod (2 * L)} (hx : pim (P x) ≠ 0) : Gam P x * axg (P x) = qi * Gam P x := by
  unfold Gam; split_ifs
  · exact frm_turn (axg_axis hx)
  · have h1 := frm_turn (axg_axis (p := P (x + L • st3 (2 * L) 2)) (by rw [d.p2, pim_neg]; exact neg_ne_zero.2 hx))
    rw [d.p2, axg_neg hx, mul_neg] at h1
    rw [d.p2, axg_neg hx, mul_assoc, show frm (-axg (P x)) * axg (P x) = -(qi * frm (-axg (P x))) by rw [← h1, neg_neg], mul_neg, ← mul_assoc, qij, neg_mul, neg_neg, mul_assoc]

omit h in
lemma Gam0 (x : Fin 3 → ZMod (2 * L)) : Gam P (x + L • st3 (2 * L) 0) = Gam P x := by
  unfold Gam; rw [n3_ne L (by decide), d.p0, add_right_comm x, d.p0]
omit h in
lemma Gam1 (x : Fin 3 → ZMod (2 * L)) : Gam P (x + L • st3 (2 * L) 1) = Gam P x := by
  unfold Gam; rw [n3_ne L (by decide), d.p1, add_right_comm x, d.p1]

omit d in
/-- `0` in the first half of the third circle, `1` in the second. -/
def sec (x : Fin 3 → ZMod (2 * L)) : ℝ := if (x 2).val < L then 0 else 1

omit d in
lemma half_flip (x : Fin 3 → ZMod (2 * L)) : ((x + L • st3 (2 * L) 2) 2).val < L ↔ ¬ (x 2).val < L := by
  have hv := ZMod.val_lt (x 2)
  rw [n3_self, val_half (NeZero.pos L)]; split_ifs with h1 <;> constructor <;> intro h2 <;> omega

omit d in
lemma Gam2 (x : Fin 3 → ZMod (2 * L)) : Gam P (x + L • st3 (2 * L) 2) = (cos (π * sec x)) • (qj * Gam P x) := by
  unfold Gam sec
  by_cases h1 : (x 2).val < L
  · rw [if_neg (by rw [half_flip]; exact not_not.2 h1), if_pos h1, if_pos h1, twice]; simp
  · rw [if_pos ((half_flip x).2 h1), if_neg h1, if_neg h1, ← mul_assoc, qj_axis.sq]; simp

omit d in
/-- The links in the frames. -/
def lnk (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : Q := Gam P x * str (st3 (2 * L)) (c 0) P x k * (Gam P (x + st3 (2 * L) k))⁻¹

omit d in
/-- The phase away from the layer: it only keeps the signs. -/
def fbk (w : ZMod L) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : ℝ := if k = 1 then (if hf L (x 1) = w ∧ ¬ (x 0).val < L then π else 0) else if k = 2 then (if (x 2).val = 2 * L - 1 then π else 0) else 0

omit d in
/-- **The phases.** -/
def phs (w : ZMod L) (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : ℝ := if |ure P x| ≤ 1 / 2 then Complex.arg (cpx (lnk c P x k)) else fbk w x k

include h hΛ in
/-- Near the layer a link in the frames is the rotation by its phase. -/
lemma lnk_E {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 1 / 2) (k : Fin 3) : cpx (lnk c P x k) ≠ 0 ∧ lnk c P x k = E (phs w c P x k) qi := by
  have q1 := pim_ure (st3 (2 * L)) h (hx.trans (by norm_num))
  have q2 := pim_ure (st3 (2 * L)) h (x := x + st3 (2 * L) k) ((ure_le (st3 (2 * L)) h hΛ hx k).trans (by norm_num))
  have g1 := Gam_turn d q1
  have g2 := Gam_turn d q2
  have n2 := ne_of_unit (Gam_unit (P := P) (x + st3 (2 * L) k))
  have hp := str_pass (st3 (2 * L)) h hΛ hx k
  have hu : ‖lnk c P x k‖ = 1 := by unfold lnk; rw [norm_mul, norm_mul, norm_inv, Gam_unit, Gam_unit, str_unit (st3 (2 * L)) h hΛ]; norm_num
  have g3 : axg (P (x + st3 (2 * L) k)) * (Gam P (x + st3 (2 * L) k))⁻¹ = (Gam P (x + st3 (2 * L) k))⁻¹ * qi := by
    rw [eq_inv_mul_iff_mul_eq₀ n2, ← mul_assoc, g2, mul_inv_cancel_right₀ n2]
  have hc : qi * lnk c P x k = lnk c P x k * qi := by
    unfold lnk
    rw [← mul_assoc, ← mul_assoc, ← g1, mul_assoc (Gam P x) (axg _), hp, mul_assoc _ _ qi, ← g3]
    simp only [mul_assoc]
  have := phase_E hu hc
  refine ⟨this.1, ?_⟩
  unfold phs; rw [if_pos hx]; exact this.2

/-! ### Half way round -/

omit d in
lemma sgn_cos (p : Prop) [Decidable p] : sgn p = cos (if p then π else 0) := by unfold sgn; split_ifs <;> simp

omit d in
/-- The phase of a number times a sign. -/
lemma arg_sign {z : ℂ} (hz : z ≠ 0) (p : Prop) [Decidable p] : ((Complex.arg ((sgn p : ℝ) * z) : ℝ) : Real.Angle) = Complex.arg z + ((if p then π else 0 : ℝ) : Real.Angle) := by
  unfold sgn; split_ifs
  · push_cast; rw [neg_one_mul, Complex.arg_neg_coe_angle hz]
  · push_cast; rw [one_mul]; simp

include h hΛ in
lemma phs0 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : (phs w c P (x + L • st3 (2 * L) 0) k : Real.Angle) = phs w c P x k + ((if k = 1 ∧ hf L (x 1) = w then π else 0 : ℝ) : Real.Angle) := by
  unfold phs
  rw [d.u0]
  split_ifs with hx hk hk
  · have h1 : lnk c P (x + L • st3 (2 * L) 0) k = sgn (k = 1 ∧ hf L (x 1) = w) • lnk c P x k := by
      unfold lnk; rw [Gam0 d, d.b0, add_right_comm x, Gam0 d, mul_smul_comm, smul_mul_assoc]
    rw [h1, cpx_smul, arg_sign (lnk_E h hΛ d hx k).1, if_pos hk]
  · have h1 : lnk c P (x + L • st3 (2 * L) 0) k = sgn (k = 1 ∧ hf L (x 1) = w) • lnk c P x k := by
      unfold lnk; rw [Gam0 d, d.b0, add_right_comm x, Gam0 d, mul_smul_comm, smul_mul_assoc]
    rw [h1, cpx_smul, arg_sign (lnk_E h hΛ d hx k).1, if_neg hk]
  · obtain ⟨rfl, hw⟩ := hk
    have hv := ZMod.val_lt (x 0)
    unfold fbk
    rw [if_pos rfl, if_pos rfl, n3_ne L (show (1 : Fin 3) ≠ 0 by decide), n3_self, val_half (NeZero.pos L)]
    by_cases h1 : (x 0).val < L
    · simp [h1, hw]
    · have h2 : (x 0).val - L < L := by omega
      simp [h1, hw, h2]
  · unfold fbk
    by_cases h1 : k = 1
    · have hw : ¬ hf L (x 1) = w := fun h2 => hk ⟨h1, h2⟩
      rw [if_pos h1, if_pos h1, n3_ne L (show (1 : Fin 3) ≠ 0 by decide)]; simp [hw]
    · rw [if_neg h1, if_neg h1, n3_ne L (show (2 : Fin 3) ≠ 0 by decide)]; simp

omit h in
lemma phs1 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : phs w c P (x + L • st3 (2 * L) 1) k = phs w c P x k := by
  have h1 : lnk c P (x + L • st3 (2 * L) 1) k = lnk c P x k := by unfold lnk; rw [Gam1 d, d.b1, add_right_comm x, Gam1 d]
  have h2 : fbk w (x + L • st3 (2 * L) 1) k = fbk w x k := by
    unfold fbk
    rw [n3_self, n3_ne L (show (0 : Fin 3) ≠ 1 by decide), n3_ne L (show (2 : Fin 3) ≠ 1 by decide), map_add, map_natCast, ZMod.natCast_self, add_zero]
  unfold phs
  rw [d.u1, h1, h2]

include h hΛ in
lemma phs2 (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : (phs w c P (x + L • st3 (2 * L) 2) k : Real.Angle) = -(phs w c P x k : Real.Angle) + ((π * sec x + π * sec (x + st3 (2 * L) k) : ℝ) : Real.Angle) := by
  have sec01 : ∀ y : Fin 3 → ZMod (2 * L), sec y = 0 ∨ sec y = 1 := fun y => by unfold sec; split_ifs <;> simp
  have pp : ((π + π : ℝ) : Real.Angle) = 0 := by rw [← two_mul]; exact Real.Angle.coe_two_pi
  unfold phs
  rw [d.u2, abs_neg]
  split_ifs with hx
  · have h1 : lnk c P (x + L • st3 (2 * L) 2) k = (cos (π * sec x) * cos (π * sec (x + st3 (2 * L) k))) • (qj * lnk c P x k * qj⁻¹) := by
      unfold lnk
      have ci : (cos (π * sec (x + st3 (2 * L) k)))⁻¹ = cos (π * sec (x + st3 (2 * L) k)) := by rcases sec01 (x + st3 (2 * L) k) with h2 | h2 <;> rw [h2] <;> simp
      rw [Gam2, d.b2 h hΛ, add_right_comm x, Gam2, smul_inv₀, ci, mul_inv_rev]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [mul_comm (cos (π * sec x))]
    rw [h1, cpx_smul, cpx_conj]
    have hz := (lnk_E h hΛ d hx k).1
    have hz' : (starRingEnd ℂ) (cpx (lnk c P x k)) ≠ 0 := (map_ne_zero _).2 hz
    rcases sec01 x with a | a <;> rcases sec01 (x + st3 (2 * L) k) with b | b <;> rw [a, b]
    · simp [Complex.arg_conj_coe_angle]
    · simp only [mul_zero, cos_zero, mul_one, cos_pi, one_mul]; push_cast
      rw [neg_one_mul, Complex.arg_neg_coe_angle hz', Complex.arg_conj_coe_angle]; simp
    · simp only [mul_zero, cos_zero, mul_one, cos_pi]; push_cast
      rw [neg_one_mul, Complex.arg_neg_coe_angle hz', Complex.arg_conj_coe_angle]; simp
    · simp only [mul_one, cos_pi]; rw [pp]; push_cast; simp [Complex.arg_conj_coe_angle]
  · have hv := ZMod.val_lt (x 2)
    have hL := NeZero.pos L
    have nn : ∀ (p : Prop) [Decidable p], ((if p then π else 0 : ℝ) : Real.Angle) = -((if p then π else 0 : ℝ) : Real.Angle) := fun p _ => by split_ifs <;> simp
    have ss : k ≠ 2 → sec (x + st3 (2 * L) k) = sec x := fun hk => by unfold sec; rw [st3_ne (Ne.symm hk)]
    have s2 : ∀ r : ℝ, (r = 0 ∨ r = 1) → ((π * r + π * r : ℝ) : Real.Angle) = 0 := fun r hr => by rcases hr with rfl | rfl <;> simp [pp]
    unfold fbk
    by_cases h1 : k = 1
    · subst h1
      rw [if_pos rfl, if_pos rfl, n3_ne L (show (1 : Fin 3) ≠ 2 by decide), n3_ne L (show (0 : Fin 3) ≠ 2 by decide), ss (by decide), s2 _ (sec01 x), add_zero]
      exact nn _
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k = 2
      · subst h2
        rw [if_pos rfl, if_pos rfl, n3_self, val_half hL]
        have hs : sec (x + st3 (2 * L) 2) = if (x 2).val < L - 1 ∨ (x 2).val = 2 * L - 1 then 0 else 1 := by
          unfold sec
          rw [st3_self]
          have h3 : x 2 + 1 = (((x 2).val + 1 : ℕ) : ZMod (2 * L)) := by push_cast; rw [ZMod.natCast_zmod_val]
          have h4 : (x 2 + 1).val = if (x 2).val = 2 * L - 1 then 0 else (x 2).val + 1 := by
            rw [h3, ZMod.val_natCast]
            split_ifs with h5
            · rw [h5, show 2 * L - 1 + 1 = 2 * L by omega, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [h4]
          by_cases a : (x 2).val = 2 * L - 1
          · simp [a, hL]
          · by_cases b : (x 2).val < L - 1
            · rw [if_neg a, if_pos (by omega), if_pos (Or.inl b)]
            · rw [if_neg a, if_neg (by omega), if_neg (by tauto)]
        rw [hs]
        unfold sec
        by_cases a : (x 2).val < L
        · by_cases b : (x 2).val = L - 1
          · have e1 : (x 2).val + L * 1 = 2 * L - 1 := by omega
            have e2 : ¬ (x 2).val = 2 * L - 1 := by omega
            have e3 : ¬ (x 2).val < L - 1 := by omega
            rw [mul_one] at e1
            simp [a, e1, e2, e3]
          · have e1 : ¬ (x 2).val + L * 1 = 2 * L - 1 := by omega
            have e2 : ¬ (x 2).val = 2 * L - 1 := by omega
            have e3 : (x 2).val < L - 1 := by omega
            rw [mul_one] at e1
            simp [a, e1, e2, e3]
        · have e1 : ¬ (x 2).val - L = 2 * L - 1 := by omega
          by_cases b : (x 2).val = 2 * L - 1
          · rw [if_neg a, if_neg e1, if_pos b, if_neg a, if_pos (Or.inr b)]; simp
          · have e3 : ¬ (x 2).val < L - 1 := by omega
            simp only [a, e1, b, e3, if_false, or_self, mul_one]
            rw [pp]; simp
      · rw [if_neg h2, if_neg h2, ss h2, s2 _ (sec01 x)]; simp

/-! ### The fluxes -/

omit d in
/-- **The fluxes.** -/
def flx (w : ZMod L) (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : ℝ :=
  if (x 2).val < L then pv (rnd (st3 (2 * L)) (phs w c P) i j x) else -pv (rnd (st3 (2 * L)) (phs w c P) i j (x + L • st3 (2 * L) 2))

omit d in
lemma rnd_angle (φ : (Fin 3 → ZMod (2 * L)) → Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : (rnd (st3 (2 * L)) φ i j x : Real.Angle) = (φ x i : Real.Angle) + φ (x + st3 (2 * L) i) j - φ x j - φ (x + st3 (2 * L) j) i := by unfold rnd; push_cast; rfl

include h hΛ in
lemma rnd0 (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : rnd (st3 (2 * L)) (phs w c P) i j (x + L • st3 (2 * L) 0) - rnd (st3 (2 * L)) (phs w c P) i j x ∈ turns := by
  rw [turns_angle, Real.Angle.coe_sub, rnd_angle, rnd_angle]
  simp only [add_right_comm x (L • st3 (2 * L) 0), phs0 h hΛ d]
  by_cases hij : i = j
  · subst hij; abel
  · have e1 : ∀ {m k : Fin 3}, k ≠ m → (if k = 1 ∧ hf L ((x + st3 (2 * L) m) 1) = w then π else 0 : ℝ) = if k = 1 ∧ hf L (x 1) = w then π else 0 := fun {m k} hk => by
      by_cases h1 : k = 1
      · subst h1; rw [st3_ne hk]
      · simp [h1]
    rw [e1 (Ne.symm hij), e1 hij]; abel

omit h in
lemma rnd1 (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : rnd (st3 (2 * L)) (phs w c P) i j (x + L • st3 (2 * L) 1) = rnd (st3 (2 * L)) (phs w c P) i j x := by
  unfold rnd; simp only [add_right_comm x (L • st3 (2 * L) 1), phs1 d]

include h hΛ in
lemma rnd2 (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : rnd (st3 (2 * L)) (phs w c P) i j (x + L • st3 (2 * L) 2) + rnd (st3 (2 * L)) (phs w c P) i j x ∈ turns := by
  have sec01 : ∀ y : Fin 3 → ZMod (2 * L), ((π * sec y : ℝ) : Real.Angle) + ((π * sec y : ℝ) : Real.Angle) = 0 := fun y => by
    unfold sec; split_ifs
    · simp
    · rw [mul_one, ← Real.Angle.coe_add, ← two_mul]; exact Real.Angle.coe_two_pi
  rw [turns_angle, Real.Angle.coe_add, rnd_angle, rnd_angle]
  simp only [add_right_comm x (L • st3 (2 * L) 2), phs2 h hΛ d]
  rw [show x + st3 (2 * L) j + st3 (2 * L) i = x + st3 (2 * L) i + st3 (2 * L) j by abel]
  have h1 := sec01 (x + st3 (2 * L) i)
  have h2 := sec01 (x + st3 (2 * L) j)
  simp only [Real.Angle.coe_add]
  have e : ∀ a b c' d' : Real.Angle, ∀ p q r t : Real.Angle, -a + (p + q) + (-b + (q + r)) - (-c' + (p + t)) - (-d' + (t + r)) + (a + b - c' - d') = (q + q) - (t + t) := fun a b c' d' p q r t => by abel
  rw [e, h1, h2, sub_zero]

include h hΛ in
lemma flx_turns (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : flx w c P i j x - rnd (st3 (2 * L)) (phs w c P) i j x ∈ turns := by
  unfold flx; split_ifs
  · exact pv_turns _
  · have h1 := pv_turns (rnd (st3 (2 * L)) (phs w c P) i j (x + L • st3 (2 * L) 2))
    have h2 := turns.neg_mem (turns.add_mem h1 (rnd2 h hΛ d i j x))
    convert h2 using 1; ring

include h hΛ in
/-- One face of the straight slice near the layer. -/
lemma flx_face {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 9 / 20) (i j : Fin 3) :
    str (st3 (2 * L)) (c 0) P x j * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) j) i = E (-flx w c P i j x) (axg (P x)) * (str (st3 (2 * L)) (c 0) P x i * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) i) j) := by
  have q1 := pim_ure (st3 (2 * L)) h (hx.trans (by norm_num))
  have hx1 : ∀ k, |ure P (x + st3 (2 * L) k)| ≤ 1 / 2 := fun k => (ure_le (st3 (2 * L)) h hΛ hx k).trans (by norm_num)
  have n0 := ne_of_unit (Gam_unit (P := P) x)
  have hB : ∀ y, |ure P y| ≤ 1 / 2 → ∀ k, str (st3 (2 * L)) (c 0) P y k = (Gam P y)⁻¹ * E (phs w c P y k) qi * Gam P (y + st3 (2 * L) k) := fun y hy k => by
    rw [← (lnk_E h hΛ d hy k).2]; unfold lnk
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (ne_of_unit (Gam_unit _)), mul_one, inv_mul_cancel_left₀ (ne_of_unit (Gam_unit _))]
  have two : ∀ a b, str (st3 (2 * L)) (c 0) P x a * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) a) b = (Gam P x)⁻¹ * E (phs w c P x a + phs w c P (x + st3 (2 * L) a) b) qi * Gam P (x + st3 (2 * L) a + st3 (2 * L) b) := fun a b => by
    rw [hB x (hx.trans (by norm_num)), hB _ (hx1 a), qi_axis.E_add]
    simp only [mul_assoc]
    rw [mul_inv_cancel_left₀ (ne_of_unit (Gam_unit _))]
  have g1 : axg (P x) * (Gam P x)⁻¹ = (Gam P x)⁻¹ * qi := by
    rw [eq_inv_mul_iff_mul_eq₀ n0, ← mul_assoc, Gam_turn d q1, mul_inv_cancel_right₀ n0]
  rw [two, two, ← mul_assoc, ← mul_assoc, IsAxis.E_pass g1, show x + st3 (2 * L) j + st3 (2 * L) i = x + st3 (2 * L) i + st3 (2 * L) j by abel]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [← qi_axis.E_add]
  refine IsAxis.E_turns ?_
  have h1 := flx_turns h hΛ d i j x
  unfold rnd at h1
  convert h1 using 1; ring

include h hΛ in
lemma flx_le {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 9 / 20) (i j : Fin 3) : |flx w c P i j x| ≤ 2 * ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ := by
  have hn := axg_axis (pim_ure (st3 (2 * L)) h (hx.trans (by norm_num)))
  have h0 : |flx w c P i j x| ≤ π := by
    unfold flx; split_ifs
    · exact pv_le _
    · rw [abs_neg]; exact pv_le _
  have h1 : curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x = -((E (-flx w c P i j x) (axg (P x)) - 1) * (str (st3 (2 * L)) (c 0) P x i * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) i) j)) := by
    unfold curl; rw [flx_face h hΛ d hx i j]; noncomm_ring
  rw [h1, norm_neg, norm_mul, norm_mul, str_unit _ h hΛ, str_unit _ h hΛ, mul_one, mul_one]
  have := hn.E_small (a := -flx w c P i j x) (by rw [abs_neg]; exact h0)
  rwa [abs_neg] at this

include h hΛ in
/-- **The flux that ends in the layer**, for the straight slice of a loop. -/
theorem phases (hc : ∀ i j x, ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ ≤ 1 / 4) :
    (∀ x, |ure P x| ≤ 3 / 8 → ends (st3 (2 * L)) (flx w c P) x = 0) ∧ 8 * π ^ 2 ≤ |∑ x, ang (ure P x) * ends (st3 (2 * L)) (flx w c P) x| := by
  have hd : ∀ x, |ure P x| ≤ 3 / 8 → ends (st3 (2 * L)) (flx w c P) x = 0 := fun x hx => by
    have b0 : ∀ i j, |flx w c P i j x| ≤ 1 / 2 := fun i j => (flx_le h hΛ d (hx.trans (by norm_num)) i j).trans (by linarith [hc i j x])
    have b1 : ∀ i j k, |flx w c P i j (x + st3 (2 * L) k)| ≤ 1 / 2 := fun i j k => (flx_le h hΛ d ((ure_le (st3 (2 * L)) h hΛ hx k).trans (by norm_num)) i j).trans (by linarith [hc i j (x + st3 (2 * L) k)])
    have hsum : |ends (st3 (2 * L)) (flx w c P) x| ≤ 3 := by
      unfold ends
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (b0 0 1), abs_le.1 (b0 0 2), abs_le.1 (b0 1 2), abs_le.1 (b1 0 1 2), abs_le.1 (b1 0 2 1), abs_le.1 (b1 1 2 0)]
    have ht : ends (st3 (2 * L)) (flx w c P) x ∈ turns := by
      have h1 : ends (st3 (2 * L)) (flx w c P) x = ends (st3 (2 * L)) (fun i j y => flx w c P i j y - rnd (st3 (2 * L)) (phs w c P) i j y) x := by
        have := ends_rnd (st3 (2 * L)) (phs w c P) x
        unfold ends at this ⊢; linarith
      rw [h1]; unfold ends
      have t := flx_turns h hΛ d
      exact turns.add_mem (turns.sub_mem (turns.sub_mem (t _ _ _) (t _ _ _)) (turns.sub_mem (t _ _ _) (t _ _ _))) (turns.sub_mem (t _ _ _) (t _ _ _))
    obtain ⟨n, hn⟩ := mem_turns.1 ht
    have hn0 : n = 0 := by
      by_contra h0
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hsum
      nlinarith [pi_gt_three]
    rw [hn, hn0]; simp
  refine ⟨hd, odd_flux (φ := phs w c P) (w := w) (flx_turns h hΛ d) d.u0 d.u1 d.u2 (fun i j x => ?_) (fun i j x => ?_) (fun i j x => ?_) (fun x hx => hd x (hx.le.trans (by norm_num))) (fun x => ?_) fun x => ?_⟩
  · unfold flx
    rw [n3_ne L (by decide), add_right_comm x, pv_congr (rnd0 h hΛ d i j x), pv_congr (rnd0 h hΛ d i j (x + L • st3 (2 * L) 2))]
  · unfold flx
    rw [n3_ne L (by decide), add_right_comm x, rnd1 d, rnd1 d]
  · unfold flx
    by_cases h1 : (x 2).val < L
    · rw [if_neg (by rw [half_flip]; exact not_not.2 h1), if_pos h1, twice]
    · rw [if_pos ((half_flip x).2 h1), if_neg h1, neg_neg]
  · rw [turns_angle, Real.Angle.coe_sub, Real.Angle.coe_sub, phs0 h hΛ d]; simp
  · rw [phs1 d, sub_self]; exact turns.zero_mem

end phase

end RH.ClogLimit

end

#print axioms RH.ClogLimit.phases
#print axioms RH.ClogLimit.flx_face
