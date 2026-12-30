import Vendor.Whole.Dec29.FractalFabric.Push

/-!
# Near the layer everything turns about one axis

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

The first slice of a loop is made straight where the turn is far from `±1`: there each link carries the axis at one end into the axis at the other (`str_pass`). Away from the layer nothing is touched. The straight path `lin` turns each link steadily about its axis, by the change of the angle.

* `str_curl`: the straight slice has at most eight times the curl, and `320` times the square of the nearness.
* `lin_close`, `lin_near`, `lin_curl`, `lin_step`: the straight path closes with the pushed turn, stays near, keeps its curl, and moves by `lam/L` at each step.
* **`loop_charge`**: so the charge of the loop is that of the straight path, up to the bounds of `Push.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real

/-! ## A cut-off -/

/-- `1` up to a half, `0` from five eighths. -/
def bump (u : ℝ) : ℝ := max 0 (min 1 (5 - 8 * |u|))

lemma bump_mem (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma bump_one {u : ℝ} (h : |u| ≤ 1 / 2) : bump u = 1 := by unfold bump; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
lemma bump_zero {u : ℝ} (h : 5 / 8 ≤ |u|) : bump u = 0 := by unfold bump; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
lemma bump_lip (u v : ℝ) : |bump u - bump v| ≤ 8 * |u - v| := by
  unfold bump
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [show 5 - 8 * |u| - (5 - 8 * |v|) = -(8 * (|u| - |v|)) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) (by norm_num)

open Classical in
/-- The axis, or `1` where there is none. -/
def axg (p : Q) : Q := if pim p = 0 then 1 else ax p

lemma axg_unit (p : Q) : ‖axg p‖ = 1 := by
  unfold axg; split_ifs with h
  · exact norm_one
  · exact (ax_axis h).unit

lemma axg_axis {p : Q} (h : pim p ≠ 0) : IsAxis (axg p) := by unfold axg; rw [if_neg h]; exact ax_axis h

/-- The pushed turn is a rotation about the axis by the angle of the layer. -/
lemma rho_E {p : Q} (hp : ‖p‖ = 1) (h : pim p ≠ 0) : rho p = E (ang p.re) (axg p) := by
  rcases le_total (|p.re|) (1 / 4) with h1 | h1
  · rw [rho_layer hp h1]; unfold axg; rw [if_neg h]
  · rcases le_abs.1 h1 with h2 | h2
    · rw [rho_far_hi h2, ang_hi h2, IsAxis.E_zero]
    · have h3 : p.re ≤ -(1 / 4) := by linarith
      rw [rho_far_lo h3, ang_lo h3]; unfold E; simp

section straight

variable {T : Type*} [AddCommGroup T] [Fintype T] (s : Fin 3 → T) {L : ℕ} [NeZero L]

variable (A : T → Fin 3 → Q) (P : T → Q)

/-- The real part of the turn. -/
def ure (x : T) : ℝ := (P x).re

/-- The slice, half way to its picture under the axes, near the layer. -/
def smid : T → Fin 3 → Q := fun x k => A x k + (bump (ure P x) / 2) • (gauge s (fun x => axg (P x)) A x k - A x k)

/-- **The straight slice.** -/
def str : T → Fin 3 → Q := fun x k => nrm (smid s A P x k)

/-- By how much the angle falls along a link. -/
def fall (x : T) (k : Fin 3) : ℝ := ang (ure P x) - ang (ure P (x + s k))

variable (L) in
/-- **The straight path.** -/
def lin : ℕ → T → Fin 3 → Q := fun t x k => E ((t : ℝ) / L * fall s P x k) (axg (P x)) * str s A P x k

variable {A P} {c : ℕ → T → Fin 3 → Q} {lam : T → ℝ} {Λ : ℝ} (h : Loop s L c P lam Λ) (hΛ : Λ ≤ 1 / 1500)
include h

omit [Fintype T] [NeZero L] in
lemma ure_step (x : T) (k : Fin 3) : |ure P x - ure P (x + s k)| ≤ lam x := by
  have hA := ne_of_unit (h.cu 0 x k)
  have h1 := h.turn s x k
  have e1 : P x * c 0 x k - c 0 x k * P (x + s k) = (P x - c 0 x k * P (x + s k) * (c 0 x k)⁻¹) * c 0 x k := by rw [sub_mul, inv_mul_cancel_right₀ hA]
  rw [e1, norm_mul, h.cu, mul_one] at h1
  have h2 := re_lip (P x) (c 0 x k * P (x + s k) * (c 0 x k)⁻¹)
  rw [re_conj hA] at h2
  exact h2.trans h1

include hΛ

omit [Fintype T] [NeZero L] in
lemma ure_near (x : T) (k : Fin 3) : |ure P x - ure P (x + s k)| ≤ 1 / 1500 := (ure_step s h x k).trans ((h.small x).trans hΛ)

omit [Fintype T] [NeZero L] in
lemma ure_le {a : ℝ} {x : T} (hx : |ure P x| ≤ a) (k : Fin 3) : |ure P (x + s k)| ≤ a + 1 / 1500 := by
  have h1 := ure_near s h hΛ x k
  have h2 := abs_sub_abs_le_abs_sub (ure P (x + s k)) (ure P x)
  rw [abs_sub_comm] at h2; linarith

omit [Fintype T] [NeZero L] in
lemma ure_ge {a : ℝ} {x : T} {k : Fin 3} (hx : |ure P (x + s k)| ≤ a) : |ure P x| ≤ a + 1 / 1500 := by
  have h1 := ure_near s h hΛ x k
  have h2 := abs_sub_abs_le_abs_sub (ure P x) (ure P (x + s k)); linarith

omit [Fintype T] [NeZero L] hΛ in
lemma pim_ure {x : T} (hx : |ure P x| ≤ 7 / 8) : pim (P x) ≠ 0 := pim_ne (h.pu x) hx

omit [Fintype T] [NeZero L] in
/-- The picture under the axes is near, where there is an axis. -/
lemma axis_near {x : T} (hx : |ure P x| ≤ 3 / 4) (k : Fin 3) : ‖gauge s (fun x => axg (P x)) (c 0) x k - c 0 x k‖ ≤ 5 * lam x := by
  have hx' := ure_le s h hΛ hx k
  have p1 := pim_ure s h (hx.trans (by norm_num))
  have p2 : pim (P (x + s k)) ≠ 0 := pim_ure s h (hx'.trans (by norm_num))
  have hA := ne_of_unit (h.cu 0 x k)
  have e1 : gauge s (fun x => axg (P x)) (c 0) x k - c 0 x k = (axg (P x) - c 0 x k * axg (P (x + s k)) * (c 0 x k)⁻¹) * c 0 x k * (axg (P (x + s k)))⁻¹ := by
    unfold gauge
    rw [sub_mul, inv_mul_cancel_right₀ hA, sub_mul, mul_assoc (c 0 x k), mul_inv_cancel₀ (ne_of_unit (axg_unit _)), mul_one]
  have e2 : P x * c 0 x k - c 0 x k * P (x + s k) = (P x - c 0 x k * P (x + s k) * (c 0 x k)⁻¹) * c 0 x k := by rw [sub_mul, inv_mul_cancel_right₀ hA]
  have h1 := h.turn s x k
  rw [e2, norm_mul, h.cu, mul_one] at h1
  rw [e1, norm_mul, norm_mul, norm_inv, h.cu, axg_unit, inv_one, mul_one, mul_one]
  unfold axg
  rw [if_neg p1, if_neg p2, ← ax_conj (h.cu 0 x k)]
  refine (ax_near (h.pu x) (hx.trans (by norm_num)) ?_).trans (by linarith)
  rw [pim_conj hA]
  exact mul_ne_zero (mul_ne_zero hA p2) (inv_ne_zero hA)

omit [Fintype T] in
lemma smid_near (x : T) (k : Fin 3) : ‖smid s (c 0) P x k - c 0 x k‖ ≤ 5 / 2 * lam x := by
  have l0 := h.lam_nonneg s x
  unfold smid
  rw [add_sub_cancel_left, norm_smul]
  rcases le_total (|ure P x|) (5 / 8) with hx | hx
  · have hb := bump_mem (ure P x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ 1 / 2 * (5 * lam x) := mul_le_mul (by linarith) (axis_near s h hΛ (hx.trans (by norm_num)) k) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [bump_zero hx]; simp; linarith

omit [Fintype T] in
lemma smid_norm (x : T) (k : Fin 3) : 1 / 2 ≤ ‖smid s (c 0) P x k‖ ∧ |1 - ‖smid s (c 0) P x k‖| ≤ 5 / 2 * lam x := by
  have h1 := smid_near s h hΛ x k
  have h2 := abs_norm_sub_norm_le (c 0 x k) (smid s (c 0) P x k)
  rw [h.cu, norm_sub_rev] at h2
  have h3 := h2.trans h1
  exact ⟨by linarith [(abs_le.1 h3).2, h.small x], h3⟩

omit [Fintype T] in
lemma smid_ne (x : T) (k : Fin 3) : smid s (c 0) P x k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (smid_norm s h hΛ x k).1)

omit [Fintype T] in
lemma str_unit (x : T) (k : Fin 3) : ‖str s (c 0) P x k‖ = 1 := norm_nrm (smid_ne s h hΛ x k)

omit [Fintype T] in
lemma str_near (x : T) (k : Fin 3) : ‖str s (c 0) P x k - c 0 x k‖ ≤ 5 * lam x := by
  have h1 := smid_near s h hΛ x k
  have h2 := (smid_norm s h hΛ x k).2
  have h3 : ‖str s (c 0) P x k - smid s (c 0) P x k‖ = |1 - ‖smid s (c 0) P x k‖| := by
    have e1 : str s (c 0) P x k - smid s (c 0) P x k = (1 - ‖smid s (c 0) P x k‖) • str s (c 0) P x k := by
      have := nrm_smul (smid_ne s h hΛ x k)
      rw [sub_smul, one_smul]; unfold str; rw [this]
    rw [e1, norm_smul, str_unit s h hΛ, mul_one, Real.norm_eq_abs]
  rw [show str s (c 0) P x k - c 0 x k = (str s (c 0) P x k - smid s (c 0) P x k) + (smid s (c 0) P x k - c 0 x k) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [h3]; linarith

omit [Fintype T] in
/-- The curl of the slice, half way to its picture. -/
lemma smid_curl (i j : Fin 3) (x : T) : ‖curl s (smid s (c 0) P) i j x‖ ≤ 2 * ‖curl s (c 0) i j x‖ + 80 * wide s lam x ^ 2 := by
  have l0 := h.lam_nonneg s
  have w0 := wide_nonneg s l0 x
  have lw := lam_wide s l0 x
  have nA := norm_nonneg (curl s (c 0) i j x)
  rcases le_total (|ure P x|) (2 / 3) with hx | hx
  · set D : T → Fin 3 → Q := fun x k => gauge s (fun x => axg (P x)) (c 0) x k - c 0 x k with hD
    have hx1 : ∀ k, |ure P (x + s k)| ≤ 3 / 4 := fun k => (ure_le s h hΛ hx k).trans (by norm_num)
    have d0 : ∀ k, ‖D x k‖ ≤ 5 * wide s lam x := fun k => (axis_near s h hΛ (hx.trans (by norm_num)) k).trans (by linarith [lw.1])
    have d1 : ∀ m k, ‖D (x + s m) k‖ ≤ 5 * wide s lam x := fun m k => (axis_near s h hΛ (hx1 m) k).trans (by linarith [lw.2 m])
    have id : curl s (smid s (c 0) P) i j x = curl s (c 0) i j x + (bump (ure P x) / 2) • (curl s (gauge s (fun x => axg (P x)) (c 0)) i j x - curl s (c 0) i j x - curl s D i j x) +
        (((bump (ure P (x + s i)) - bump (ure P x)) / 2) • (c 0 x i * D (x + s i) j) - ((bump (ure P (x + s j)) - bump (ure P x)) / 2) • (c 0 x j * D (x + s j) i)) +
        ((bump (ure P x) / 2 * (bump (ure P (x + s i)) / 2)) • (D x i * D (x + s i) j) - (bump (ure P x) / 2 * (bump (ure P (x + s j)) / 2)) • (D x j * D (x + s j) i)) := by
      unfold curl smid
      simp only [hD, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      module
    have b0 := bump_mem (ure P x)
    have bd : ∀ k, |(bump (ure P (x + s k)) - bump (ure P x)) / 2| ≤ 4 * wide s lam x := fun k => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have q1 := bump_lip (ure P (x + s k)) (ure P x)
      rw [abs_sub_comm (ure P (x + s k))] at q1
      linarith [ure_step s h x k, lw.1]
    have bb : ∀ k, |bump (ure P x) / 2 * (bump (ure P (x + s k)) / 2)| ≤ 1 / 4 := fun k => by
      have b1 := bump_mem (ure P (x + s k))
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have g1 : ‖curl s (gauge s (fun x => axg (P x)) (c 0)) i j x‖ = ‖curl s (c 0) i j x‖ := by
      rw [curl_gauge s fun x => ne_of_unit (axg_unit (P x)), norm_mul, norm_mul, norm_inv, axg_unit, axg_unit]; norm_num
    have g2 : ‖curl s D i j x‖ ≤ 50 * wide s lam x ^ 2 := by
      refine (curl_le s D i j x).trans ?_
      calc _ ≤ 5 * wide s lam x * (5 * wide s lam x) + 5 * wide s lam x * (5 * wide s lam x) := add_le_add (mul_le_mul (d0 i) (d1 i j) (norm_nonneg _) (by positivity)) (mul_le_mul (d0 j) (d1 j i) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have t1 : ‖(bump (ure P x) / 2) • (curl s (gauge s (fun x => axg (P x)) (c 0)) i j x - curl s (c 0) i j x - curl s D i j x)‖ ≤ 1 / 2 * (2 * ‖curl s (c 0) i j x‖ + 50 * wide s lam x ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by norm_num)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by rw [g1]; linarith)) g2)
    have t2 : ∀ m k : Fin 3, ‖((bump (ure P (x + s m)) - bump (ure P x)) / 2) • (c 0 x m * D (x + s m) k)‖ ≤ 20 * wide s lam x ^ 2 := fun m k => by
      rw [norm_smul, Real.norm_eq_abs, norm_mul, h.cu, one_mul]
      calc _ ≤ 4 * wide s lam x * (5 * wide s lam x) := mul_le_mul (bd m) (d1 m k) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t3 : ∀ m k : Fin 3, ‖(bump (ure P x) / 2 * (bump (ure P (x + s m)) / 2)) • (D x m * D (x + s m) k)‖ ≤ 25 / 4 * wide s lam x ^ 2 := fun m k => by
      rw [norm_smul, Real.norm_eq_abs, norm_mul]
      calc _ ≤ 1 / 4 * (5 * wide s lam x * (5 * wide s lam x)) := mul_le_mul (bb m) (mul_le_mul (d0 m) (d1 m k) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
        _ = _ := by ring
    rw [id]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl t1)) ((norm_sub_le _ _).trans (add_le_add (t2 i j) (t2 j i))))) ((norm_sub_le _ _).trans (add_le_add (t3 i j) (t3 j i)))).trans ?_)
    nlinarith [sq_nonneg (wide s lam x)]
  · have hx1 : ∀ k, 5 / 8 ≤ |ure P (x + s k)| := fun k => by
      by_contra hc
      have := ure_ge s h hΛ (x := x) (k := k) (not_le.1 hc).le
      linarith
    have e0 : ∀ k, smid s (c 0) P x k = c 0 x k := fun k => by unfold smid; rw [bump_zero (by linarith)]; simp
    have e1 : ∀ m k, smid s (c 0) P (x + s m) k = c 0 (x + s m) k := fun m k => by unfold smid; rw [bump_zero (hx1 m)]; simp
    have : curl s (smid s (c 0) P) i j x = curl s (c 0) i j x := by unfold curl; rw [e0, e0, e1, e1]
    rw [this]; nlinarith [sq_nonneg (wide s lam x)]

omit [Fintype T] in
/-- **The curl of the straight slice.** -/
lemma str_curl (i j : Fin 3) (x : T) : ‖curl s (str s (c 0) P) i j x‖ ≤ 8 * ‖curl s (c 0) i j x‖ + 320 * wide s lam x ^ 2 := by
  have h1 := curl_nrm s (smid_ne s h hΛ) i j x
  have h2 : (1 / 16 : ℝ) ≤ ‖smid s (c 0) P x i‖ * ‖smid s (c 0) P (x + s i) j‖ * (‖smid s (c 0) P x j‖ * ‖smid s (c 0) P (x + s j) i‖) := by
    calc (1 / 16 : ℝ) = 1 / 2 * (1 / 2) * (1 / 2 * (1 / 2)) := by norm_num
      _ ≤ _ := by gcongr <;> exact (smid_norm s h hΛ _ _).1
  have h3 : ‖curl s (str s (c 0) P) i j x‖ ^ 2 ≤ (4 * ‖curl s (smid s (c 0) P) i j x‖) ^ 2 := by
    have := (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖curl s (str s (c 0) P) i j x‖)).trans h1
    nlinarith
  have h4 := le_of_sq_le_sq h3 (by positivity)
  linarith [smid_curl s h hΛ i j x]

omit [Fintype T] in
/-- **Near the layer each link of the straight slice carries the axis along.** -/
lemma str_pass {x : T} (hx : |ure P x| ≤ 1 / 2) (k : Fin 3) : axg (P x) * str s (c 0) P x k = str s (c 0) P x k * axg (P (x + s k)) := by
  have hx' := ure_le s h hΛ hx k
  have p1 := axg_axis (pim_ure s h (hx.trans (by norm_num)))
  have p2 := axg_axis (pim_ure s h (x := x + s k) (hx'.trans (by norm_num)))
  set n := axg (P x) with hn
  set n' := axg (P (x + s k)) with hn'
  have h1 : smid s (c 0) P x k = (1 / 2 : ℝ) • (c 0 x k + n * c 0 x k * n'⁻¹) := by
    unfold smid gauge; rw [bump_one hx]; module
  have h2 : n * smid s (c 0) P x k = smid s (c 0) P x k * n' := by
    rw [h1, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, inv_mul_cancel_right₀ p2.ne, p2.inv, ← mul_assoc, ← mul_assoc, p1.sq]
    congr 1; noncomm_ring
  unfold str nrm
  rw [mul_smul_comm, smul_mul_assoc, h2]

/-! ## The straight path -/

omit [Fintype T] [NeZero L] in
/-- Away from the layer the angle does not fall. -/
lemma fall_zero {x : T} {k : Fin 3} (hx : 1 / 4 ≤ |ure P x|) (hx' : 1 / 4 ≤ |ure P (x + s k)|) : fall s P x k = 0 ∧ rho (P x) = rho (P (x + s k)) ∧ (rho (P x) = 1 ∨ rho (P x) = -1) := by
  have h1 := abs_le.1 (ure_near s h hΛ x k)
  unfold fall
  rcases le_abs.1 hx with a | a <;> rcases le_abs.1 hx' with b | b
  · exact ⟨by rw [ang_hi a, ang_hi b, sub_zero], by rw [rho_far_hi a, rho_far_hi b], Or.inl (rho_far_hi a)⟩
  · linarith [h1.2]
  · linarith [h1.1]
  · have a' : ure P x ≤ -(1 / 4) := by linarith
    have b' : ure P (x + s k) ≤ -(1 / 4) := by linarith
    exact ⟨by rw [ang_lo a', ang_lo b', sub_self], by rw [rho_far_lo a', rho_far_lo b'], Or.inr (rho_far_lo a')⟩

omit [Fintype T] [NeZero L] in
/-- Where the angle falls, the layer is near. -/
lemma fall_near {x : T} {k : Fin 3} (hf : fall s P x k ≠ 0) : |ure P x| ≤ 3 / 8 := by
  by_contra hc
  have hc' := not_le.1 hc
  refine hf (fall_zero s h hΛ (by linarith) ?_).1
  by_contra hd
  have := ure_ge s h hΛ (x := x) (k := k) (not_le.1 hd).le
  linarith

omit [Fintype T] [NeZero L] hΛ in
lemma fall_le (x : T) (k : Fin 3) : |fall s P x k| ≤ 7 * lam x := (ang_lip _ _).trans (by linarith [ure_step s h x k])

omit [Fintype T] [NeZero L] in
lemma E_fall (a : ℝ) (x : T) (k : Fin 3) : ‖E (a * fall s P x k) (axg (P x)) - 1‖ ≤ |a| * (7 * lam x) ∧ ‖E (a * fall s P x k) (axg (P x))‖ = 1 := by
  by_cases hf : fall s P x k = 0
  · rw [hf, mul_zero, IsAxis.E_zero, sub_self, norm_zero, norm_one]
    exact ⟨mul_nonneg (abs_nonneg _) (by linarith [(norm_nonneg _).trans (h.near 0 (Nat.zero_le _) x 0)]), rfl⟩
  · have hn := axg_axis (pim_ure s h ((fall_near s h hΛ hf).trans (by norm_num)))
    refine ⟨(hn.E_near _).trans ?_, hn.E_unit _⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (fall_le s h x k) (abs_nonneg _)

omit [Fintype T] in
lemma lin_near {t : ℕ} (ht : t ≤ L) (x : T) (k : Fin 3) : ‖lin s L (c 0) P t x k - c 0 x k‖ ≤ 320 * lam x := by
  have h1 : lin s L (c 0) P t x k - c 0 x k = (E ((t : ℝ) / L * fall s P x k) (axg (P x)) - 1) * str s (c 0) P x k + (str s (c 0) P x k - c 0 x k) := by unfold lin; noncomm_ring
  have l0 := h.lam_nonneg s x
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, str_unit s h hΛ, mul_one]
  have h2 := (E_fall s h hΛ ((t : ℝ) / L) x k).1
  rw [abs_of_nonneg (frac ht).1] at h2
  have h3 : (t : ℝ) / L * (7 * lam x) ≤ 1 * (7 * lam x) := mul_le_mul_of_nonneg_right (frac ht).2 (by linarith)
  linarith [str_near s h hΛ x k]

omit [Fintype T] in
lemma lin_step (t : ℕ) (x : T) (k : Fin 3) : ‖lin s L (c 0) P t x k - lin s L (c 0) P (t + 1) x k‖ ≤ 320 * (wide s lam x / L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have l0 := h.lam_nonneg s x
  have h1 : lin s L (c 0) P t x k - lin s L (c 0) P (t + 1) x k = -(E ((t : ℝ) / L * fall s P x k) (axg (P x)) * (E (1 / L * fall s P x k) (axg (P x)) - 1) * str s (c 0) P x k) := by
    have e1 : (((t + 1 : ℕ) : ℝ) / L * fall s P x k) = (t : ℝ) / L * fall s P x k + 1 / L * fall s P x k := by push_cast; ring
    unfold lin
    rw [e1]
    have e2 : E ((t : ℝ) / L * fall s P x k + 1 / L * fall s P x k) (axg (P x)) = E ((t : ℝ) / L * fall s P x k) (axg (P x)) * E (1 / L * fall s P x k) (axg (P x)) := by
      by_cases hf : fall s P x k = 0
      · simp only [hf, mul_zero, add_zero, IsAxis.E_zero, one_mul]
      · exact (axg_axis (pim_ure s h ((fall_near s h hΛ hf).trans (by norm_num)))).E_add _ _
    rw [e2]; noncomm_ring
  rw [h1, norm_neg, norm_mul, norm_mul, str_unit s h hΛ, (E_fall s h hΛ _ x k).2, one_mul, mul_one]
  have h2 := (E_fall s h hΛ (1 / L) x k).1
  rw [abs_of_pos (by positivity)] at h2
  refine h2.trans ?_
  have := (lam_wide s (h.lam_nonneg s) x).1
  calc 1 / (L : ℝ) * (7 * lam x) ≤ 1 / L * (320 * wide s lam x) := by gcongr <;> linarith
    _ = _ := by ring

omit [Fintype T] h hΛ in
lemma lin_zero (A : T → Fin 3 → Q) (P : T → Q) : lin s L A P 0 = str s A P := by funext x k; unfold lin; simp [IsAxis.E_zero]

omit [Fintype T] in
/-- **The straight path closes with the pushed turn.** -/
lemma lin_close : lin s L (c 0) P L = gauge s (fun x => rho (P x)) (lin s L (c 0) P 0) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [lin_zero]
  funext x k
  unfold lin gauge
  rw [div_self hL, one_mul]
  by_cases h1 : 1 / 4 ≤ |ure P x| ∧ 1 / 4 ≤ |ure P (x + s k)|
  · obtain ⟨a, b, d⟩ := fall_zero s h hΛ h1.1 h1.2
    rw [a, IsAxis.E_zero, one_mul]
    show _ = rho (P x) * _ * (rho (P (x + s k)))⁻¹
    rw [← b]
    rcases d with d | d <;> rw [d] <;> simp
  · have h2 : |ure P x| ≤ 1 / 2 := by
      rcases not_and_or.1 h1 with h3 | h3
      · linarith [not_le.1 h3]
      · linarith [ure_ge s h hΛ (x := x) (k := k) (not_le.1 h3).le]
    have p1 := pim_ure s h (h2.trans (by norm_num))
    have p2 := pim_ure s h (x := x + s k) ((ure_le s h hΛ h2 k).trans (by norm_num))
    show _ = rho (P x) * _ * (rho (P (x + s k)))⁻¹
    rw [rho_E (h.pu _) p1, rho_E (h.pu _) p2, (axg_axis p2).E_inv, mul_assoc, ← IsAxis.E_pass (str_pass s h hΛ h2 k), ← mul_assoc, ← (axg_axis p1).E_add]
    rfl

omit [Fintype T] in
/-- One face of the straight path, near the layer: the face of the straight slice, turned. -/
lemma lin_face {x : T} (hx : |ure P x| ≤ 9 / 20) (t : ℕ) (i j : Fin 3) : lin s L (c 0) P t x i * lin s L (c 0) P t (x + s i) j =
    E ((t : ℝ) / L * (ang (ure P x) - ang (ure P (x + s i + s j)))) (axg (P x)) * (str s (c 0) P x i * str s (c 0) P (x + s i) j) := by
  have p1 := axg_axis (pim_ure s h (hx.trans (by norm_num)))
  unfold lin
  rw [mul_assoc, ← mul_assoc (str s (c 0) P x i), ← IsAxis.E_pass (str_pass s h hΛ (hx.trans (by norm_num)) i), ← mul_assoc, ← mul_assoc, ← p1.E_add, mul_assoc]
  congr 2
  unfold fall; ring

omit [Fintype T] in
lemma lin_curl {t : ℕ} (i j : Fin 3) (x : T) : ‖curl s (lin s L (c 0) P t) i j x‖ = ‖curl s (str s (c 0) P) i j x‖ := by
  rcases le_total (|ure P x|) (9 / 20) with hx | hx
  · have h1 : curl s (lin s L (c 0) P t) i j x = E ((t : ℝ) / L * (ang (ure P x) - ang (ure P (x + s i + s j)))) (axg (P x)) * curl s (str s (c 0) P) i j x := by
      unfold curl
      rw [lin_face s h hΛ hx, lin_face s h hΛ hx, show x + s j + s i = x + s i + s j by abel]
      exact (mul_sub _ _ _).symm
    rw [h1, norm_mul, (axg_axis (pim_ure s h (hx.trans (by norm_num)))).E_unit, one_mul]
  · have z0 : ∀ k, fall s P x k = 0 := fun k => by
      by_contra hf; linarith [fall_near s h hΛ hf]
    have z1 : ∀ m k, fall s P (x + s m) k = 0 := fun m k => by
      by_contra hf; linarith [ure_ge s h hΛ (x := x) (k := m) (fall_near s h hΛ hf)]
    congr 1
    unfold curl lin
    simp only [z0, z1, mul_zero, IsAxis.E_zero, one_mul]

/-- **The charge of a loop is that of its straight path**, up to small terms. -/
theorem loop_charge : |charge (stT s L) (fld (lin s L (c 0) P) (fun x => rho (P x))) - charge (stT s L) (fld c P)| ≤
    10 ^ 6 * (243 * (540 * Λ) * ∑ z : T × ZMod L, reg s 300000 c P lam z + 324 * seam (L := L) (reg s 300000 c P lam)) := by
  have l0 := h.lam_nonneg s
  have Λ0 : 0 ≤ Λ := (l0 0).trans (h.small 0)
  have mono : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 300000 → ∀ z : T × ZMod L, reg s κ c P lam z ≤ reg s 300000 c P lam z := fun κ h0 h1 z => by
    unfold reg
    have n1 : 0 ≤ first s c z.1 + wide s lam z.1 ^ 4 + wide s lam z.1 ^ 2 / (L : ℝ) ^ 2 := by
      have : 0 ≤ first s c z.1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      positivity
    gcongr
  have ms : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 300000 → seam (L := L) (reg s κ c P lam) ≤ seam (L := L) (reg s 300000 c P lam) := fun κ h0 h1 => by
    unfold seam
    exact add_le_add (add_le_add (sum_le_sum fun x _ => mono κ h0 h1 _) (sum_le_sum fun x _ => mono κ h0 h1 _)) (sum_le_sum fun x _ => mono κ h0 h1 _)
  have h1 := stage_one s h (hΛ.trans (by norm_num))
  have h2 := stage_two s h (d := lin s L (c 0) P) (lin_close s h hΛ) (κ := 320) (by norm_num) (by linarith) (fun t ht x k => lin_near s h hΛ ht x k)
    (fun t _ i j x => by
      rw [lin_curl s h hΛ]
      have := str_curl s h hΛ i j x
      linarith [norm_nonneg (curl s (c 0) i j x)]) (fun t _ x k => lin_step s h hΛ t x k)
  have a1 := mono 3100 (by norm_num) (by norm_num)
  have a2 := mono (3100 + 320 + 2 * (38 + 320) ^ 2) (by norm_num) (by norm_num)
  have b1 := ms 3100 (by norm_num) (by norm_num)
  have b2 := ms (3100 + 320 + 2 * (38 + 320) ^ 2) (by norm_num) (by norm_num)
  have s1 := sum_le_sum fun (z : T × ZMod L) (_ : z ∈ univ) => a1 z
  have s2 := sum_le_sum fun (z : T × ZMod L) (_ : z ∈ univ) => a2 z
  have t0 := abs_sub_le (charge (stT s L) (fld (lin s L (c 0) P) (fun x => rho (P x)))) (charge (stT s L) (fld (cr s L c P 1) (fun x => rho (P x)))) (charge (stT s L) (fld c P))
  refine t0.trans ((add_le_add h2 h1).trans ?_)
  have q1 : 243 * (182 * Λ) * ∑ z : T × ZMod L, reg s 3100 c P lam z ≤ 243 * (182 * Λ) * ∑ z : T × ZMod L, reg s 300000 c P lam z := by gcongr
  have q2 : 243 * ((38 + 320) * Λ) * ∑ z : T × ZMod L, reg s (3100 + 320 + 2 * (38 + 320) ^ 2) c P lam z ≤ 243 * ((38 + 320) * Λ) * ∑ z : T × ZMod L, reg s 300000 c P lam z := by gcongr
  linarith

end straight

end RH.ClogLimit

end

#print axioms RH.ClogLimit.str_curl
#print axioms RH.ClogLimit.loop_charge
