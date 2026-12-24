import Vendor.Whole.Dec23.RotorGap.Cells

/-!
# The cost of the family of cell functions

`fam_bound`: on an annulus `N < rad < 2N` with couplings at most `β`, the response to the commutator form of the functions
`fam pos N i`, `i` over the cells of the scales `1, 2, …, 2^{n-1} ≤ N`, is at most
`121500 β n + 125 β (8 · 127545840 β n + 944784 · 4^n / N²)` times the partition function: linear in the number `n` of scales once `N` is
large.

The matrix of the gradients at two couplings is a sum over the scales; the scale `2^j` contributes at most `324 · 2^j / N²`, and
nothing when the couplings are farther apart than `4 N / 2^j` (`norm_Tf_le`).

Why it is here: it is the upper half of the estimate of the response of an annulus.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Finset RH.RotorLeeYang

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {β : ℝ} {M : Finset V} {pos : V → ℤ × ℤ} {N : ℕ}

theorem wS_mono' (hJ : ∀ x y, 0 ≤ J x y) {φ ψ : V → V → ℝ} (h : ∀ x y, x ≠ y → J x y ≠ 0 → φ x y ≤ ψ x y) : wS J φ ≤ wS J ψ := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · rw [if_neg hxy, if_neg hxy]
    by_cases hJ0 : J x y = 0
    · simp [hJ0]
    · exact mul_le_mul_of_nonneg_left (h x y hxy hJ0) (div_nonneg (hJ x y) two_pos.le)

theorem cell_near {j : ℕ} {q : ℤ × ℤ} {v : V} (h : cell pos N j q v ≠ 0) :
    |2 ^ j * ((pos v).1 : ℝ) / N - q.1| < 1 ∧ |2 ^ j * ((pos v).2 : ℝ) / N - q.2| < 1 := by
  constructor
  · by_contra hc; exact h (by rw [cell, win_eq_zero (not_lt.1 hc), zero_mul])
  · by_contra hc; exact h (by rw [cell, win_eq_zero (not_lt.1 hc), mul_zero])

theorem grd_fam_ne {j : ℕ} {q : ℤ × ℤ} {x y : V} (h : grd (fam pos N (j, q)) x y ≠ 0) : cell pos N j q x ≠ 0 ∨ cell pos N j q y ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (by simp [grd, fam, hc.1, hc.2])

/-- Two couplings that meet the same cell of the scale `2^j` are within `4 N / 2^j`. -/
theorem near_of_cell (hN : 1 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N) {q : ℤ × ℤ} {x y z w : V}
    (hxy : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) (hzw : |(pos z).1 - (pos w).1| ≤ 1 ∧ |(pos z).2 - (pos w).2| ≤ 1)
    (h1 : grd (fam pos N (j, q)) x y ≠ 0) (h2 : grd (fam pos N (j, q)) z w ≠ 0) : z ∈ boxAt pos (pos x) (4 * N / 2 ^ j) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hj' : (1 : ℝ) ≤ N / 2 ^ j := (one_le_div h2j).2 (by exact_mod_cast hj)
  have aux : ∀ a a' b b' c : ℤ, |a - a'| ≤ 1 → |b - b'| ≤ 1 → |2 ^ j * (a' : ℝ) / N - c| < 1 → |2 ^ j * (b' : ℝ) / N - c| < 1 →
      |(b : ℝ) - a| ≤ 4 * N / 2 ^ j := by
    intro a a' b b' c ha hb h3 h4
    have ha' : |(a : ℝ) - a'| ≤ 1 := by exact_mod_cast ha
    have hb' : |(b : ℝ) - b'| ≤ 1 := by exact_mod_cast hb
    have h5 : |2 ^ j * (b' : ℝ) / N - 2 ^ j * (a' : ℝ) / N| < 2 := by
      rw [abs_lt] at *; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have h6 : |(b' : ℝ) - a'| < 2 * (N / 2 ^ j) := by
      have e : 2 ^ j * (b' : ℝ) / N - 2 ^ j * (a' : ℝ) / N = ((b' : ℝ) - a') / (N / 2 ^ j) := by field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N / 2 ^ j), div_lt_iff₀ (by positivity)] at h5
      exact h5
    have e2 : 4 * (N : ℝ) / 2 ^ j = 4 * (N / 2 ^ j) := by ring
    rw [e2]
    rw [abs_le] at ha' hb' ⊢
    rw [abs_lt] at h6
    constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2, h6.1, h6.2]
  have hxx : |(pos x).1 - (pos x).1| ≤ 1 ∧ |(pos x).2 - (pos x).2| ≤ 1 := by simp
  have hzz : |(pos z).1 - (pos z).1| ≤ 1 ∧ |(pos z).2 - (pos z).2| ≤ 1 := by simp
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases grd_fam_ne h1 with g1 | g1 <;> rcases grd_fam_ne h2 with g2 | g2 <;> have c1 := cell_near g1 <;> have c2 := cell_near g2
  · exact ⟨aux _ _ _ _ _ hxx.1 hzz.1 c1.1 c2.1, aux _ _ _ _ _ hxx.2 hzz.2 c1.2 c2.2⟩
  · exact ⟨aux _ _ _ _ _ hxx.1 hzw.1 c1.1 c2.1, aux _ _ _ _ _ hxx.2 hzw.2 c1.2 c2.2⟩
  · exact ⟨aux _ _ _ _ _ hxy.1 hzz.1 c1.1 c2.1, aux _ _ _ _ _ hxy.2 hzz.2 c1.2 c2.2⟩
  · exact ⟨aux _ _ _ _ _ hxy.1 hzw.1 c1.1 c2.1, aux _ _ _ _ _ hxy.2 hzw.2 c1.2 c2.2⟩

/-- **The matrix of the gradients, scale by scale.** -/
theorem norm_Tf_le {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) {x y z w : V} (hxy : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1)
    (hzw : |(pos z).1 - (pos w).1| ≤ 1 ∧ |(pos z).2 - (pos w).2| ≤ 1) :
    ‖Tf (idx n) (fam pos N) x y z w‖ ≤ 324 / N ^ 2 * ∑ j ∈ range n, if z ∈ boxAt pos (pos x) (4 * N / 2 ^ j) then (2 : ℝ) ^ j else 0 := by
  rw [Tf, idx, sum_product, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hj2 : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hj).le).trans hn
  by_cases hnear : z ∈ boxAt pos (pos x) (4 * N / 2 ^ j)
  · rw [if_pos hnear]
    calc ‖∑ q ∈ cells n, grd (fam pos N (j, q)) x y * star (grd (fam pos N (j, q)) z w)‖
        ≤ ∑ q ∈ cells n, (‖grd (fam pos N (j, q)) x y‖ ^ 2 + ‖grd (fam pos N (j, q)) z w‖ ^ 2) / 2 := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖grd (fam pos N (j, q)) x y‖ - ‖grd (fam pos N (j, q)) z w‖)]
      _ = (∑ q ∈ cells n, ‖grd (fam pos N (j, q)) x y‖ ^ 2 + ∑ q ∈ cells n, ‖grd (fam pos N (j, q)) z w‖ ^ 2) / 2 := by
          rw [← sum_div, sum_add_distrib]
      _ ≤ (324 * (2 ^ j / N ^ 2) + 324 * (2 ^ j / N ^ 2)) / 2 := by
          have h1 := sum_grd_fam_sq n hN hj2 hxy
          have h2 := sum_grd_fam_sq n hN hj2 hzw
          linarith
      _ = _ := by ring
  · rw [if_neg hnear, mul_zero, sum_eq_zero, norm_zero]
    intro q _
    by_contra hc
    rw [mul_eq_zero, not_or] at hc
    exact hnear (near_of_cell hN hj2 hxy hzw hc.1 fun h0 => hc.2 (by rw [h0, star_zero]))

theorem norm_Tf_sq_le {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) {x y z w : V} (hxy : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1)
    (hzw : |(pos z).1 - (pos w).1| ≤ 1 ∧ |(pos z).2 - (pos w).2| ≤ 1) :
    ‖Tf (idx n) (fam pos N) x y z w‖ ^ 2
      ≤ ∑ j ∈ range n, if z ∈ boxAt pos (pos x) (4 * N / 2 ^ j) then (324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j else 0 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_Tf_le hN hn hxy hzw) 2
  rw [mul_pow] at h1
  have h2 := sum_two_pow_sq n fun j => z ∈ boxAt pos (pos x) (4 * N / 2 ^ j)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [← mul_assoc, mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem grd_fam_zero (h : Ann J β M pos N) (hN : 1 ≤ N) (i : ℕ × (ℤ × ℤ)) {x y : V} (hx : x ∉ M) (hy : y ∉ M) : grd (fam pos N i) x y = 0 := by
  rw [grd, fam_eq_zero h hN i x hx, fam_eq_zero h hN i y hy, sub_zero]

theorem Tf_zero_right (h : Ann J β M pos N) (hN : 1 ≤ N) (I : Finset (ℕ × (ℤ × ℤ))) (x y : V) {z w : V} (hz : z ∉ M) (hw : w ∉ M) :
    Tf I (fam pos N) x y z w = 0 :=
  sum_eq_zero fun i _ => by rw [grd_fam_zero h hN i hz hw, star_zero, mul_zero]

/-- The sum of the squares of one row of the matrix of the gradients. -/
theorem row_le (h : Ann J β M pos N) (hβ : 0 ≤ β) {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) {x y : V}
    (hxy : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    (wS J fun z w => ‖Tf (idx n) (fam pos N) x y z w‖ ^ 2) ≤ 127545840 * β * n / N ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let φ : ℕ → V → V → ℝ := fun j z w => if Lnk J M z w ∧ z ∈ boxAt pos (pos x) (4 * N / 2 ^ j) then (324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j else 0
  have h1 : (wS J fun z w => ‖Tf (idx n) (fam pos N) x y z w‖ ^ 2) ≤ wS J fun z w => ∑ j ∈ range n, φ j z w := by
    refine wS_mono' h.nonneg fun z w hzw hJ => ?_
    by_cases hl : Lnk J M z w
    · refine (norm_Tf_sq_le hN hn hxy (h.near' hl)).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      simp only [φ, hl, true_and]
    · have : ¬ (z ∈ M ∨ w ∈ M) := fun hc => hl ⟨hzw, hJ, hc⟩
      rw [Tf_zero_right h hN _ x y (fun hz => this (Or.inl hz)) fun hw => this (Or.inr hw)]
      rw [norm_zero, zero_pow two_ne_zero]
      exact sum_nonneg fun j _ => by simp only [φ, hl, false_and, if_false, le_refl]
  refine h1.trans ?_
  rw [wS_sum]
  have h2 : ∀ j ∈ range n, wS J (φ j) ≤ 127545840 * β / N ^ 2 := by
    intro j hj
    have hj2 : (2 : ℝ) ^ j ≤ N := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hj).le).trans hn
    have h3 := h.wS_le hβ (φ := φ j) (boxAt pos (pos x) (4 * N / 2 ^ j)) (B := (324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j) (by positivity)
      fun z w _ _ => le_rfl
    refine h3.trans ?_
    have h4 := card_boxAt_le h.inj (pos x) (ρ := 4 * N / 2 ^ j) (by positivity)
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h5 : (1 : ℝ) ≤ N / 2 ^ j := (one_le_div h2j).2 hj2
    have h6 : (2 * (4 * N / 2 ^ j) + 1 : ℝ) ^ 2 ≤ (9 * (N / 2 ^ j)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : (2 * (4 * N / 2 ^ j) : ℝ) = 8 * (N / 2 ^ j) := by ring
      linarith
    have h7 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    calc 5 * β * ((324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j) * (boxAt pos (pos x) (4 * N / 2 ^ j)).card
        ≤ 5 * β * ((324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j) * (9 * (N / 2 ^ j)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (h4.trans h6) (by positivity)
      _ = _ := by rw [h7]; field_simp; ring
  calc _ ≤ ∑ j ∈ range n, 127545840 * β / N ^ 2 := sum_le_sum h2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **The local terms of the family.** -/
theorem cost_fam (h : Ann J β M pos N) (hβ : 0 ≤ β) {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) :
    costT (idx n) (fam pos N) J ≤ 125 * β * (8 * (127545840 * β * n) + 944784 * (4 ^ n / N ^ 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h.wS_le_all hβ hN (φ := fun x y => 8 * (wS J fun z w => ‖Tf (idx n) (fam pos N) x y z w‖ ^ 2) + 3 * ‖Tf (idx n) (fam pos N) x y x y‖ ^ 2)
    (B := 8 * (127545840 * β * n / N ^ 2) + 3 * ((324 / N ^ 2) ^ 2 * 3 * (4 : ℝ) ^ n)) (by positivity)
    (fun x y hl => by
      have hn' := h.near' hl
      refine add_le_add (mul_le_mul_of_nonneg_left (row_le h hβ hN hn hn') (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (norm_Tf_sq_le hN hn hn' hn').trans ?_
      calc _ ≤ ∑ j ∈ range n, (324 / (N : ℝ) ^ 2) ^ 2 * 3 * (4 : ℝ) ^ j := sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, by positivity]
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_four_pow_le n) (by positivity))
    fun x y _ _ hx hy => by
      have hz : ∀ z w, Tf (idx n) (fam pos N) x y z w = 0 := fun z w =>
        sum_eq_zero fun i _ => by rw [grd_fam_zero h hN i hx hy, zero_mul]
      simp [hz, wS]
  rw [costT]
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

/-- The sum over two scales of the ratio of the smaller to the larger. -/
theorem sum_ratio_le (n : ℕ) : ∑ a ∈ range n, ∑ b ∈ range n, (2 : ℝ) ^ min a b / 2 ^ max a b ≤ 3 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ b ∈ range n, (2 : ℝ) ^ min n b / 2 ^ max n b ≤ 1 := by
      calc _ = ∑ b ∈ range n, (2 : ℝ) ^ b / 2 ^ n := sum_congr rfl fun b hb => by
            have := (mem_range.1 hb).le; rw [min_eq_right this, max_eq_left this]
        _ = (2 ^ n - 1) / 2 ^ n := by rw [← sum_div, geom_sum_eq (by norm_num)]; norm_num
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ∑ a ∈ range n, (2 : ℝ) ^ min a n / 2 ^ max a n ≤ 1 := by
      simpa only [min_comm, max_comm] using h1
    simp only [sum_range_succ, sum_add_distrib]
    rw [min_self, max_self, div_self (by positivity)]
    push_cast; linarith

/-- The bound of the cross term of two functions of the family. -/
noncomputable def crossC (J : V → V → ℝ) (pos : V → ℤ × ℤ) (N : ℕ) (i j : ℕ × (ℤ × ℤ)) : ℝ :=
  if j.1 ≤ i.1 then wS J fun x y => ‖mid (fam pos N i) x y‖ ^ 2 * ‖grd (fam pos N j) x y‖ ^ 2
  else wS J fun x y => ‖mid (fam pos N j) x y‖ ^ 2 * ‖grd (fam pos N i) x y‖ ^ 2

theorem resp_cross_le (h : Ann J β M pos N) (hN : 1 ≤ N) (p : V → Rotor (k + 1)) (i j : ℕ × (ℤ × ℤ)) :
    (resp J M p (mid (fam pos N i) * grd (fam pos N j)) (star (mid (fam pos N i) * grd (fam pos N j)))).re
      ≤ crossC J pos N i j * mR J M p fun _ => 1 := by
  have e : ∀ i j, (wS J fun x y => ‖(mid (fam pos N i) * grd (fam pos N j)) x y‖ ^ 2)
      = wS J fun x y => ‖mid (fam pos N i) x y‖ ^ 2 * ‖grd (fam pos N j) x y‖ ^ 2 := fun i j => by
    congr 1; funext x y; rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow]
  rw [crossC]
  split_ifs
  · rw [← e]; exact resp_self_le M p h.nonneg _
  · rw [resp_exchange J M p (fam_eq_zero h hN i), ← e]; exact resp_self_le M p h.nonneg _

/-- **The cross terms of the family.** -/
theorem cross_fam (h : Ann J β M pos N) (hβ : 0 ≤ β) {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) :
    ∑ i ∈ idx n, ∑ j ∈ idx n, crossC J pos N i j ≤ 121500 * β * n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ a ∈ range n, ∀ b ∈ range n, ∑ q ∈ cells n, ∑ q' ∈ cells n, (wS J fun x y => ‖mid (fam pos N (a, q)) x y‖ ^ 2 * ‖grd (fam pos N (b, q')) x y‖ ^ 2)
      ≤ 40500 * β * (2 ^ b / 2 ^ a) := by
    intro a _ b hb
    have hb2 : 2 ^ b ≤ N := (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hb).le).trans hn
    have e : ∑ q ∈ cells n, ∑ q' ∈ cells n, (wS J fun x y => ‖mid (fam pos N (a, q)) x y‖ ^ 2 * ‖grd (fam pos N (b, q')) x y‖ ^ 2)
        = wS J fun x y => (∑ q ∈ cells n, ‖mid (fam pos N (a, q)) x y‖ ^ 2) * ∑ q' ∈ cells n, ‖grd (fam pos N (b, q')) x y‖ ^ 2 := by
      simp only [← wS_sum, sum_mul_sum]
    rw [e]
    refine (h.wS_le_all hβ hN (B := (1 / 2) ^ a * (324 * (2 ^ b / N ^ 2))) (by positivity) (fun x y hl => ?_) fun x y _ _ hx hy => ?_).trans (le_of_eq ?_)
    · refine mul_le_mul ?_ (sum_grd_fam_sq n hN hb2 (h.near' hl)) (sum_nonneg fun _ _ => by positivity) (by positivity)
      calc _ ≤ ∑ q ∈ cells n, (‖fam pos N (a, q) x‖ ^ 2 + ‖fam pos N (a, q) y‖ ^ 2) / 2 := by
            refine sum_le_sum fun q _ => ?_
            rw [mid, norm_div, div_pow]
            have h1 := norm_add_le (fam pos N (a, q) x) (fam pos N (a, q) y)
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [h3]
            nlinarith [sq_nonneg (‖fam pos N (a, q) x‖ - ‖fam pos N (a, q) y‖)]
        _ ≤ _ := by
            rw [← sum_div, sum_add_distrib]
            have h1 := sum_fam_sq (pos := pos) (N := N) n a x
            have h2 := sum_fam_sq (pos := pos) (N := N) n a y
            linarith
    · rw [sum_eq_zero (s := cells n) (f := fun q' => ‖grd (fam pos N (b, q')) x y‖ ^ 2) fun q' _ => by
        rw [grd_fam_zero h hN _ hx hy, norm_zero, zero_pow two_ne_zero], mul_zero]
    · rw [one_div, inv_pow]; field_simp; ring
  have h2 : ∑ i ∈ idx n, ∑ j ∈ idx n, crossC J pos N i j ≤ ∑ a ∈ range n, ∑ b ∈ range n, 40500 * β * ((2 : ℝ) ^ min a b / 2 ^ max a b) := by
    rw [idx, sum_product]
    refine sum_le_sum fun a ha => ?_
    rw [show ∑ q ∈ cells n, ∑ j ∈ range n ×ˢ cells n, crossC J pos N (a, q) j = ∑ b ∈ range n, ∑ q ∈ cells n, ∑ q' ∈ cells n, crossC J pos N (a, q) (b, q') by
      exact (sum_congr rfl fun q _ => sum_product (range n) (cells n) fun j => crossC J pos N (a, q) j).trans sum_comm]
    refine sum_le_sum fun b hb => ?_
    by_cases hab : b ≤ a
    · rw [min_eq_right hab, max_eq_left hab]
      simp only [crossC, hab, if_true]
      exact key a ha b hb
    · rw [min_eq_left (not_le.1 hab).le, max_eq_right (not_le.1 hab).le]
      simp only [crossC, hab, if_false]
      rw [sum_comm]
      exact key b hb a ha
  refine h2.trans ?_
  simp only [← mul_sum]
  calc 40500 * β * ∑ a ∈ range n, ∑ b ∈ range n, (2 : ℝ) ^ min a b / 2 ^ max a b ≤ 40500 * β * (3 * n) :=
        mul_le_mul_of_nonneg_left (sum_ratio_le n) (by positivity)
    _ = _ := by ring

/-- **The response to the commutator form of the family** is linear in the number of scales. -/
theorem fam_bound (h : Ann J β M pos N) (hβ : 0 ≤ β) {n : ℕ} (hN : 1 ≤ N) (hn : 2 ^ n ≤ N) (p : V → Rotor (k + 1)) :
    (resp J M p (Qf (idx n) (fam pos N)) (star (Qf (idx n) (fam pos N)))).re
      ≤ (121500 * β * n + 125 * β * (8 * (127545840 * β * n) + 944784 * (4 ^ n / N ^ 2))) * mR J M p fun _ => 1 := by
  refine (family_bound M (idx n) (fam pos N) h.nonneg (fun i => fam_eq_zero h hN i) p (c := crossC J pos N)
    fun i _ j _ => resp_cross_le h hN p i j).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (cross_fam h hβ hN hn) (cost_fam h hβ hN hn)) (mR_one_pos M J p).le

end RH.RotorGap
