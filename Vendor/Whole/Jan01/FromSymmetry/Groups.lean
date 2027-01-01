import Vendor.Whole.Jan01.FromSymmetry.TwoNumbers

/-!
# The groups that are enough, and the converse

* `enough_special`: from three dimensions on and for any signs, the turns of determinant one are enough. **`enough_lorentz`**: from four on, the turns of special relativity that keep the sign of time are.
* `ricG`, `scG`: Ricci's tensor and the scalar for any metric `g` at a point; `ricG_pull`, `scG_pull`: they turn with the frame.
* **`law_kept`**: every law `α Ric + β R g` is kept by every turn, so the two numbers are both there.
* `one_number`: a table kept by enough turns is a number times the metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes

variable {n : ℕ} {ε : Fin n → ℝ}

/-! ## Determinants -/

theorem det_half {p q : Fin n} (h : p ≠ q) : (half p q).det = 1 := by
  rw [half, det_diagonal]
  have e : ∀ i, (if i = p ∨ i = q then (-1 : ℝ) else 1) = (if i = p then -1 else 1) * (if i = q then -1 else 1) := fun i => by
    by_cases h1 : i = p
    · subst h1; simp [h]
    · simp [h1]
  simp only [e, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]; norm_num

theorem det_mix {y z : Fin n} (h : y ≠ z) (c s t : ℝ) : (mix y z c s t).det = c ^ 2 - s * t := by
  let U : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun p => ![if p = y then 1 else 0, if p = z then 1 else 0]
  let W : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![fun a => if a = y then c - 1 else if a = z then s else 0, fun a => if a = y then t else if a = z then c - 1 else 0]
  have e : mix y z c s t = 1 + U * W := by
    ext p a
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    simp only [mix, Matrix.of_apply]
    show _ = _ + ((if p = y then (1 : ℝ) else 0) * (if a = y then c - 1 else if a = z then s else 0) + (if p = z then (1 : ℝ) else 0) * (if a = y then t else if a = z then c - 1 else 0))
    by_cases p1 : p = y
    · subst p1
      by_cases a1 : a = p
      · subst a1; simp [h]
      · by_cases a2 : a = z
        · subst a2; simp [a1, Ne.symm a1]
        · simp [a1, a2, h, Ne.symm a1]
    · by_cases p2 : p = z
      · subst p2
        by_cases a1 : a = p
        · subst a1; simp [p1]
        · by_cases a2 : a = y
          · subst a2; simp [p1]
          · simp [a1, a2, p1, Ne.symm a1]
      · simp [p1, p2]
  have f : ∀ k : Fin n → ℝ, ∀ i : Fin n, ∑ a, k a * (if a = i then (1 : ℝ) else 0) = k i := fun k i => by simp
  have g : W * U = !![c - 1, s; t, c - 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, U, W, Ne.symm h]
  rw [e, Matrix.det_one_add_mul_comm, g]
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + !![c - 1, s; t, c - 1] = !![c, s; t, c] by ext i j; fin_cases i <;> fin_cases j <;> simp]
  rw [Matrix.det_fin_two_of]; ring

/-! ## The turns keep the metric -/

theorem turn_half (p q : Fin n) : Turn ε (half p q) := by
  rw [Turn, half, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> ring

theorem turn_mix {y z : Fin n} (h : y ≠ z) {c s t : ℝ} (h1 : c ^ 2 * ε y + t ^ 2 * ε z = ε y) (h2 : c * s * ε y + t * c * ε z = 0) (h3 : s ^ 2 * ε y + c ^ 2 * ε z = ε z) : Turn ε (mix y z c s t) := by
  rw [Turn]; ext a b
  rw [conj_apply]
  have e : ∀ p, ∑ q, mix y z c s t q b * (diagonal ε : Mat n) p q = ε p * mix y z c s t p b := fun p => by
    rw [sum_eq_single p (fun q _ hq => by rw [diagonal_apply_ne _ (Ne.symm hq), mul_zero]) (by simp), diagonal_apply_eq, mul_comm]
  simp only [e]
  rw [col_mix y z c s t h]
  have my : mix y z c s t y b = if b = y then c else if b = z then s else 0 := by simp [mix]
  have mz : mix y z c s t z b = if b = y then t else if b = z then c else 0 := by simp [mix, Ne.symm h]
  rw [my, mz]
  by_cases a1 : a = y
  · subst a1; rw [if_pos rfl]
    by_cases b1 : b = a
    · subst b1; rw [if_pos rfl, if_pos rfl, diagonal_apply_eq]; linear_combination h1
    · rw [if_neg b1, if_neg b1, diagonal_apply_ne _ (Ne.symm b1)]
      by_cases b2 : b = z
      · rw [if_pos b2, if_pos b2]; linear_combination h2
      · rw [if_neg b2, if_neg b2]; ring
  · rw [if_neg a1]
    by_cases a2 : a = z
    · subst a2; rw [if_pos rfl]
      by_cases b1 : b = y
      · rw [if_pos b1, if_pos b1, diagonal_apply_ne _ (fun e => a1 (e.trans b1))]; linear_combination h2
      · rw [if_neg b1, if_neg b1]
        by_cases b2 : b = a
        · subst b2; rw [if_pos rfl, if_pos rfl, diagonal_apply_eq]; linear_combination h3
        · rw [if_neg b2, if_neg b2, diagonal_apply_ne _ (Ne.symm b2)]; ring
    · rw [if_neg a2]
      simp only [mix, Matrix.of_apply, if_neg a1, if_neg a2, diagonal_apply]
      by_cases ab : a = b <;> simp [ab]

theorem diag_pm (hε : ∀ a, ε a * ε a = 1) (a : Fin n) : ε a = 1 ∨ ε a = -1 := by
  have : (ε a - 1) * (ε a + 1) = 0 := by linear_combination hε a
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- **One slanted turn in every plane**: by `3, 4, 5`. Two directions of one sign: a rotation with `3/5` and `4/5`. Of two signs: a boost with `5/3` and `4/3`. -/
theorem slant_exists (hε : ∀ a, ε a * ε a = 1) {y z : Fin n} (h : y ≠ z) : ∃ c s t : ℝ, 0 < c ∧ c ≠ 0 ∧ s ≠ 0 ∧ Turn ε (mix y z c s t) ∧ (mix y z c s t).det = 1 := by
  rcases diag_pm hε y with e1 | e1 <;> rcases diag_pm hε z with e2 | e2
  · exact ⟨3 / 5, 4 / 5, -4 / 5, by norm_num, by norm_num, by norm_num, turn_mix h (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num), by rw [det_mix h]; norm_num⟩
  · exact ⟨5 / 3, 4 / 3, 4 / 3, by norm_num, by norm_num, by norm_num, turn_mix h (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num), by rw [det_mix h]; norm_num⟩
  · exact ⟨5 / 3, 4 / 3, 4 / 3, by norm_num, by norm_num, by norm_num, turn_mix h (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num), by rw [det_mix h]; norm_num⟩
  · exact ⟨3 / 5, 4 / 5, -4 / 5, by norm_num, by norm_num, by norm_num, turn_mix h (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num), by rw [det_mix h]; norm_num⟩

/-! ## The groups -/

/-- The turns of determinant one. -/
def Special (ε : Fin n → ℝ) : Set (Mat n) := {M | Turn ε M ∧ M.det = 1}

/-- The signs of special relativity, with time in the direction `i₀`. -/
def lz (i₀ : Fin n) : Fin n → ℝ := fun i => if i = i₀ then -1 else 1

theorem lz_sq (i₀ a : Fin n) : lz i₀ a * lz i₀ a = 1 := by simp only [lz]; split_ifs <;> norm_num

/-- **The turns of special relativity**: determinant one, and the sign of time is kept. -/
def Lorentz (i₀ : Fin n) : Set (Mat n) := {M | Turn (lz i₀) M ∧ M.det = 1 ∧ 0 < M i₀ i₀}

theorem exists_other {s : Finset (Fin n)} (h : s.card < n) : ∃ q, q ∉ s := by
  by_contra hc
  push Not at hc
  have : s = univ := eq_univ_iff_forall.2 hc
  rw [this, card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

theorem enough_special (h3 : 3 ≤ n) (hε : ∀ a, ε a * ε a = 1) : Enough ε (Special ε) where
  turn _ hM := hM
  tell a b hab := by
    obtain ⟨q, hq⟩ := exists_other (s := {a, b}) (lt_of_le_of_lt card_le_two (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hq
    exact ⟨a, q, Or.inl rfl, hq.1, hq.2, turn_half _ _, det_half (Ne.symm hq.1)⟩
  slant y z h := by
    obtain ⟨c, s, t, -, hc, hs, hT, hd⟩ := slant_exists hε h
    exact ⟨c, s, t, hc, hs, hT, hd⟩

theorem enough_lorentz (h4 : 4 ≤ n) (i₀ : Fin n) : Enough (lz i₀) (Lorentz i₀) where
  turn _ hM := ⟨hM.1, hM.2.1⟩
  tell a b hab := by
    obtain ⟨q, hq⟩ := exists_other (s := {a, b, i₀}) (lt_of_le_of_lt card_le_three (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hq
    have pos : ∀ p, p ≠ i₀ → half p q ∈ Lorentz i₀ ∨ p = q := fun p hp => by
      by_cases hpq : p = q
      · exact Or.inr hpq
      · refine Or.inl ⟨turn_half _ _, det_half hpq, ?_⟩
        rw [half, diagonal_apply_eq, if_neg (by rintro (e | e); exacts [hp e.symm, hq.2.2 e.symm])]; exact one_pos
    by_cases ha : a = i₀
    · exact ⟨b, q, Or.inr rfl, hq.1, hq.2.1, (pos b (fun e => hab (ha.trans e.symm))).resolve_right (Ne.symm hq.2.1)⟩
    · exact ⟨a, q, Or.inl rfl, hq.1, hq.2.1, (pos a ha).resolve_right (Ne.symm hq.1)⟩
  slant y z h := by
    obtain ⟨c, s, t, h0, hc, hs, hT, hd⟩ := slant_exists (lz_sq i₀) h
    refine ⟨c, s, t, hc, hs, hT, hd, ?_⟩
    simp only [mix, Matrix.of_apply]
    by_cases e1 : i₀ = y
    · simp [e1, h0]
    · by_cases e2 : i₀ = z
      · subst e2; simp [e1, h0]
      · simp [e1, e2]

/-! ## Any metric at a point -/

/-- Ricci's tensor of a curvature, for the metric `g`. -/
def ricG (g : Mat n) (R : Cu n) : Mat n := Matrix.of fun b d => ∑ a, ∑ c, g⁻¹ a c * R a b c d

/-- The scalar curvature, for the metric `g`. -/
def scG (g : Mat n) (R : Cu n) : ℝ := ∑ b, ∑ d, g⁻¹ b d * ricG g R b d

theorem inv_diag (hε : ∀ a, ε a * ε a = 1) : (diagonal ε : Mat n)⁻¹ = diagonal ε := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hε i

theorem sum_diag (f : Fin n → Fin n → ℝ) : ∑ a, ∑ c, (diagonal ε : Mat n) a c * f a c = ∑ a, ε a * f a a :=
  sum_congr rfl fun a _ => by
    rw [sum_eq_single a (fun c _ hc => by rw [diagonal_apply_ne _ (Ne.symm hc), zero_mul]) (by simp), diagonal_apply_eq]

theorem ricG_diag (hε : ∀ a, ε a * ε a = 1) (R : Cu n) : ricG (diagonal ε) R = ric ε R := by
  ext b d; simp only [ricG, ric, Matrix.of_apply, inv_diag hε]; exact sum_diag fun a c => R a b c d

theorem scG_diag (hε : ∀ a, ε a * ε a = 1) (R : Cu n) : scG (diagonal ε) R = scal ε R := by
  simp only [scG, scal, ricG_diag hε, inv_diag hε]; exact sum_diag fun b d => ric ε R b d

/-- A contraction does not depend on the frame. -/
theorem contract {A : Mat n} (hA : IsUnit A.det) (g N : Mat n) : ∑ a, ∑ c, (Aᵀ * g * A)⁻¹ a c * (Aᵀ * N * A) a c = ∑ p, ∑ r, g⁻¹ p r * N p r := by
  have t : ∀ H K : Mat n, ∑ a, ∑ c, H a c * K a c = (H * Kᵀ).trace := fun H K => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hT : IsUnit Aᵀ.det := by rwa [det_transpose]
  rw [t, t, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [show A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹) * (Aᵀ * (Nᵀ * A)) = A⁻¹ * (g⁻¹ * ((Aᵀ)⁻¹ * Aᵀ) * Nᵀ * A) by simp only [Matrix.mul_assoc]]
  rw [Matrix.nonsing_inv_mul _ hT, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]

theorem ricG_pull {A : Mat n} (hA : IsUnit A.det) (g : Mat n) (R : Cu n) : ricG (Aᵀ * g * A) (pullT A R) = Aᵀ * ricG g R * A := by
  ext b d
  have h1 : ∀ a c, pullT A R a b c d = (Aᵀ * (Matrix.of fun p r => ∑ q, ∑ s, A q b * A s d * R p q r s) * A) a c := fun a c => by
    rw [conj_apply]
    refine sum_congr rfl fun p _ => ?_
    simp only [Matrix.of_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun q _ => sum_congr rfl fun s _ => by ring
  rw [conj_apply]
  simp only [ricG, Matrix.of_apply, h1]
  rw [contract hA]
  simp only [Matrix.of_apply, mul_sum]
  calc _ = ∑ p, ∑ q, ∑ r, ∑ s, g⁻¹ p r * (A q b * A s d * R p q r s) := sum_congr rfl fun p _ => sum_comm
    _ = ∑ q, ∑ p, ∑ r, ∑ s, g⁻¹ p r * (A q b * A s d * R p q r s) := sum_comm
    _ = ∑ q, ∑ p, ∑ s, ∑ r, g⁻¹ p r * (A q b * A s d * R p q r s) := sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_comm
    _ = ∑ q, ∑ s, ∑ p, ∑ r, g⁻¹ p r * (A q b * A s d * R p q r s) := sum_congr rfl fun q _ => sum_comm
    _ = _ := sum_congr rfl fun q _ => sum_congr rfl fun s _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring

theorem scG_pull {A : Mat n} (hA : IsUnit A.det) (g : Mat n) (R : Cu n) : scG (Aᵀ * g * A) (pullT A R) = scG g R := by
  rw [scG, ricG_pull hA, contract hA]; rfl

theorem turn_unit (hε : ∀ a, ε a * ε a = 1) {M : Mat n} (h : Turn ε M) : IsUnit M.det := by
  have e : (diagonal ε * Mᵀ * diagonal ε) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, show Mᵀ * diagonal ε * M = diagonal ε from h, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact hε i
  have := congrArg Matrix.det e
  rw [det_mul, det_one] at this
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this)

/-- **Both numbers are there**: every law `α Ric + β R g` is kept by every turn. -/
theorem law_kept (hε : ∀ a, ε a * ε a = 1) (α β : ℝ) {M : Mat n} (h : Turn ε M) : Kept (law ε α β) M := fun R => by
  have u := turn_unit hε h
  have e : Mᵀ * diagonal ε * M = diagonal ε := h
  have e1 : ric ε (pullT M R.1) = Mᵀ * ric ε R.1 * M := by rw [← ricG_diag hε, ← ricG_diag hε, ← ricG_pull u, e]
  have e2 : scal ε (pullT M R.1) = scal ε R.1 := by rw [← scG_diag hε, ← scG_diag hε, ← scG_pull u (diagonal ε) R.1, e]
  show α • ric ε (pullT M R.1) + (β * scal ε (pullT M R.1)) • diagonal ε = Mᵀ * (α • ric ε R.1 + (β * scal ε R.1) • diagonal ε) * M
  rw [e1, e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e]

/-- **What the law says of no curvature**: a table kept by enough turns is a number times the metric. -/
theorem one_number (h3 : 3 ≤ n) (hε : ∀ a, ε a * ε a = 1) {Q : Set (Mat n)} (hS : Enough ε Q) {N : Mat n} (hN : ∀ M ∈ Q, Mᵀ * N * M = N) : ∃ l : ℝ, N = l • diagonal ε := by
  have off : ∀ a b, a ≠ b → N a b = 0 := fun a b hab => by
    obtain ⟨p, q, hp, hqa, hqb, hm⟩ := hS.tell a b hab
    have h := congrFun (congrFun (hN _ hm) a) b
    rw [half_conj] at h
    rcases hp with rfl | rfl
    · rw [if_pos (Or.inl rfl), if_neg (by rintro (e | e); exacts [hab e.symm, hqb e.symm])] at h; linarith
    · rw [if_neg (by rintro (e | e); exacts [hab e, hqa e.symm]), if_pos (Or.inl rfl)] at h; linarith
  have on : ∀ y z, y ≠ z → ε y * N y y = ε z * N z z := fun y z hyz => by
    obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant y z hyz
    obtain ⟨h1, h2⟩ := slant_numbers hε hyz hs hc (hS.turn _ hm).1
    have h := congrFun (congrFun (hN _ hm) y) z
    rw [conj_apply, off y z hyz] at h
    simp only [col_mix y z c s t hyz, if_neg (Ne.symm hyz), if_true, off y z hyz, off z y (Ne.symm hyz), mul_zero, add_zero, zero_add] at h
    have h' : c * s * (N y y - ε y * ε z * N z z) = 0 := by rw [h1] at h; linear_combination h
    have h5 := (mul_eq_zero.1 h').resolve_left (mul_ne_zero hc hs)
    linear_combination ε y * h5 + ε z * N z z * hε y
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨ε i0 * N i0 i0, ?_⟩
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]
    by_cases h : a = i0
    · subst h; linear_combination -N a a * hε a
    · rw [← on a i0 h]; linear_combination -N a a * hε a
  · rw [if_neg hab, mul_zero, off a b hab]

end RH.FromSymmetry
