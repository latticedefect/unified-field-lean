import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PeriodicPoints
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gauss's reduction with integer matrices of determinant `±1`

For an irrational `α`, `cq α n` is its `n`-th complete quotient and `Pm α n` the product of the `n` matrices
`(a 1; 1 0)` of its first partial quotients, so `α = Pm α n · cq α n`.

* `exists_cf`: a matrix of determinant `±1` whose second row is `c > d > 0` is `Pm (M y) m` with `cq (M y) m = y`, `y > 1`.
* `exists_common_tail`: for every `g` of determinant `±1` and arbitrarily large `n` there is `m` with `g · Pm α n = ± Pm (g α) m` and
  equal complete quotients: the expansions of `α` and `g α` have a common tail.
* `cq_inv`: the complete quotients of `1/x` are the inverses of the orbit of `x` under the Gauss map.

On the proof path: this turns the conjugacy classes of the modular group into the closed orbits of the billiard's era map.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open RH.BilliardBound

/-- Integer `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- Determinant `±1`. -/
def Un (M : M2) : Prop := M.det = 1 ∨ M.det = -1

theorem Un.mul {M N : M2} (hM : Un M) (hN : Un N) : Un (M * N) := by
  unfold Un at *
  rw [Matrix.det_mul]
  rcases hM with h | h <;> rcases hN with h' | h' <;> simp [h, h']

theorem Un.one : Un 1 := Or.inl Matrix.det_one

/-- The denominator `c y + d`. -/
def dn (M : M2) (y : ℝ) : ℝ := (M 1 0 : ℝ) * y + M 1 1

/-- The action `(a y + b)/(c y + d)` on the reals. -/
def mob (M : M2) (y : ℝ) : ℝ := ((M 0 0 : ℝ) * y + M 0 1) / dn M y

theorem lin_ne {y : ℝ} (hy : Irrational y) {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) : (c : ℝ) * y + d ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · subst hc; simp at h0 h; exact h h0
  · refine hy ⟨-d / c, ?_⟩
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast; field_simp; linarith

theorem Un.row {M : M2} (h : Un M) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  unfold Un at h
  rw [Matrix.det_fin_two, hcon.1, hcon.2] at h
  simp at h

theorem dn_ne {M : M2} (h : Un M) {y : ℝ} (hy : Irrational y) : dn M y ≠ 0 := lin_ne hy h.row

theorem irrational_mob {M : M2} (h : Un M) {y : ℝ} (hy : Irrational y) : Irrational (mob M y) := by
  rintro ⟨q, hq⟩
  have h0 := dn_ne h hy
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have h1 : (q.num : ℝ) * dn M y = q.den * ((M 0 0 : ℝ) * y + M 0 1) := by
    have h2 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [mob, h2] at hq
    field_simp at hq
    linarith
  have h3 : ((q.den * M 0 0 - q.num * M 1 0 : ℤ) : ℝ) * y + ((q.den * M 0 1 - q.num * M 1 1 : ℤ) : ℝ) = 0 := by
    push_cast; rw [dn] at h1; linarith
  by_cases h4 : (q.den * M 0 0 - q.num * M 1 0 : ℤ) ≠ 0 ∨ (q.den * M 0 1 - q.num * M 1 1 : ℤ) ≠ 0
  · exact lin_ne hy h4 h3
  · push Not at h4
    have h5 : (q.den : ℤ) * M.det = 0 := by
      rw [Matrix.det_fin_two]; linear_combination M 1 1 * h4.1 - M 1 0 * h4.2
    have h6 : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    have h7 := (mul_eq_zero.1 h5).resolve_left h6
    unfold Un at h
    rw [h7] at h; simp at h

theorem dn_mul (M : M2) {N : M2} (hN : Un N) {y : ℝ} (hy : Irrational y) : dn (M * N) y = dn M (mob N y) * dn N y := by
  have h0 := dn_ne hN hy
  unfold mob dn at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast; field_simp; ring

theorem mob_mul {M N : M2} (hM : Un M) (hN : Un N) {y : ℝ} (hy : Irrational y) : mob (M * N) y = mob M (mob N y) := by
  have h0 := dn_ne hN hy
  have h1 := dn_ne hM (irrational_mob hN hy)
  have h2 := dn_mul M hN hy
  have e1 : mob M (mob N y) = ((M 0 0 : ℝ) * mob N y + M 0 1) / dn M (mob N y) := rfl
  have e2 : mob (M * N) y = (((M * N) 0 0 : ℝ) * y + (M * N) 0 1) / dn (M * N) y := rfl
  rw [e1, e2, h2, div_eq_div_iff (mul_ne_zero h1 h0) h1]
  have h3 : mob N y * dn N y = (N 0 0 : ℝ) * y + N 0 1 := by rw [mob, div_mul_cancel₀ _ h0]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  have h4 : dn N y = (N 1 0 : ℝ) * y + N 1 1 := rfl
  linear_combination -(dn M (mob N y)) * (M 0 0 : ℝ) * h3 - (M 0 1 : ℝ) * dn M (mob N y) * h4

theorem mob_one (y : ℝ) : mob 1 y = y := by simp [mob, dn]

theorem mob_neg (M : M2) (y : ℝ) : mob (-M) y = mob M y := by
  simp only [mob, dn, Matrix.neg_apply, Int.cast_neg]
  rw [show (-(M 0 0 : ℝ) * y + -(M 0 1 : ℝ)) = -((M 0 0 : ℝ) * y + M 0 1) by ring,
    show (-(M 1 0 : ℝ) * y + -(M 1 1 : ℝ)) = -((M 1 0 : ℝ) * y + M 1 1) by ring, neg_div_neg_eq]

theorem Un.neg {M : M2} (h : Un M) : Un (-M) := by
  unfold Un at *; rw [Matrix.det_neg]; simpa using h

/-- The matrix of a partial quotient. -/
def Am (a : ℤ) : M2 := !![a, 1; 1, 0]

theorem det_Am (a : ℤ) : (Am a).det = -1 := by simp [Am, Matrix.det_fin_two]

theorem Un.Am (a : ℤ) : Un (Am a) := Or.inr (det_Am a)

theorem mob_Am (a : ℤ) (y : ℝ) (hy : y ≠ 0) : mob (Am a) y = a + y⁻¹ := by
  simp [mob, dn, ClassicalLimit.Am]; field_simp

/-! ## Complete quotients -/

/-- The complete quotients. -/
def cq (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (Int.fract (cq α n))⁻¹

/-- The product of the matrices of the first `n` partial quotients. -/
def Pm (α : ℝ) : ℕ → M2
  | 0 => 1
  | n + 1 => Pm α n * Am ⌊cq α n⌋

theorem cq_add (α : ℝ) (m n : ℕ) : cq α (m + n) = cq (cq α m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, cq, ih, cq]

theorem Pm_add (α : ℝ) (m n : ℕ) : Pm α (m + n) = Pm α m * Pm (cq α m) n := by
  induction n with
  | zero => simp [Pm]
  | succ n ih => rw [← add_assoc, Pm, ih, Pm, cq_add, mul_assoc]

theorem irrational_fract {y : ℝ} (hy : Irrational y) : Irrational (Int.fract y) := by
  rw [Int.fract]; exact hy.sub_intCast _

theorem irrational_cq {α : ℝ} (h : Irrational α) (n : ℕ) : Irrational (cq α n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (irrational_fract ih).inv

theorem fract_mem {y : ℝ} (hy : Irrational y) : Int.fract y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => (irrational_fract hy) ⟨0, by simpa using h⟩, Int.fract_lt_one _⟩

theorem one_lt_cq {α : ℝ} (h : Irrational α) (n : ℕ) : 1 < cq α (n + 1) :=
  (one_lt_inv₀ (fract_mem (irrational_cq h n)).1).2 (fract_mem (irrational_cq h n)).2

theorem one_le_floor {y : ℝ} (h : 1 < y) : 1 ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast h.le)

theorem un_Pm (α : ℝ) (n : ℕ) : Un (Pm α n) := by
  induction n with
  | zero => exact Un.one
  | succ n ih => exact ih.mul (Un.Am _)

theorem det_Pm (α : ℝ) (n : ℕ) : (Pm α n).det = (-1) ^ n := by
  induction n with
  | zero => simp [Pm]
  | succ n ih => rw [Pm, Matrix.det_mul, ih, det_Am, pow_succ]

/-- One step: `y = ⌊y⌋ + 1/y'`. -/
theorem mob_Am_floor {y : ℝ} (hy : Irrational y) : mob (Am ⌊y⌋) (Int.fract y)⁻¹ = y := by
  have h := (fract_mem hy).1
  rw [mob_Am _ _ (inv_ne_zero h.ne'), inv_inv, Int.floor_add_fract]

/-- **`α = Pm α n · cq α n`.** -/
theorem mob_Pm {α : ℝ} (h : Irrational α) (n : ℕ) : mob (Pm α n) (cq α n) = α := by
  induction n with
  | zero => exact mob_one α
  | succ n ih =>
    rw [Pm, mob_mul (un_Pm α n) (Un.Am _) (irrational_cq h (n + 1)), cq, mob_Am_floor (irrational_cq h n), ih]

/-- **The denominator is the product of the complete quotients.** -/
theorem dn_Pm {α : ℝ} (h : Irrational α) (n : ℕ) : dn (Pm α n) (cq α n) = ∏ i ∈ Finset.range n, cq α (i + 1) := by
  induction n with
  | zero => simp [Pm, dn]
  | succ n ih =>
    rw [Pm, dn_mul _ (Un.Am _) (irrational_cq h (n + 1)), Finset.prod_range_succ, ← ih]
    congr 1
    · rw [cq, mob_Am_floor (irrational_cq h n)]
    · simp [dn, Am]

/-! ## The expansion of a matrix -/

/-- One more partial quotient in front. -/
theorem cf_cons (q : ℤ) {M : M2} (hM : Un M) {y : ℝ} (hy : Irrational y) (h1 : 1 < mob M y)
    (h : ∃ m, M = Pm (mob M y) m ∧ cq (mob M y) m = y) :
    ∃ m, Am q * M = Pm (mob (Am q * M) y) m ∧ cq (mob (Am q * M) y) m = y := by
  obtain ⟨m, h2, h3⟩ := h
  have h4 : mob (Am q * M) y = q + (mob M y)⁻¹ := by
    rw [mob_mul (Un.Am q) hM hy, mob_Am _ _ (by linarith)]
  have h5 : (mob M y)⁻¹ ∈ Set.Ico (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ h1⟩
  have h6 : ⌊mob (Am q * M) y⌋ = q := by
    rw [h4, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 h5, add_zero]
  have h7 : cq (mob (Am q * M) y) 1 = mob M y := by
    rw [cq, cq, h4, Int.fract_intCast_add, Int.fract_eq_self.2 h5, inv_inv]
  refine ⟨1 + m, ?_, ?_⟩
  · rw [Pm_add, h7, ← h2, Pm, Pm, cq, h6, one_mul]
  · rw [cq_add, h7, h3]

theorem cf_one {y : ℝ} : ∃ m, (1 : M2) = Pm (mob 1 y) m ∧ cq (mob 1 y) m = y := ⟨0, by simp [Pm], by simp [cq, mob_one]⟩

/-- **A matrix with second row `c > d > 0` is a product of partial quotients**, read off from its value at `y > 1`. -/
theorem exists_cf (n : ℕ) : ∀ M : M2, Un M → M 1 0 = n → 0 < M 1 1 → M 1 1 < M 1 0 → ∀ y : ℝ, Irrational y → 1 < y →
    ∃ m, M = Pm (mob M y) m ∧ cq (mob M y) m = y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hn hd hdc y hy hy1
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨M 0 0, M 0 1, M 1 0, M 1 1, Matrix.eta_fin_two M⟩
    simp at hn hd hdc
    have hc0 : 0 < c := hd.trans hdc
    obtain ⟨ε, hε, hdet⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a * d - b * c = ε := by
      refine ⟨_, ?_, rfl⟩
      have := hM; unfold Un at this; rw [Matrix.det_fin_two] at this; simpa using this
    set q := a / c with hq
    set c' := a % c with hc'
    set d' := b - q * d with hd'
    have ha : a = q * c + c' := by rw [hq, hc']; have := Int.mul_ediv_add_emod a c; linarith
    have h1 : 0 ≤ c' := Int.emod_nonneg _ hc0.ne'
    have h2 : c' < c := Int.emod_lt_of_pos _ hc0
    have hrel : c * d' = c' * d - ε := by rw [hd', ← hdet, ha]; ring
    have hfac : !![a, b; c, d] = Am q * !![c, d; c', d'] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · rw [hd']; ring
    have hUM' : Un !![c, d; c', d'] := by
      unfold Un; rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rcases hε with h | h
      · right; rw [hrel, h]; ring
      · left; rw [hrel, h]; ring
    have hc'0 : 0 < c' := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, zero_mul, zero_sub] at hrel
        have h3 : c ∣ 1 := by
          rcases hε with h4 | h4
          · exact ⟨-d', by rw [mul_neg, hrel, h4]; ring⟩
          · exact ⟨d', by rw [hrel, h4]; ring⟩
        have := Int.le_of_dvd one_pos h3
        omega
    have hy0 : 0 < y := by linarith
    rw [hfac]
    rcases lt_trichotomy d' 0 with h5 | h5 | h5
    · exfalso
      rcases hε with h | h <;> rw [h] at hrel <;> nlinarith
    · -- `d' = 0`
      rw [h5, mul_zero] at hrel
      have h6 : c' * d = 1 := by
        rcases hε with h | h <;> rw [h] at hrel
        · linarith
        · nlinarith
      have h7 : c' = 1 := by nlinarith
      have h8 : d = 1 := by nlinarith
      have e : !![c, d; c', d'] = Am c * 1 := by rw [mul_one, h5, h7, h8, Am]
      rw [e]
      have h9 := cf_cons c Un.one hy (by rwa [mob_one]) cf_one
      refine cf_cons q ((Un.Am c).mul Un.one) hy ?_ h9
      rw [mul_one, mob_Am _ _ hy0.ne']
      have : (1 : ℝ) < c := by exact_mod_cast (by omega : 1 < c)
      have := inv_pos.2 hy0
      linarith
    · rcases lt_or_ge d' c' with h6 | h6
      · -- the general step
        refine cf_cons q hUM' hy ?_ (ih c'.toNat (by omega) _ hUM' (by simp; omega) (by simpa using h5) (by simpa using h6) y hy hy1)
        have h7 : d' ≤ d := by
          by_contra hcon
          push Not at hcon
          rcases hε with h | h <;> rw [h] at hrel <;> nlinarith
        simp only [mob, dn, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have r1 : (0 : ℝ) < c' := by exact_mod_cast hc'0
        have r2 : (0 : ℝ) < d' := by exact_mod_cast h5
        have r3 : (c' : ℝ) + 1 ≤ c := by exact_mod_cast h2
        have r4 : (d' : ℝ) ≤ d := by exact_mod_cast h7
        rw [one_lt_div (by positivity)]
        nlinarith
      · -- `c' = d' = 1`
        have h7 : c' * (c - d) ≤ 1 := by
          rcases hε with h | h <;> rw [h] at hrel <;> nlinarith
        have h8 : c' = 1 := by nlinarith
        have h9 : c - d = 1 := by rw [h8] at h7; omega
        have h10 : d' = 1 := by
          rw [h8, one_mul] at hrel
          rcases hε with h | h <;> rw [h] at hrel
          · exfalso; nlinarith
          · have : c * d' = c * 1 := by linarith
            exact mul_left_cancel₀ hc0.ne' this
        have e : !![c, d; c', d'] = Am d * (Am 1 * 1) := by
          rw [mul_one, h8, h10]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]
          linarith
        rw [e]
        have hU1 : Un (Am 1 * 1) := (Un.Am 1).mul Un.one
        have k1 := cf_cons 1 Un.one hy (by rwa [mob_one]) cf_one
        have k2 : 1 < mob (Am 1 * 1) y := by
          rw [mul_one, mob_Am _ _ hy0.ne']; have := inv_pos.2 hy0; push_cast; linarith
        have k3 := cf_cons d hU1 hy k2 k1
        refine cf_cons q ((Un.Am d).mul hU1) hy ?_ k3
        rw [mob_mul (Un.Am d) hU1 hy, mob_Am _ _ (by linarith)]
        have r1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have := inv_pos.2 (by linarith : 0 < mob (Am 1 * 1) y)
        linarith

/-! ## The common tail -/

theorem step_row (g : M2) (α : ℝ) (n : ℕ) :
    (g * Pm α (n + 1)) 1 0 = ⌊cq α n⌋ * (g * Pm α n) 1 0 + (g * Pm α n) 1 1 ∧ (g * Pm α (n + 1)) 1 1 = (g * Pm α n) 1 0 := by
  rw [Pm, ← mul_assoc]
  constructor
  · rw [Matrix.mul_apply]; simp [Am, Fin.sum_univ_two]; ring
  · rw [Matrix.mul_apply]; simp [Am, Fin.sum_univ_two]

theorem exists_same_sign {g : M2} (hg : Un g) {α : ℝ} (hα : Irrational α) (k : ℕ) : ∀ n, 1 ≤ n →
    |(g * Pm α n) 1 0| + |(g * Pm α n) 1 1| ≤ k → ∃ n', n ≤ n' ∧ 0 < (g * Pm α n') 1 0 * (g * Pm α n') 1 1 := by
  have hfl : ∀ n, 1 ≤ n → 1 ≤ ⌊cq α n⌋ := fun n hn => by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact one_le_floor (one_lt_cq hα j)
  induction k with
  | zero =>
    intro n _ h
    exfalso
    have h1 := (hg.mul (un_Pm α n)).row
    have h2 := abs_nonneg ((g * Pm α n) 1 0)
    have h3 := abs_nonneg ((g * Pm α n) 1 1)
    push_cast at h
    rcases h1 with h1 | h1 <;> have := abs_pos.2 h1 <;> linarith
  | succ k ih =>
    intro n hn h
    have hrow := (hg.mul (un_Pm α n)).row
    obtain ⟨s1, s2⟩ := step_row g α n
    obtain ⟨t1, t2⟩ := step_row g α (n + 1)
    have a1 := hfl n hn
    have a2 := hfl (n + 1) (by omega)
    set u := (g * Pm α n) 1 0
    set v := (g * Pm α n) 1 1
    rcases lt_trichotomy (u * v) 0 with h1 | h1 | h1
    · by_cases h2 : 0 < (g * Pm α (n + 1)) 1 0 * (g * Pm α (n + 1)) 1 1
      · exact ⟨n + 1, by omega, h2⟩
      · obtain ⟨n', h3, h4⟩ := ih (n + 1) (by omega) (by
          rw [s1, s2] at h2 ⊢
          push Not at h2
          push_cast at h
          rcases lt_trichotomy u 0 with hu | hu | hu
          · have hv : 0 < v := by nlinarith
            have h5 : 0 ≤ ⌊cq α n⌋ * u + v := by nlinarith
            rw [abs_of_neg hu, abs_of_pos hv] at h
            rw [abs_of_nonneg h5, abs_of_neg hu]
            nlinarith
          · rw [hu] at h1; simp at h1
          · have hv : v < 0 := by nlinarith
            have h5 : ⌊cq α n⌋ * u + v ≤ 0 := by nlinarith
            rw [abs_of_pos hu, abs_of_neg hv] at h
            rw [abs_of_nonpos h5, abs_of_pos hu]
            nlinarith)
        exact ⟨n', by omega, h4⟩
    · rcases mul_eq_zero.1 h1 with hu | hv
      · have hv : v ≠ 0 := by rcases hrow with h | h; · exact absurd hu h
                              · exact h
        refine ⟨n + 1 + 1, by omega, ?_⟩
        rw [t1, t2, s1, s2, hu]
        have := mul_self_pos.2 hv
        simp only [mul_zero, zero_add, add_zero]
        nlinarith
      · have hu : u ≠ 0 := by rcases hrow with h | h; · exact h
                              · exact absurd hv h
        refine ⟨n + 1, by omega, ?_⟩
        rw [s1, s2, hv, add_zero]
        have := mul_self_pos.2 hu
        nlinarith
    · exact ⟨n, le_rfl, h1⟩

/-- **`α` and `g α` have a common tail**: for arbitrarily large `n` some `m` has `g · Pm α n = ± Pm (g α) m`, with the same complete
quotient. -/
theorem exists_common_tail {g : M2} (hg : Un g) {α : ℝ} (hα : Irrational α) (K : ℕ) : ∃ n m, K ≤ n ∧
    (g * Pm α n = Pm (mob g α) m ∨ g * Pm α n = -Pm (mob g α) m) ∧ cq (mob g α) m = cq α n := by
  obtain ⟨n', h1, h2⟩ := exists_same_sign hg hα (|(g * Pm α (K + 1)) 1 0| + |(g * Pm α (K + 1)) 1 1|).toNat (K + 1) (by omega)
    (by rw [Int.toNat_of_nonneg (by positivity)])
  obtain ⟨s1, s2⟩ := step_row g α n'
  have a1 : 1 ≤ ⌊cq α n'⌋ := by
    obtain ⟨j, rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
    exact one_le_floor (one_lt_cq hα j)
  have hU := hg.mul (un_Pm α (n' + 1))
  have hy := irrational_cq hα (n' + 1)
  have hy1 := one_lt_cq hα n'
  have hval : mob (g * Pm α (n' + 1)) (cq α (n' + 1)) = mob g α := by
    rw [mob_mul hg (un_Pm _ _) hy, mob_Pm hα]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · obtain ⟨m, h3, h4⟩ := exists_cf ((g * Pm α (n' + 1)) 1 0).toNat _ hU
      (by rw [Int.toNat_of_nonneg]; rw [s1]; nlinarith) (by rw [s2]; exact hu) (by rw [s1, s2]; nlinarith) _ hy hy1
    rw [hval] at h3 h4
    exact ⟨n' + 1, m, by omega, Or.inl h3, h4⟩
  · obtain ⟨m, h3, h4⟩ := exists_cf ((-(g * Pm α (n' + 1))) 1 0).toNat _ hU.neg
      (by rw [Int.toNat_of_nonneg]; rw [Matrix.neg_apply, s1]; nlinarith) (by rw [Matrix.neg_apply, s2]; linarith)
      (by rw [Matrix.neg_apply, Matrix.neg_apply, s1, s2]; nlinarith) _ hy hy1
    rw [mob_neg, hval] at h3 h4
    exact ⟨n' + 1, m, by omega, Or.inr (by rw [← h3, neg_neg]), h4⟩

/-! ## The Gauss map -/

/-- **The complete quotients of `1/x` are the inverses of the orbit of `x`.** -/
theorem cq_inv (x : ℝ) (n : ℕ) : cq x⁻¹ n = (gaussMap^[n] x)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cq, ih, Function.iterate_succ_apply', gaussMap]

/-- The product of the complete quotients is the multiplier of the orbit. -/
theorem prod_cq {x : ℝ} {n : ℕ} (h : gaussMap^[n] x = x) : ∏ i ∈ Finset.range n, cq x⁻¹ (i + 1) = mult n x := by
  rw [mult]
  have h1 : ∀ i, cq x⁻¹ (i + 1) = (gaussMap^[i + 1] x)⁻¹ := fun i => cq_inv x _
  simp_rw [h1]
  rcases n with _ | n
  · simp
  · rw [Finset.prod_range_succ, h, Finset.prod_range_succ']
    simp

/-- A periodic point of `(0, 1)` is irrational. -/
theorem irrational_of_periodic {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Set.Ioo (0 : ℝ) 1) : Irrational x := by
  -- the denominators of a rational orbit decrease
  rintro ⟨q, rfl⟩
  have key : ∀ k : ℕ, ∀ q : ℚ, q.num.natAbs ≤ k → (∀ i, gaussMap^[i] (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) → False := by
    intro k
    induction k with
    | zero =>
      intro q h1 h2
      have h3 := (h2 0).1
      have h4 : q.num = 0 := by omega
      rw [Rat.num_eq_zero] at h4
      simp [h4] at h3
    | succ k ih =>
      intro q h1 h2
      have h3 : gaussMap (q : ℝ) = ((Int.fract q⁻¹ : ℚ) : ℝ) := by rw [gaussMap]; push_cast; rfl
      have h0' : (0 : ℝ) < (q : ℝ) := (h2 0).1
      have h0 : 0 < q := by exact_mod_cast h0'
      refine ih (Int.fract q⁻¹) ?_ fun i => ?_
      · have h5 := Rat.fract_inv_num_lt_num_of_pos h0
        have h6 : 0 ≤ (Int.fract q⁻¹).num := Rat.num_nonneg.2 (Int.fract_nonneg _)
        have h7 : 0 < q.num := Rat.num_pos.2 h0
        omega
      · rw [← h3, ← Function.iterate_succ_apply]; exact h2 (i + 1)
  exact key _ q le_rfl hx

end RH.GravityLaw.ClassicalLimit
