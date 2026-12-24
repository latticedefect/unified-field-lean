import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.GaussReduction
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.SelbergProduct
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The closed orbits of the era map are the hyperbolic classes of the modular group

* `fix_exists`: an integer matrix of determinant `±1` that is hyperbolic with a positive eigenvalue has an irrational fixed point at
  which its denominator is the eigenvalue greater than `1`.
* `reduce`: it is conjugate to the matrix of a closed orbit of the Gauss map, run some number of times.
* `stab`: the matrices that fix `1/x`, `x` periodic, are `±` the powers of the matrix of the orbit.
* `orbitClasses`: **the primitive closed orbits of the square of the Gauss map are in bijection with the primitive hyperbolic
  classes of `SL₂(ℤ)`, with the same lengths.**

On the proof path: it makes the product over the billiard's orbits in Mayer's identity the Selberg zeta function of the modular
surface.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open RH.BilliardBound Set
open scoped MatrixGroups

/-! ## Fixed points -/

/-- The two linear relations at a fixed point. -/
theorem fix_rel {M : M2} (hM : Un M) {y : ℝ} (hy : Irrational y) (h : mob M y = y) :
    (M 0 0 : ℝ) * y + M 0 1 = dn M y * y := by
  rw [mob, div_eq_iff (dn_ne hM hy)] at h; linarith

/-- The trace is `λ + det/λ`. -/
theorem trace_fix {M : M2} (hM : Un M) {y : ℝ} (hy : Irrational y) (h : mob M y = y) :
    dn M y * (M.trace : ℝ) = dn M y ^ 2 + (M.det : ℝ) := by
  have h1 := fix_rel hM hy h
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  unfold dn at *
  push_cast
  linear_combination (M 1 0 : ℝ) * h1

theorem lower_ne_zero {M : M2} (hM : Un M) {y : ℝ} (h1 : dn M y ≠ 1) (h2 : dn M y ≠ -1) :
    M 1 0 ≠ 0 := by
  intro h0
  have hd : dn M y = M 1 1 := by simp [dn, h0]
  unfold Un at hM
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hM
  have h3 : M 1 1 = 1 ∨ M 1 1 = -1 := by
    refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
    rcases hM with h | h
    · exact ⟨M 0 0, by linarith⟩
    · exact ⟨-M 0 0, by linarith⟩
  rcases h3 with h | h <;> rw [hd, h] at h1 h2
  · exact h1 (by simp)
  · exact h2 (by simp)

/-- The fixed point with denominator greater than `1` is unique. -/
theorem fix_unique {M : M2} (hM : Un M) {y y' : ℝ} (hy : Irrational y) (hy' : Irrational y') (h : mob M y = y)
    (h' : mob M y' = y') (h1 : 1 < dn M y) (h1' : 1 < dn M y') : y = y' := by
  have hc := lower_ne_zero hM h1.ne' (by linarith)
  have t := trace_fix hM hy h
  have t' := trace_fix hM hy' h'
  have hd : (M.det : ℝ) = 1 ∨ (M.det : ℝ) = -1 := by
    rcases hM with h | h <;> rw [h] <;> simp
  have h2 : dn M y = dn M y' := by
    have h3 : (dn M y - dn M y') * (dn M y * dn M y' - M.det) = 0 := by linear_combination dn M y * t' - dn M y' * t
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exfalso
      rcases hd with h5 | h5 <;> rw [h5] at h4 <;> nlinarith
  have hc' : (M 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  unfold dn at h2
  exact mul_left_cancel₀ hc' (by linarith)

/-- Hyperbolic with a positive eigenvalue. -/
def Hyp (M : M2) : Prop := (M.det = 1 ∧ 2 < M.trace) ∨ (M.det = -1 ∧ 0 < M.trace)

theorem Hyp.un {M : M2} (h : Hyp M) : Un M := h.imp And.left And.left

theorem fix_exists {M : M2} (h : Hyp M) : ∃ y, Irrational y ∧ mob M y = y ∧ 1 < dn M y := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨M 0 0, M 0 1, M 1 0, M 1 1, Matrix.eta_fin_two M⟩
  unfold Hyp at h
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  set D : ℤ := (a + d) ^ 2 - 4 * (a * d - b * c) with hD
  have hDs : ¬IsSquare D := by
    rintro ⟨r, hr⟩
    have h1 : D = |r| ^ 2 := by rw [hr, sq_abs]; ring
    have h2 := abs_nonneg r
    generalize |r| = r at h1 h2
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hD, h3] at h1
    · have h5 : r < a + d := by nlinarith
      have h6 : a + d - 1 < r := by nlinarith
      omega
    · have h5 : a + d < r := by nlinarith
      have h6 : r < a + d + 2 := by nlinarith
      have h7 : r = a + d + 1 := by omega
      rw [h7] at h1
      have h8 : 2 * (a + d) = 3 := by nlinarith
      omega
  have hD0 : 0 ≤ D := by
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hD, h3] <;> nlinarith
  have hirr : Irrational (√(D : ℝ)) := (irrational_sqrt_intCast_iff).2 ⟨hDs, hD0⟩
  have hsq : √(D : ℝ) ^ 2 = ((a : ℝ) + d) ^ 2 - 4 * (a * d - b * c) := by
    rw [Real.sq_sqrt (by exact_mod_cast hD0), hD]; push_cast; ring
  have hs0 : 0 ≤ √(D : ℝ) := Real.sqrt_nonneg _
  have hc : c ≠ 0 := by
    rintro rfl
    refine hDs ⟨a - d, ?_⟩
    rw [hD]; ring
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hdn : dn !![a, b; c, d] (((a : ℝ) - d + √(D : ℝ)) / (2 * c)) = ((a : ℝ) + d + √(D : ℝ)) / 2 := by
    simp only [dn, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp; ring
  have h1 : 1 < ((a : ℝ) + d + √(D : ℝ)) / 2 := by
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have : (2 : ℝ) < a + d := by exact_mod_cast h4
      linarith
    · have h5 : (1 : ℝ) ≤ a + d := by exact_mod_cast h4
      have h6 : ((a : ℝ) * d - b * c) = -1 := by exact_mod_cast h3
      rw [h6] at hsq
      nlinarith
  refine ⟨_, ?_, ?_, by rw [hdn]; exact h1⟩
  · have := ((hirr.intCast_add (a - d)).div_intCast (m := 2 * c) (by simp [hc]))
    push_cast at this
    exact this
  · rw [mob, hdn, div_eq_iff (by linarith)]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination (-1 : ℝ) * hsq

/-! ## Reduction -/

theorem prod_cq_pos {α : ℝ} (h : Irrational α) (n : ℕ) : 0 < ∏ i ∈ Finset.range n, cq α (i + 1) :=
  Finset.prod_pos fun i _ => by linarith [one_lt_cq h i]

theorem prod_cq_lt {α : ℝ} (h : Irrational α) {m n : ℕ}
    (hlt : ∏ i ∈ Finset.range n, cq α (i + 1) < ∏ i ∈ Finset.range m, cq α (i + 1)) : n < m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcon
  rw [Finset.prod_range_add] at hlt
  have h1 : 1 ≤ ∏ i ∈ Finset.range k, cq α (m + i + 1) := Finset.one_le_prod₀ fun i _ => (one_lt_cq h _).le
  have h2 := prod_cq_pos h m
  nlinarith

theorem dn_neg (M : M2) (y : ℝ) : dn (-M) y = -dn M y := by simp [dn]; ring

/-- The number of partial quotients in the common tail can be raised by one. -/
theorem tail_succ {g : M2} {α β : ℝ} {n m : ℕ} (h : g * Pm α n = Pm β m) (hq : cq β m = cq α n) :
    g * Pm α (n + 1) = Pm β (m + 1) ∧ cq β (m + 1) = cq α (n + 1) := by
  refine ⟨by rw [Pm, ← mul_assoc, h, Pm, hq], by rw [cq, cq, hq]⟩

/-- **Reduction**: a hyperbolic matrix is conjugate, by a matrix of determinant `1`, to the matrix of a periodic point `x` of the
Gauss map after `k ≥ 1` steps with `x` back at its place. -/
theorem reduce {M : M2} (h : Hyp M) : ∃ (P : M2) (x : ℝ) (k : ℕ), P.det = 1 ∧ 0 < k ∧ (∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) ∧
    gaussMap^[k] x = x ∧ M * P = P * Pm x⁻¹ k := by
  obtain ⟨α, hα, hfix, h1⟩ := fix_exists h
  obtain ⟨n, m, hn, hs, hq⟩ := exists_common_tail h.un hα 1
  rw [hfix] at hs hq
  have hval : dn (M * Pm α n) (cq α n) = dn M α * ∏ i ∈ Finset.range n, cq α (i + 1) := by
    rw [dn_mul _ (un_Pm α n) (irrational_cq hα n), mob_Pm hα, dn_Pm hα]
  have hpn := prod_cq_pos hα n
  have hpm := prod_cq_pos hα m
  have hs' : M * Pm α n = Pm α m := by
    refine hs.resolve_right fun h2 => ?_
    rw [h2, dn_neg, ← hq, dn_Pm hα] at hval
    nlinarith
  have hlt : n < m := by
    refine prod_cq_lt hα ?_
    rw [hs', ← hq, dn_Pm hα] at hval
    rw [hval]; nlinarith
  -- make the determinant `1`
  obtain ⟨n, m, hn, hlt, hs, hq, hdet⟩ : ∃ n m, 1 ≤ n ∧ n < m ∧ M * Pm α n = Pm α m ∧ cq α m = cq α n ∧ (Pm α n).det = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · exact ⟨n, m, hn, hlt, hs', hq, by rw [det_Pm, he.neg_one_pow]⟩
    · obtain ⟨h2, h3⟩ := tail_succ hs' hq
      exact ⟨n + 1, m + 1, by omega, by omega, h2, h3, by rw [det_Pm, ho.add_one.neg_one_pow]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h4 : ∀ i, (gaussMap^[i] (cq α n)⁻¹)⁻¹ = cq α (n + i) := fun i => by
    rw [← cq_inv, inv_inv, cq_add]
  have h5 : ∀ i, gaussMap^[i] (cq α n)⁻¹ = (cq α (n + i))⁻¹ := fun i => by rw [← h4, inv_inv]
  refine ⟨Pm α n, (cq α n)⁻¹, k + 1, hdet, by omega, fun i => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, n + i = j + 1 := ⟨n + i - 1, by omega⟩
    rw [h5, hj]
    have := one_lt_cq hα j
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ this⟩
  · rw [h5, ← add_assoc, hq]
  · rw [hs, inv_inv, add_assoc, Pm_add]

theorem Un.mul_right_cancel {A B P : M2} (hP : Un P) (h : A * P = B * P) : A = B := by
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (by rcases hP with h | h <;> rw [h] <;> simp)
  exact hu.mul_right_cancel h

theorem Un.mul_left_cancel {A B P : M2} (hP : Un P) (h : P * A = P * B) : A = B := by
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (by rcases hP with h | h <;> rw [h] <;> simp)
  exact hu.mul_left_cancel h

theorem cq_mul {α : ℝ} {N : ℕ} (h : cq α N = α) (j : ℕ) : cq α (N * j) = α := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, cq_add, ih, h]

theorem Pm_mul {α : ℝ} {N : ℕ} (h : cq α N = α) (j : ℕ) : Pm α (N * j) = Pm α N ^ j := by
  induction j with
  | zero => simp [Pm]
  | succ j ih => rw [Nat.mul_succ, Pm_add, cq_mul h, ih, pow_succ]

/-- **The stabiliser of a periodic point**: the matrices fixing `α = cq α N` are `±` the powers of `Pm α N`, when equal complete
quotients along the relation are `N` apart. -/
theorem stab {g : M2} (hg : Un g) {α : ℝ} (hα : Irrational α) (hfix : mob g α = α) {N : ℕ} (hN : cq α N = α)
    (hper : ∀ m n, (g * Pm α n = Pm α m ∨ g * Pm α n = -Pm α m) → cq α m = cq α n → n ≤ m → N ∣ m - n)
    (hper' : ∀ m n, (g * Pm α n = Pm α m ∨ g * Pm α n = -Pm α m) → cq α m = cq α n → m ≤ n → N ∣ n - m) :
    ∃ j : ℕ, g = Pm α N ^ j ∨ g = -Pm α N ^ j ∨ g * Pm α N ^ j = 1 ∨ g * Pm α N ^ j = -1 := by
  obtain ⟨n, m, -, hs, hq⟩ := exists_common_tail hg hα 0
  rw [hfix] at hs hq
  rcases le_total n m with h | h
  · obtain ⟨j, hj⟩ := hper m n hs hq h
    have e : Pm α m = Pm α N ^ j * Pm α n := by
      rw [show m = N * j + n by omega, Pm_add, cq_mul hN, Pm_mul hN]
    rw [e] at hs
    refine ⟨j, ?_⟩
    rcases hs with h1 | h1
    · exact Or.inl ((un_Pm α n).mul_right_cancel h1)
    · exact Or.inr (Or.inl ((un_Pm α n).mul_right_cancel (by rw [h1, neg_mul])))
  · obtain ⟨j, hj⟩ := hper' m n hs hq h
    have e : Pm α n = Pm α N ^ j * Pm α m := by
      rw [show n = N * j + m by omega, Pm_add, cq_mul hN, Pm_mul hN]
    rw [e, ← mul_assoc] at hs
    refine ⟨j, ?_⟩
    rcases hs with h1 | h1
    · exact Or.inr (Or.inr (Or.inl ((un_Pm α m).mul_right_cancel (by rw [h1, one_mul]))))
    · exact Or.inr (Or.inr (Or.inr ((un_Pm α m).mul_right_cancel (by rw [h1, neg_mul, one_mul]))))

/-! ## The matrix of a closed orbit -/

theorem inv_irr {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) : Irrational x⁻¹ := (irrational_of_periodic hx).inv

theorem cq_inv_fix {x : ℝ} {N : ℕ} (h : gaussMap^[N] x = x) : cq x⁻¹ N = x⁻¹ := by rw [cq_inv, h]

theorem mob_orbit {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) {N : ℕ} (h : gaussMap^[N] x = x) :
    mob (Pm x⁻¹ N) x⁻¹ = x⁻¹ := by
  have := mob_Pm (inv_irr hx) N
  rwa [cq_inv_fix h] at this

theorem dn_orbit {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) {N : ℕ} (h : gaussMap^[N] x = x) :
    dn (Pm x⁻¹ N) x⁻¹ = mult N x := by
  have := dn_Pm (inv_irr hx) N
  rwa [cq_inv_fix h, prod_cq h] at this

theorem gauss_of_cq {x : ℝ} {m n : ℕ} (h : cq x⁻¹ m = cq x⁻¹ n) : gaussMap^[m] x = gaussMap^[n] x := by
  rw [cq_inv, cq_inv] at h; exact inv_injective h

theorem sign_det {A : M2} {B : M2} (h : A = B ∨ A = -B) : A.det = B.det := by
  rcases h with h | h <;> rw [h]
  rw [Matrix.det_neg]; simp

/-- Equal determinants give equal parities. -/
theorem parity_of {g : M2} (hg : g.det = 1) {α β : ℝ} {m n : ℕ} (h : g * Pm α n = Pm β m ∨ g * Pm α n = -Pm β m) :
    Even (m + n) := by
  have h1 := sign_det h
  rw [Matrix.det_mul, hg, one_mul, det_Pm, det_Pm] at h1
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · exact hm.add hn
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h1; norm_num at h1
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h1; norm_num at h1
  · exact hm.add_odd hn

theorem per_orbit {x : ℝ} (hx : x ∈ Per) : gaussMap^[2 * per x] x = x := by
  have := (per_fix hx 0).2
  simpa using this

/-- Equal iterates an even number of steps apart are a multiple of the period apart. -/
theorem dvd_of_iterate {x : ℝ} (hx : x ∈ Per) {m n : ℕ} (hle : n ≤ m) (he : Even (m + n))
    (h : gaussMap^[m] x = gaussMap^[n] x) : 2 * per x ∣ m - n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have he' : Even d := by
    have : n + d + n = d + 2 * n := by ring
    rw [this] at he
    exact (Nat.even_add.1 he).2 (even_two_mul n)
  obtain ⟨e, rfl⟩ := he'
  rw [Nat.add_sub_cancel_left, ← two_mul] at *
  refine mul_dvd_mul_left 2 (fix_iff.1 ?_)
  -- go round to a multiple of the period
  have h1 : gaussMap^[2 * per x * n] x = x := (show Function.IsPeriodicPt gaussMap (2 * per x) x from per_orbit hx).mul_const n
  have hle' : n ≤ 2 * per x * n := Nat.le_mul_of_pos_left n (by have := per_pos hx; omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hle'
  rw [iterate_gaussSq]
  calc gaussMap^[2 * e] x = gaussMap^[2 * e] (gaussMap^[c + n] x) := by rw [← hc, h1]
    _ = gaussMap^[c] (gaussMap^[n + 2 * e] x) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; ring
    _ = x := by rw [h, ← Function.iterate_add_apply, ← hc, h1]

/-- **The matrix of the closed orbit** of `x`, an element of `SL₂(ℤ)`. -/
def Cx (x : Per) : SL(2, ℤ) := ⟨Pm (x : ℝ)⁻¹ (2 * per x), by rw [det_Pm, pow_mul]; norm_num⟩

theorem Cx_val (x : Per) : (Cx x : M2) = Pm (x : ℝ)⁻¹ (2 * per x) := rfl

theorem un_SL (g : SL(2, ℤ)) : Un (g : M2) := Or.inl g.2

/-- The eigenvalue of the orbit. -/
def lamx (x : Per) : ℝ := mult (2 * per (x : ℝ)) x

theorem one_lt_lamx (x : Per) : 1 < lamx x := by
  have h := three_halves_le_mult (by have := per_pos x.2; positivity) (per_fix x.2 0)
  rw [zero_add, one_mul] at h
  rw [lamx]; linarith

theorem mob_Cx (x : Per) : mob (Cx x : M2) (x : ℝ)⁻¹ = (x : ℝ)⁻¹ := mob_orbit (orbit_mem_per x.2) (per_orbit x.2)

theorem dn_Cx (x : Per) : dn (Cx x : M2) (x : ℝ)⁻¹ = lamx x := dn_orbit (orbit_mem_per x.2) (per_orbit x.2)

theorem trace_Cx (x : Per) : ((Cx x : M2).trace : ℝ) = lamx x + (lamx x)⁻¹ := by
  have h := trace_fix (un_SL (Cx x)) (inv_irr (orbit_mem_per x.2)) (mob_Cx x)
  have h0 := one_lt_lamx x
  rw [dn_Cx, (Cx x).2] at h
  have h1 : lamx x ≠ 0 := by linarith
  field_simp
  push_cast at h
  linarith

/-- The denominators of powers multiply at a fixed point. -/
theorem dn_pow {M : M2} (hM : Un M) {y : ℝ} (hy : Irrational y) (h : mob M y = y) (j : ℕ) :
    Un (M ^ j) ∧ mob (M ^ j) y = y ∧ dn (M ^ j) y = dn M y ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact Un.one, by rw [pow_zero, mob_one], by simp [dn]⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by rw [pow_succ]; exact h1.mul hM, by rw [pow_succ, mob_mul h1 hM hy, h, h2], ?_⟩
    rw [pow_succ, dn_mul _ hM hy, h, h3, pow_succ]

/-- **The elements of `SL₂(ℤ)` that fix the end of a closed orbit** are `±` the powers of its matrix. -/
theorem stab_SL (x : Per) (g : SL(2, ℤ)) (h : mob (g : M2) (x : ℝ)⁻¹ = (x : ℝ)⁻¹) : ∃ j : ℤ, g = Cx x ^ j ∨ g = -Cx x ^ j := by
  have hirr := inv_irr (orbit_mem_per x.2)
  obtain ⟨j, hj⟩ := stab (un_SL g) hirr h (N := 2 * per (x : ℝ)) (cq_inv_fix (per_orbit x.2))
    (fun m n h1 h2 h3 => dvd_of_iterate x.2 h3 (parity_of g.2 h1) (gauss_of_cq h2))
    (fun m n h1 h2 h3 => dvd_of_iterate x.2 h3 (by rw [add_comm]; exact parity_of g.2 h1) (gauss_of_cq h2).symm)
  have hc : ∀ A B : SL(2, ℤ), (A : M2) = B → A = B := fun A B h => Subtype.ext h
  rcases hj with hj | hj | hj | hj
  · exact ⟨j, Or.inl (hc _ _ (by rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_pow]; exact hj))⟩
  · exact ⟨j, Or.inr (hc _ _ (by
      rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_pow]; exact hj))⟩
  · refine ⟨-j, Or.inl ?_⟩
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (hc _ _ (by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]; exact hj))
  · refine ⟨-j, Or.inr ?_⟩
    rw [zpow_neg, zpow_natCast]
    have h1 : -g * Cx x ^ j = 1 := hc _ _ (by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
        Matrix.SpecialLinearGroup.coe_neg, neg_mul]
      exact neg_eq_iff_eq_neg.2 hj)
    rw [← eq_inv_of_mul_eq_one_left h1, neg_neg]

theorem abs_dn_zpow (x : Per) (j : ℤ) : |dn ((Cx x ^ j : SL(2, ℤ)) : M2) (x : ℝ)⁻¹| = lamx x ^ j := by
  have hirr := inv_irr (orbit_mem_per x.2)
  have h0 := one_lt_lamx x
  have hp : ∀ n : ℕ, dn ((Cx x ^ n : SL(2, ℤ)) : M2) (x : ℝ)⁻¹ = lamx x ^ n := fun n => by
    rw [Matrix.SpecialLinearGroup.coe_pow, (dn_pow (un_SL _) hirr (mob_Cx x) n).2.2, dn_Cx]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, hp, abs_of_pos (by positivity)]
  · have h1 := dn_mul ((Cx x ^ (-(n : ℤ)) : SL(2, ℤ)) : M2) (un_SL (Cx x ^ n)) hirr
    have h2 : mob ((Cx x ^ n : SL(2, ℤ)) : M2) (x : ℝ)⁻¹ = (x : ℝ)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.coe_pow]; exact (dn_pow (un_SL _) hirr (mob_Cx x) n).2.1
    rw [h2, hp, ← Matrix.SpecialLinearGroup.coe_mul, zpow_neg, zpow_natCast, inv_mul_cancel] at h1
    have h3 : dn ((1 : SL(2, ℤ)) : M2) (x : ℝ)⁻¹ = 1 := by simp [dn]
    rw [h3] at h1
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, eq_inv_of_mul_eq_one_left h1.symm, abs_of_pos (by positivity)]

/-! ## The bijection -/

/-- A primitive hyperbolic matrix: trace greater than `2`, and not `± δᵏ` with `|k| ≠ 1`. -/
def IsPrimHyp (γ : SL(2, ℤ)) : Prop :=
  2 < (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ∧ ∀ (δ : SL(2, ℤ)) (k : ℤ), γ = δ ^ k ∨ γ = -δ ^ k → k.natAbs = 1

/-- The primitive hyperbolic classes of the modular group. -/
def HypClass : Type := {c : ConjClasses SL(2, ℤ) // ∃ γ, ConjClasses.mk γ = c ∧ IsPrimHyp γ}

/-- The trace of a class. -/
def classTrace (c : HypClass) : ℝ := ((c.2.choose : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)

/-- The length of the closed geodesic of a class: `2 cosh (ℓ/2) = tr`. -/
def classLen (c : HypClass) : ℝ := 2 * Real.arcosh (classTrace c / 2)

theorem trace_conj {γ δ : SL(2, ℤ)} (h : IsConj γ δ) : (γ : M2).trace = (δ : M2).trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel,
    one_mul]

theorem two_lt_trace_Cx (x : Per) : 2 < (Cx x : M2).trace := by
  have h := trace_Cx x
  have h0 := one_lt_lamx x
  have h1 : (2 : ℝ) < ((Cx x : M2).trace : ℝ) := by
    rw [h]
    have : lamx x + (lamx x)⁻¹ - 2 = (lamx x - 1) ^ 2 / lamx x := by field_simp; ring
    have h2 : 0 < (lamx x - 1) ^ 2 / lamx x := div_pos (by nlinarith) (by linarith)
    linarith
  exact_mod_cast h1

/-- What commutes with the matrix of the orbit fixes its end. -/
theorem fix_of_commute {M g : M2} (hM : Un M) (hg : Un g) {y : ℝ} (hy : Irrational y) (hfix : mob M y = y) (h1 : 1 < dn M y)
    (hc : M * g = g * M) : mob g y = y := by
  have hy' := irrational_mob hg hy
  have h2 : mob M (mob g y) = mob g y := by rw [← mob_mul hM hg hy, hc, mob_mul hg hM hy, hfix]
  have h3 : dn M (mob g y) = dn M y := by
    have e1 := dn_mul M hg hy
    have e2 := dn_mul g hM hy
    rw [hfix] at e2
    rw [hc, e2, mul_comm] at e1
    exact (mul_right_cancel₀ (dn_ne hg hy) e1).symm
  exact fix_unique hM hy' hy h2 hfix (by rw [h3]; exact h1) h1

theorem prim_Cx (x : Per) : IsPrimHyp (Cx x) := by
  refine ⟨two_lt_trace_Cx x, fun δ k hk => ?_⟩
  have hirr := inv_irr (orbit_mem_per x.2)
  have hcomm : Cx x * δ = δ * Cx x := by
    rcases hk with h | h <;> rw [h]
    · exact ((Commute.refl δ).zpow_left k).eq
    · rw [neg_mul, mul_neg, ((Commute.refl δ).zpow_left k).eq]
  have hfix : mob (δ : M2) (x : ℝ)⁻¹ = (x : ℝ)⁻¹ :=
    fix_of_commute (un_SL (Cx x)) (un_SL δ) hirr (mob_Cx x) (by rw [dn_Cx]; exact one_lt_lamx x)
      (by rw [← Matrix.SpecialLinearGroup.coe_mul, hcomm, Matrix.SpecialLinearGroup.coe_mul])
  obtain ⟨j, hj⟩ := stab_SL x δ hfix
  have hsq : ∀ (A : SL(2, ℤ)) (n : ℤ), (-A) ^ n = A ^ n ∨ (-A) ^ n = -A ^ n := fun A n => by
    rcases Int.even_or_odd n with h | h
    · left; obtain ⟨m, rfl⟩ := h; rw [← two_mul, zpow_mul, zpow_mul]; congr 1; simp
    · right; obtain ⟨m, rfl⟩ := h
      rw [zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_one, zpow_one, mul_neg]; congr 2; simp
  have h1 : Cx x = Cx x ^ (j * k) ∨ Cx x = -Cx x ^ (j * k) := by
    rw [zpow_mul]
    rcases hj with h | h <;> rw [h] at hk
    · exact hk
    · rcases hsq (Cx x ^ j) k with h2 | h2 <;> rw [h2] at hk
      · exact hk
      · rw [neg_neg] at hk; exact hk.symm
  have h2 : |dn (Cx x : M2) (x : ℝ)⁻¹| = lamx x ^ (j * k) := by
    rw [← abs_dn_zpow]
    rcases h1 with h | h
    · exact congrArg (fun A : SL(2, ℤ) => |dn (A : M2) (x : ℝ)⁻¹|) h
    · have := congrArg (fun A : SL(2, ℤ) => |dn (A : M2) (x : ℝ)⁻¹|) h
      simp only [Matrix.SpecialLinearGroup.coe_neg, dn_neg, abs_neg] at this
      exact this
  have h0 := one_lt_lamx x
  rw [dn_Cx, abs_of_pos (by linarith)] at h2
  have h3 : (1 : ℤ) = j * k := zpow_right_injective₀ (by linarith) h0.ne' (by simpa using h2)
  exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one j (by rw [mul_comm]; exact h3.symm))

/-- Two periodic points with conjugate matrices are on one orbit. -/
theorem orbit_of_conj {x y : Per} (h : IsConj (Cx x) (Cx y)) :
    Function.periodicOrbit gaussSq (x : ℝ) = Function.periodicOrbit gaussSq (y : ℝ) := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  have hx := inv_irr (orbit_mem_per x.2)
  have hy := inv_irr (orbit_mem_per y.2)
  have hg' : Cx y * g = g * Cx x := by rw [← hg]; group
  have hgM : (Cx y : M2) * (g : M2) = (g : M2) * (Cx x : M2) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hg', Matrix.SpecialLinearGroup.coe_mul]
  have hg2 := irrational_mob (un_SL g) hx
  have h2 : mob (Cx y : M2) (mob (g : M2) (x : ℝ)⁻¹) = mob (g : M2) (x : ℝ)⁻¹ := by
    rw [← mob_mul (un_SL _) (un_SL _) hx, hgM, mob_mul (un_SL _) (un_SL _) hx, mob_Cx]
  have h3 : dn (Cx y : M2) (mob (g : M2) (x : ℝ)⁻¹) = lamx x := by
    have e1 := dn_mul (Cx y : M2) (un_SL g) hx
    have e2 := dn_mul (g : M2) (un_SL (Cx x)) hx
    rw [mob_Cx, dn_Cx] at e2
    rw [hgM, e2, mul_comm] at e1
    exact (mul_right_cancel₀ (dn_ne (un_SL g) hx) e1).symm
  have h4 : mob (g : M2) (x : ℝ)⁻¹ = (y : ℝ)⁻¹ := fix_unique (un_SL (Cx y)) hg2 hy h2 (mob_Cx y)
    (by rw [h3]; exact one_lt_lamx x) (by rw [dn_Cx]; exact one_lt_lamx y)
  obtain ⟨n, m, -, hs, hq⟩ := exists_common_tail (un_SL g) hx 0
  rw [h4] at hs hq
  have hpar := parity_of g.2 hs
  have h5 : gaussMap^[m] (y : ℝ) = gaussMap^[n] (x : ℝ) := by
    rw [cq_inv, cq_inv] at hq; exact inv_injective hq
  obtain ⟨a, b, h6⟩ : ∃ a b, gaussSq^[a] (y : ℝ) = gaussSq^[b] (x : ℝ) := by
    rcases Nat.even_or_odd m with hm | hm
    · have hn : Even n := (Nat.even_add.1 hpar).1 hm
      obtain ⟨a, rfl⟩ := hm.two_dvd
      obtain ⟨b, rfl⟩ := hn.two_dvd
      exact ⟨a, b, by rw [iterate_gaussSq, iterate_gaussSq, h5]⟩
    · have hn : _root_.Odd n := by
        rcases Nat.even_or_odd n with h | h
        · exact absurd ((Nat.even_add.1 hpar).2 h) (Nat.not_even_iff_odd.2 hm)
        · exact h
      obtain ⟨a, ha⟩ := (hm.add_one).two_dvd
      obtain ⟨b, hb⟩ := (hn.add_one).two_dvd
      refine ⟨a, b, ?_⟩
      rw [iterate_gaussSq, iterate_gaussSq, ← ha, ← hb]
      show gaussMap^[Nat.succ m] (y : ℝ) = gaussMap^[Nat.succ n] (x : ℝ)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h5]
  rw [← Function.periodicOrbit_apply_iterate_eq x.2.2 b, ← Function.periodicOrbit_apply_iterate_eq y.2.2 a, h6]

theorem Cx_step {x y : Per} (h : (y : ℝ) = gaussSq x) : IsConj (Cx x) (Cx y) := by
  have hper : per (y : ℝ) = per (x : ℝ) := by rw [h, per, per, Function.minimalPeriod_apply x.2.2]
  have hy : (y : ℝ)⁻¹ = cq (x : ℝ)⁻¹ 2 := by rw [cq_inv, h]; rfl
  have hd : (Pm (x : ℝ)⁻¹ 2).det = 1 := by rw [det_Pm]; norm_num
  have h1 : Pm (x : ℝ)⁻¹ 2 * Pm (y : ℝ)⁻¹ (2 * per (y : ℝ)) = Pm (x : ℝ)⁻¹ (2 * per (x : ℝ)) * Pm (x : ℝ)⁻¹ 2 := by
    rw [hy, hper, ← Pm_add, add_comm 2, Pm_add, cq_inv_fix (per_orbit x.2)]
  let P : SL(2, ℤ) := ⟨Pm (x : ℝ)⁻¹ 2, hd⟩
  have h2 : P * Cx y = Cx x * P := Subtype.ext h1
  refine (isConj_iff.2 ⟨P, ?_⟩ : IsConj (Cx y) (Cx x)).symm
  rw [h2, mul_inv_cancel_right]

/-- Points of one orbit have conjugate matrices. -/
theorem conj_of_orbit {x y : Per} (h : Function.periodicOrbit gaussSq (x : ℝ) = Function.periodicOrbit gaussSq (y : ℝ)) :
    IsConj (Cx x) (Cx y) := by
  have h1 : (y : ℝ) ∈ Function.periodicOrbit gaussSq (x : ℝ) := by rw [h]; exact Function.self_mem_periodicOrbit y.2.2
  obtain ⟨n, hn⟩ := (Function.mem_periodicOrbit_iff x.2.2).1 h1
  have key : ∀ (n : ℕ) (y : Per), gaussSq^[n] (x : ℝ) = y → IsConj (Cx x) (Cx y) := by
    intro n
    induction n with
    | zero => intro y hy; rw [show x = y from Subtype.ext hy]
    | succ n ih =>
      intro y hy
      have hz : gaussSq^[n] (x : ℝ) ∈ Per := ⟨by rw [iterate_gaussSq]; exact orbit_mem_per x.2 _, by
        obtain ⟨p, hp, hpx⟩ := x.2.2
        exact ⟨p, hp, hpx.apply_iterate n⟩⟩
      refine (ih ⟨_, hz⟩ rfl).trans (Cx_step ?_)
      rw [← hy, Function.iterate_succ_apply']
  exact key n y hn

/-- A periodic point of the Gauss map is one of its square. -/
theorem mem_Per {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) (h : gaussMap^[k] x = x) : x ∈ Per := by
  refine ⟨hx 0, Function.mk_mem_periodicPts hk ?_⟩
  show gaussSq^[k] x = x
  rw [iterate_gaussSq]
  exact (show Function.IsPeriodicPt gaussMap k x from h).const_mul 2

/-- **Every primitive hyperbolic matrix is conjugate to the matrix of a closed orbit.** -/
theorem exists_Cx {γ : SL(2, ℤ)} (h : IsPrimHyp γ) : ∃ x : Per, IsConj (Cx x) γ := by
  obtain ⟨P, x, k, hP, hk, hx, hfix, hM⟩ := reduce (M := (γ : M2)) (Or.inl ⟨γ.2, h.1⟩)
  have hper := mem_Per hx hk hfix
  have hkev : Even k := by
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, hP, γ.2, det_Pm] at h1
    by_contra hcon
    rw [(Nat.not_even_iff_odd.1 hcon).neg_one_pow] at h1
    norm_num at h1
  obtain ⟨r, hr⟩ := dvd_of_iterate (n := 0) hper (Nat.zero_le k) (by simpa using hkev) hfix
  rw [Nat.sub_zero] at hr
  refine ⟨⟨x, hper⟩, ?_⟩
  let Q : SL(2, ℤ) := ⟨P, hP⟩
  have h2 : γ * Q = Q * Cx ⟨x, hper⟩ ^ r := Subtype.ext (by
    show (γ : M2) * P = P * ((Cx ⟨x, hper⟩ ^ r : SL(2, ℤ)) : M2)
    rw [Matrix.SpecialLinearGroup.coe_pow, Cx_val, hM, hr, Pm_mul (cq_inv_fix (per_orbit hper))])
  have h3 : γ = Q * Cx ⟨x, hper⟩ ^ r * Q⁻¹ := by rw [← h2, mul_inv_cancel_right]
  have h4 := h.2 (Q * Cx ⟨x, hper⟩ * Q⁻¹) r (Or.inl (by rw [zpow_natCast, conj_pow]; exact h3))
  have h5 : r = 1 := by simpa using h4
  rw [h5, pow_one] at h3
  exact isConj_iff.2 ⟨Q, h3.symm⟩

/-- The class of an orbit. -/
def orbClass (O : Orb) : HypClass := ⟨ConjClasses.mk (Cx ⟨_, O.2.choose_spec.1⟩), _, rfl, prim_Cx _⟩

theorem orbClass_orbOf (x : Per) : (orbClass (orbOf x)).1 = ConjClasses.mk (Cx x) := by
  refine ConjClasses.mk_eq_mk_iff_isConj.2 (conj_of_orbit ?_)
  exact ((orbOf x).2.choose_spec.2).symm

theorem exists_orbOf (O : Orb) : ∃ x : Per, O = orbOf x := by
  obtain ⟨O, x, hx, rfl⟩ := O
  exact ⟨⟨x, hx⟩, rfl⟩

theorem orbClass_bijective : Function.Bijective orbClass := by
  constructor
  · intro O O' h
    obtain ⟨x, rfl⟩ := exists_orbOf O
    obtain ⟨y, rfl⟩ := exists_orbOf O'
    have h1 := congrArg Subtype.val h
    rw [orbClass_orbOf, orbClass_orbOf, ConjClasses.mk_eq_mk_iff_isConj] at h1
    exact Subtype.ext (orbit_of_conj h1)
  · rintro ⟨c, γ, rfl, hγ⟩
    obtain ⟨x, hx⟩ := exists_Cx hγ
    refine ⟨orbOf x, Subtype.ext ?_⟩
    rw [orbClass_orbOf]
    exact ConjClasses.mk_eq_mk_iff_isConj.2 hx

theorem classLen_orbClass (O : Orb) : classLen (orbClass O) = len O := by
  obtain ⟨x, rfl⟩ := exists_orbOf O
  have h1 := ConjClasses.mk_eq_mk_iff_isConj.1 ((orbClass (orbOf x)).2.choose_spec.1.trans (orbClass_orbOf x))
  have h0 := one_lt_lamx x
  rw [classLen, classTrace, trace_conj h1, trace_Cx, ← Real.cosh_log (by linarith), Real.arcosh_cosh (Real.log_nonneg h0.le),
    len_orbOf, lamx]

/-- **Gauss's reduction**: the primitive closed orbits of the square of the Gauss map correspond to the primitive hyperbolic classes
of the modular group, with the same lengths. -/
theorem orbitClasses : ∃ e : Orb ≃ HypClass, ∀ O, classLen (e O) = len O :=
  ⟨Equiv.ofBijective _ orbClass_bijective, classLen_orbClass⟩

end RH.GravityLaw.ClassicalLimit
