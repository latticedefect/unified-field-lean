import Vendor.Whole.Dec29.SymPower.SymPower
import Vendor.Whole.Dec31.DistinctWaves.Waves

/-!
# The symmetric power of `U(2)`, and when it stays irreducible on a subgroup

First file of "the symmetric powers of a wave are waves". No hypothesis here.

* `choose_symPow`: `C(m,i) Sym^m(g)_{ji} = C(m,j) Sym^m(gᵀ)_{ij}`, from `(s p + q)^m` read in two ways.
* **`usym`**: so in the basis `√C(m,i) xⁱ y^(m−i)` the matrices `Sym^m(g)`, `g ∈ U(2)`, are unitary.
* **`sym_simple`**: let a group act on `ℂ²` by matrices of determinant one. Suppose it has an element with eigenvalues `z, z̄`, `z^(2k) ≠ 1` for `1 ≤ k ≤ m`, no stable line, and enough elements of nonzero trace (`Generic`). Then its action on `Sym^m` is irreducible.
  In the eigenbasis of that element a stable subspace is spanned by monomials; some element has all its entries nonzero; it takes any monomial to one with `x^m` in it, and `x^m` to all of them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePowers

open Matrix Finset
open RH.SymPower RH.GLnGalois RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.DistinctWaves
open scoped ComplexConjugate

/-! ## 1. The matrices -/

/-- **The symmetric power of the transpose.** -/
theorem choose_symPow (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (m + 1)) : (m.choose i : ℂ) * symPow m g j i = (m.choose j : ℂ) * symPow m gᵀ i j := by
  open Polynomial in
  have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
  have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
  rw [symPow_apply_eq_coeff, symPow_apply_eq_coeff]
  obtain ⟨a, ha⟩ : ∃ a, a = g 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = g 0 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = g 1 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = g 1 1 := ⟨_, rfl⟩
  simp only [Matrix.transpose_apply, ← ha, ← hb, ← hc, ← hd]
  let p : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C c
  let q : Polynomial ℂ := Polynomial.C b * Polynomial.X + Polynomial.C d
  -- `(s p + q)^m` over `ℂ[s]`
  have e1 : ((Polynomial.C Polynomial.X * p.map Polynomial.C + q.map Polynomial.C) ^ m).coeff j = ∑ k ∈ range (m + 1), Polynomial.X ^ k * Polynomial.C ((m.choose k : ℂ) * (p ^ k * q ^ (m - k)).coeff j) := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.map_pow, ← Polynomial.map_pow, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, ← mul_assoc, ← Polynomial.map_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_map, ← Polynomial.C_mul, mul_comm (m.choose k : ℂ)]
  have e2 : Polynomial.C Polynomial.X * p.map Polynomial.C + q.map Polynomial.C = Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C b) * Polynomial.X + Polynomial.C (Polynomial.C c * Polynomial.X + Polynomial.C d) := by
    simp only [p, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.C_add, Polynomial.C_mul]; ring
  have e3 : ((Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C b) * Polynomial.X + Polynomial.C (Polynomial.C c * Polynomial.X + Polynomial.C d)) ^ m).coeff j =
      (m.choose j : Polynomial ℂ) * ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (j : ℕ) * (Polynomial.C c * Polynomial.X + Polynomial.C d) ^ (m - j)) := by
    rw [add_pow, Polynomial.finsetSum_coeff, sum_eq_single (j : ℕ)]
    · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]; ring
    · intro k _ hk
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hk)]; ring
    · exact fun h => absurd (mem_range.2 (Nat.lt_succ_iff.2 hj)) h
  have e4 := congrArg (fun F : Polynomial ℂ => F.coeff i) (e1.symm.trans ((congrArg (fun F => (F ^ m).coeff j) e2).trans e3))
  simp only [Polynomial.finsetSum_coeff] at e4
  rw [sum_eq_single (i : ℕ) (fun k _ hk => by rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hk), mul_zero]) (fun h => absurd (mem_range.2 (Nat.lt_succ_iff.2 hi)) h),
    mul_comm (Polynomial.X ^ (i : ℕ)), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul] at e4
  exact e4

/-- `√C(m,i)`. -/
def rt (m : ℕ) (i : Fin (m + 1)) : ℂ := ((√(m.choose i : ℝ) : ℝ) : ℂ)
theorem rt_ne (m : ℕ) (i : Fin (m + 1)) : rt m i ≠ 0 := by
  have : 0 < m.choose i := Nat.choose_pos (Nat.lt_succ_iff.1 i.2)
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast this)).ne'
theorem rt_sq (m : ℕ) (i : Fin (m + 1)) : rt m i * rt m i = (m.choose i : ℂ) := by
  rw [rt, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
theorem rt_conj (m : ℕ) (i : Fin (m + 1)) : conj (rt m i) = rt m i := Complex.conj_ofReal _

/-- The symmetric power in the orthonormal basis. -/
def um (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagonal (fun i => (rt m i)⁻¹) * symPow m g * diagonal (rt m)

theorem diag_inv (m : ℕ) : diagonal (rt m) * diagonal (fun i => (rt m i)⁻¹) = 1 ∧ diagonal (fun i => (rt m i)⁻¹) * diagonal (rt m) = 1 := by
  constructor <;> rw [diagonal_mul_diagonal, ← diagonal_one] <;> congr 1 <;> funext i
  · exact mul_inv_cancel₀ (rt_ne m i)
  · exact inv_mul_cancel₀ (rt_ne m i)

theorem um_mul (m : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) : um m (g * h) = um m g * um m h := by
  unfold um
  rw [map_mul]
  calc _ = diagonal (fun i => (rt m i)⁻¹) * symPow m g * 1 * symPow m h * diagonal (rt m) := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← (diag_inv m).1]; simp only [mul_assoc]

theorem um_one (m : ℕ) : um m 1 = 1 := by rw [um, map_one, mul_one, (diag_inv m).2]

theorem um_star (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : star (um m g) = um m (star g) := by
  have hm : symPow m (g.map conj) = (symPow m g).map conj := symPow_map (starRingEnd ℂ) m g
  ext i j
  have h1 := choose_symPow m (g.map conj) i j
  rw [hm, Matrix.map_apply, ← rt_sq, ← rt_sq] at h1
  have e : (g.map conj)ᵀ = star g := rfl
  rw [e] at h1
  have hi := rt_ne m i
  have hj := rt_ne m j
  rw [Matrix.star_apply, um, um, mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul, Complex.star_def, map_mul, map_mul, map_inv₀, rt_conj, rt_conj]
  field_simp
  linear_combination h1

/-- **The symmetric power of `U(2)`, unitary.** -/
def usym (m : ℕ) : UnitaryRep (ComplexUnitaryGroup₂ 2) (m + 1) where
  toFun U := ⟨um m U.val, by rw [Matrix.mem_unitaryGroup_iff, um_star, ← um_mul, Matrix.mem_unitaryGroup_iff.1 U.2, um_one]⟩
  map_one' := Subtype.ext (um_one m)
  map_mul' U V := Subtype.ext (um_mul m U.val V.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.matrix_mul ((continuous_symPow m).comp continuous_subtype_val)).matrix_mul continuous_const

theorem usym_val (m : ℕ) (U : ComplexUnitaryGroup₂ 2) : (usym m U).val = um m U.val := rfl

/-- **The eigenvalues of the symmetric power.** -/
theorem usym_eigenvalues (m : ℕ) (U : ComplexUnitaryGroup₂ 2) {α β : ℂ} (h1 : α + β = U.val.trace) (h2 : α * β = U.val.det) :
    unitaryMatrixEigenvalues (usym m U) = (range (m + 1)).val.map fun i => α ^ i * β ^ (m - i) := by
  have hc : (um m U.val).charpoly = (symPow m U.val).charpoly := by
    have := Matrix.charpoly_mul_comm (diagonal (fun i => (rt m i)⁻¹)) (symPow m U.val * diagonal (rt m))
    rw [um, mul_assoc, this, mul_assoc, (diag_inv m).1, mul_one]
  have h3 := charpoly_symPow (RingHom.id ℂ) m U.val α β h1 h2
  rw [Polynomial.map_id] at h3
  rw [unitaryMatrixEigenvalues, usym_val, hc, h3]
  exact Polynomial.roots_multiset_prod_X_sub_C ((range (m + 1)).val.map fun i => α ^ i * β ^ (m - i)) ▸ by rw [Multiset.map_map]; rfl

/-! ## 2. Stable subspaces -/

/-- A change of basis. -/
theorem simple_conj {Γ : Type} {d : ℕ} {M A : Γ → Matrix (Fin d) (Fin d) ℂ} {Q Q' : Matrix (Fin d) (Fin d) ℂ} (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) (hA : ∀ z, A z = Q' * M z * Q) (hM : Simple M) : Simple A := by
  refine ⟨hM.1, fun V hV => ?_⟩
  have hst : Stable M (V.comap (Matrix.mulVecLin Q')) := fun g x hx => by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
    have := hV g _ hx
    rwa [hA, Matrix.mulVec_mulVec, mul_assoc, h1, mul_one, ← Matrix.mulVec_mulVec] at this
  have back : ∀ x ∈ V, Q *ᵥ x ∈ V.comap (Matrix.mulVecLin Q') := fun x hx => by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]; exact hx
  rcases hM.2 _ hst with h | h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h3 := back x hx
    rw [h, Submodule.mem_bot] at h3
    have := congrArg (fun y => Q' *ᵥ y) h3
    simpa [Matrix.mulVec_mulVec, h2] using this
  · refine .inr (Submodule.eq_top_iff'.2 fun x => ?_)
    have h3 : Q *ᵥ x ∈ V.comap (Matrix.mulVecLin Q') := h ▸ Submodule.mem_top
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h3

/-- A subspace stable under a diagonal matrix with different entries contains the coordinates of its vectors. -/
theorem coord_mem {d : ℕ} {V : Submodule ℂ (Fin d → ℂ)} {D : Fin d → ℂ} (hD : Function.Injective D) (hV : ∀ x ∈ V, diagonal D *ᵥ x ∈ V) {x : Fin d → ℂ} (hx : x ∈ V) (i : Fin d) : Pi.single i (x i) ∈ V := by
  have key : ∀ T : Finset (Fin d), (fun k => (∏ j ∈ T, (D k - D j)) * x k) ∈ V := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using hx
    | insert j T hj ih =>
      have h := V.sub_mem (hV _ ih) (V.smul_mem (D j) ih)
      convert h using 1
      funext k
      rw [prod_insert hj, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have h1 := key (univ.erase i)
  have hp : ∏ j ∈ univ.erase i, (D i - D j) ≠ 0 := prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => (mem_erase.1 hj).1 (hD e).symm
  have h2 := V.smul_mem (∏ j ∈ univ.erase i, (D i - D j))⁻¹ h1
  convert h2 using 1
  funext k
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst hk; rw [Pi.single_eq_same, inv_mul_cancel_left₀ hp]
  · have h0 : ∏ j ∈ univ.erase i, (D k - D j) = 0 := prod_eq_zero (mem_erase.2 ⟨hk, mem_univ k⟩) (sub_self (D k))
    rw [Pi.single_eq_of_ne hk, h0, zero_mul, mul_zero]

/-- The symmetric power of a diagonal matrix. -/
theorem symPow_diag (m : ℕ) (z w : ℂ) : symPow m !![z, 0; 0, w] = diagonal fun i : Fin (m + 1) => z ^ (i : ℕ) * w ^ (m - i) := by
  ext i j
  have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
  rw [symPow_apply_eq_coeff]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, zero_mul, add_zero, zero_add]
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (fun e => h (Fin.ext e)), if_neg h]; ring

/-- The `x^m` row. -/
theorem symPow_last (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (m + 1)) : symPow m g (Fin.last m) j = g 0 0 ^ (j : ℕ) * g 0 1 ^ (m - j) := by
  have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
  rw [symPow_apply_eq_coeff, Fin.val_last]
  have h1 : ∀ (a c : ℂ) (k : ℕ), ((Polynomial.C a * Polynomial.X + Polynomial.C c) ^ k).natDegree ≤ k := fun a c k => by
    have := Polynomial.natDegree_pow_le_of_le k (Polynomial.natDegree_linear_le (a := a) (b := c)); simpa using this
  have h2 : ∀ (a c : ℂ) (k : ℕ), ((Polynomial.C a * Polynomial.X + Polynomial.C c) ^ k).coeff k = a ^ k := fun a c k => by
    have := Polynomial.coeff_pow_of_natDegree_le (p := Polynomial.C a * Polynomial.X + Polynomial.C c) (n := 1) (m := k) Polynomial.natDegree_linear_le
    rw [mul_one] at this; rw [this]; simp
  have h3 := Polynomial.coeff_mul_add_eq_of_natDegree_le (h1 (g 0 0) (g 1 0) j) (h1 (g 0 1) (g 1 1) (m - j))
  rw [Nat.add_sub_cancel' hj, h2, h2] at h3
  exact h3

/-- The `x^m` column. -/
theorem symPow_col (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin (m + 1)) : symPow m g i (Fin.last m) = (m.choose i : ℂ) * (g 0 0 ^ (i : ℕ) * g 1 0 ^ (m - i)) := by
  have h := choose_symPow m g (Fin.last m) i
  rw [symPow_last, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul] at h
  exact h

/-- **Monomials and one full matrix**: the symmetric powers of a set of matrices that has a diagonal one with different weights and one with `a, b, c ≠ 0` have no stable subspace. -/
theorem sym_simple_diag {Γ : Type} {m : ℕ} {γ : Γ → Matrix (Fin 2) (Fin 2) ℂ} {h g : Γ} {z w : ℂ} (hh : γ h = !![z, 0; 0, w]) (hz : Function.Injective fun i : Fin (m + 1) => z ^ (i : ℕ) * w ^ (m - i)) (ha : γ g 0 0 ≠ 0) (hb : γ g 0 1 ≠ 0) (hc : γ g 1 0 ≠ 0) :
    Simple fun x => symPow m (γ x) := by
  refine ⟨Nat.succ_pos m, fun V hV => ?_⟩
  have hdiag : ∀ x ∈ V, (diagonal fun i : Fin (m + 1) => z ^ (i : ℕ) * w ^ (m - i)) *ᵥ x ∈ V := fun x hx => by
    have := hV h x hx
    simp only [hh, symPow_diag] at this; exact this
  by_cases h0 : V = ⊥
  · exact .inl h0
  right
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxne
  have single : ∀ {k : Fin (m + 1)} {c : ℂ}, c ≠ 0 → Pi.single k c ∈ V → Pi.single k (1 : ℂ) ∈ V := fun {k c} hc h => by
    have := V.smul_mem c⁻¹ h
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hc] at this
  have e1 := single hj (coord_mem hz hdiag hx j)
  have e2 : Pi.single (Fin.last m) (1 : ℂ) ∈ V := by
    have h1 := coord_mem hz hdiag (hV g _ e1) (Fin.last m)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, symPow_last] at h1
    exact single (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) h1
  have e3 : ∀ i, Pi.single i (1 : ℂ) ∈ V := fun i => by
    have h1 := coord_mem hz hdiag (hV g _ e2) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, symPow_col] at h1
    have : (m.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 i.2)).ne'
    exact single (mul_ne_zero this (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))) h1
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [← Finset.univ_sum_single y]
  refine V.sum_mem fun i _ => ?_
  have := V.smul_mem (y i) (e3 i)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

/-! ## 3. Matrices of `SU(2)` -/

theorem su_entries {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * star U = 1) (hd : U.det = 1) : U 1 1 = conj (U 0 0) ∧ U 1 0 = -conj (U 0 1) := by
  have h1 : star U = U.adjugate := by
    calc star U = (U.adjugate * U) * star U := by rw [adjugate_mul, hd, one_smul, one_mul]
      _ = _ := by rw [mul_assoc, hU, mul_one]
  rw [adjugate_fin_two] at h1
  have a := congrFun (congrFun h1 0) 0
  have b := congrFun (congrFun h1 1) 0
  simp only [Matrix.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a b
  exact ⟨a.symm, by rw [b, neg_neg]⟩

/-- A matrix of `SU(2)` in its own eigenbasis. -/
theorem su_diag {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * star U = 1) (hd : U.det = 1) : ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ), P * star P = 1 ∧ star P * P = 1 ∧ star P * U * P = !![z, 0; 0, conj z] ∧ z + conj z = U.trace ∧ z * conj z = 1 := by
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' U)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv1 : U *ᵥ v = z • v := by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hn : Complex.normSq (v 0) + Complex.normSq (v 1) ≠ 0 := fun h => hv.2 (by
    have a := Complex.normSq_nonneg (v 0)
    have b := Complex.normSq_nonneg (v 1)
    have a0 : v 0 = 0 := Complex.normSq_eq_zero.1 (by linarith)
    have b0 : v 1 = 0 := Complex.normSq_eq_zero.1 (by linarith)
    funext i
    fin_cases i
    · exact a0
    · exact b0)
  have hpos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hn)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (√(Complex.normSq (v 0) + Complex.normSq (v 1)))⁻¹ := ⟨_, rfl⟩
  have hr2 : r ^ 2 * (Complex.normSq (v 0) + Complex.normSq (v 1)) = 1 := by rw [hr, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hn]
  obtain ⟨a, ha⟩ : ∃ a, a = (r : ℂ) * v 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (r : ℂ) * v 1 := ⟨_, rfl⟩
  have hab : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ha, hb, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    exact_mod_cast (by nlinarith [hr2] : r * r * Complex.normSq (v 0) + r * r * Complex.normSq (v 1) = 1)
  have c0 := congrFun hv1 0
  have c1 := congrFun hv1 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at c0 c1
  have u0 : U 0 0 * a + U 0 1 * b = z * a := by rw [ha, hb]; linear_combination (r : ℂ) * c0
  have u1 : U 1 0 * a + U 1 1 * b = z * b := by rw [ha, hb]; linear_combination (r : ℂ) * c1
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![a, -conj b; b, conj a]
  have hsP : star P = !![conj a, conj b; -b, a] := by ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.star_apply]
  have hP2 : star P * P = 1 := by
    rw [hsP]; ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hab | ring
  have hP1 : P * star P = 1 := mul_eq_one_comm.1 hP2
  let D := star P * U * P
  have hD1 : D * star D = 1 := by
    have e : star D = star P * star U * P := by simp only [D, star_mul, star_star, mul_assoc]
    rw [e]
    calc D * (star P * star U * P) = star P * (U * (P * star P) * star U) * P := by simp only [D, mul_assoc]
      _ = 1 := by rw [hP1, mul_one, hU, mul_one, hP2]
  have hD2 : D.det = 1 := by
    have h1 : (star P).det * P.det = 1 := by rw [← det_mul, hP2, Matrix.det_one]
    simp only [D, det_mul, hd, mul_one]; exact h1
  have hPe : ∀ i, P i 0 = ![a, b] i := fun i => by fin_cases i <;> rfl
  have hUP : ∀ i, (U * P) i 0 = z * P i 0 := fun i => by
    fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, hPe] <;> [exact u0; exact u1]
  have hcol : ∀ i, D i 0 = z * (1 : Matrix (Fin 2) (Fin 2) ℂ) i 0 := fun i => by
    rw [← hP2]; simp only [D, mul_assoc]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hUP]; ring
  have d00 : D 0 0 = z := by rw [hcol]; simp
  have d10 : D 1 0 = 0 := by rw [hcol]; simp
  obtain ⟨e1, e2⟩ := su_entries hD1 hD2
  have d01 : D 0 1 = 0 := by rw [d10] at e2; simpa using e2.symm
  have hDe : D = !![z, 0; 0, conj z] := by ext i j; fin_cases i <;> fin_cases j <;> simp [d00, d10, d01, e1]
  refine ⟨P, z, hP1, hP2, hDe, ?_, ?_⟩
  · have h1 : D.trace = U.trace := by simp only [D]; rw [Matrix.trace_mul_comm, ← mul_assoc, hP1, one_mul]
    rw [← h1, hDe, Matrix.trace_fin_two]; rfl
  · rw [hDe, det_fin_two_of] at hD2; simpa using hD2

/-- **The symmetric power stays irreducible.** -/
theorem sym_simple {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : UnitaryRep Γ 2} (hs : Simple fun x => (ρ x).val) (hdet : ∀ x, (ρ x).val.det = 1) (hg : Generic fun x => (ρ x).val.trace) {m : ℕ}
    (hh : ∃ h : Γ, ∀ z : ℂ, z + conj z = (ρ h).val.trace → z * conj z = 1 → ∀ k ∈ Finset.Icc 1 m, z ^ (2 * k) ≠ 1) : Simple fun x => (usym m (ρ x)).val := by
  obtain ⟨h, hh⟩ := hh
  have uni : ∀ x, (ρ x).val * star (ρ x).val = 1 := fun x => Matrix.mem_unitaryGroup_iff.1 (ρ x).2
  obtain ⟨P, z, hP1, hP2, hD, ht, hn⟩ := su_diag (uni h) (hdet h)
  have hz := hh z ht hn
  let γ : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun x => star P * (ρ x).val * P
  have γmul : ∀ x y, γ (x * y) = γ x * γ y := fun x y => by
    have e : (ρ (x * y)).val = (ρ x).val * (ρ y).val := congrArg Subtype.val (map_mul ρ x y)
    simp only [γ, e]
    calc star P * ((ρ x).val * (ρ y).val) * P = star P * ((ρ x).val * 1 * (ρ y).val) * P := by rw [mul_one]
      _ = _ := by rw [← hP1]; simp only [mul_assoc]
  have γtr : ∀ x, (γ x).trace = (ρ x).val.trace := fun x => by simp only [γ]; rw [Matrix.trace_mul_comm, ← mul_assoc, hP1, one_mul]
  have γent : ∀ x, γ x 1 1 = conj (γ x 0 0) ∧ γ x 1 0 = -conj (γ x 0 1) := fun x => su_entries (by
      have e : star (γ x) = star P * star (ρ x).val * P := by simp only [γ, star_mul, star_star, mul_assoc]
      rw [e]
      calc γ x * (star P * star (ρ x).val * P) = star P * ((ρ x).val * (P * star P) * star (ρ x).val) * P := by simp only [γ, mul_assoc]
        _ = 1 := by rw [hP1, mul_one, uni, mul_one, hP2]) (by
      have h1 : (star P).det * P.det = 1 := by rw [← det_mul, hP2, Matrix.det_one]
      simp only [γ, det_mul, hdet, mul_one]; exact h1)
  -- no line is stable
  have hsγ : Simple γ := simple_conj (Q := P) (Q' := star P) hP1 hP2 (fun _ => rfl) hs
  have h01 : ∃ x, γ x 0 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h10 : ∀ x, γ x 1 0 = 0 := fun x => by rw [(γent x).2, hc, map_zero, neg_zero]
    rcases hsγ.2 (Submodule.span ℂ {Pi.single 0 1}) (fun x y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine Submodule.mem_span_singleton.2 ⟨c * γ x 0 0, ?_⟩
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
      funext i
      fin_cases i <;> simp [Matrix.col_apply, h10]) with h1 | h1
    · have := Submodule.span_singleton_eq_bot.1 h1
      have := congrFun this 0
      simp at this
    · have h2 : (Pi.single 1 1 : Fin 2 → ℂ) ∈ Submodule.span ℂ {(Pi.single 0 1 : Fin 2 → ℂ)} := h1 ▸ Submodule.mem_top
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 h2
      have := congrFun hc' 1
      simp at this
  -- some matrix is full
  have hfull : ∃ x, γ x 0 0 ≠ 0 ∧ γ x 0 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨g₀, hg₀⟩ := h01
    have g00 : γ g₀ 0 0 = 0 := by by_contra h'; exact hg₀ (hc g₀ h')
    obtain ⟨u, hu⟩ := hg {1, g₀}
    have u1 := hu 1 (by simp)
    have u2 := hu g₀ (by simp)
    simp only [one_mul] at u1 u2
    rw [← γtr] at u1 u2
    have ua : γ u 0 0 ≠ 0 := fun h' => u1 (by rw [Matrix.trace_fin_two, (γent u).1, h', map_zero, add_zero])
    have ub := hc u ua
    have uc : γ u 1 0 = 0 := by rw [(γent u).2, ub, map_zero, neg_zero]
    refine u2 ?_
    rw [γmul, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, g00, uc, ub, (γent g₀).1, g00]
    simp
  obtain ⟨g, ga, gb⟩ := hfull
  have gc : γ g 1 0 ≠ 0 := by rw [(γent g).2]; exact neg_ne_zero.2 ((map_ne_zero _).2 gb)
  -- the weights are different
  have hz0 : z ≠ 0 := left_ne_zero_of_mul (hn ▸ one_ne_zero)
  have hcz : conj z = z⁻¹ := (eq_inv_of_mul_eq_one_right hn)
  have hinj : Function.Injective fun i : Fin (m + 1) => z ^ (i : ℕ) * conj z ^ (m - i) := by
    have lt : ∀ i j : Fin (m + 1), i < j → z ^ (i : ℕ) * conj z ^ (m - i) ≠ z ^ (j : ℕ) * conj z ^ (m - j) := fun i j hij he => by
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
      have hij' : (i : ℕ) < j := hij
      refine hz (j - i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
      have e1 : (j : ℕ) = i + (j - i) := by omega
      have e2 : m - (i : ℕ) = (m - j) + (j - i) := by omega
      have e3 : z ^ (i : ℕ) * conj z ^ (m - j) ≠ 0 := mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ ((map_ne_zero _).2 hz0))
      have e4 : conj z ^ ((j : ℕ) - i) = z ^ ((j : ℕ) - i) := by
        refine mul_left_cancel₀ e3 ?_
        have l : z ^ (i : ℕ) * conj z ^ (m - i) = z ^ (i : ℕ) * conj z ^ (m - j) * conj z ^ ((j : ℕ) - i) := by rw [mul_assoc, ← pow_add, ← e2]
        have r : z ^ (j : ℕ) * conj z ^ (m - j) = z ^ (i : ℕ) * conj z ^ (m - j) * z ^ ((j : ℕ) - i) := by
          calc _ = z ^ ((i : ℕ) + (j - i)) * conj z ^ (m - j) := by rw [← e1]
            _ = _ := by rw [pow_add]; ring
        rw [← l, ← r]; exact he
      have e5 : (z * conj z) ^ ((j : ℕ) - i) = 1 := by rw [hn, one_pow]
      rw [mul_pow, e4, ← pow_add, ← two_mul] at e5
      exact e5
    intro i j he
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd he (lt i j h')
    · exact h'
    · exact absurd he.symm (lt j i h')
  have hM := sym_simple_diag (m := m) (γ := γ) (h := h) (g := g) hD hinj ga gb gc
  -- back to the unitary form
  have s1 : symPow m P * symPow m (star P) = 1 := by rw [← map_mul, hP1, map_one]
  have s2 : symPow m (star P) * symPow m P = 1 := by rw [← map_mul, hP2, map_one]
  refine simple_conj (M := fun x => symPow m (γ x)) (Q := symPow m (star P) * diagonal (rt m)) (Q' := diagonal (fun i => (rt m i)⁻¹) * symPow m P) ?_ ?_ (fun x => ?_) hM
  · calc _ = symPow m (star P) * (diagonal (rt m) * diagonal (fun i => (rt m i)⁻¹)) * symPow m P := by simp only [mul_assoc]
      _ = 1 := by rw [(diag_inv m).1, mul_one, s2]
  · calc _ = diagonal (fun i => (rt m i)⁻¹) * (symPow m P * symPow m (star P)) * diagonal (rt m) := by simp only [mul_assoc]
      _ = 1 := by rw [s1, mul_one, (diag_inv m).2]
  · rw [usym_val, um]
    have e : symPow m (ρ x).val = symPow m P * symPow m (γ x) * symPow m (star P) := by
      rw [← map_mul, ← map_mul]; congr 1
      calc (ρ x).val = (P * star P) * (ρ x).val * (P * star P) := by rw [hP1, one_mul, mul_one]
        _ = _ := by simp only [γ, mul_assoc]
    rw [e]; simp only [mul_assoc]

end RH.WavePowers

#print axioms RH.WavePowers.usym_eigenvalues
#print axioms RH.WavePowers.sym_simple
