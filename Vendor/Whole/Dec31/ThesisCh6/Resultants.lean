import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits

/-!
# Thesis chapter 6 (September text), §6.4.2: `det A = −2304/3` from the remainders and the resultants

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Item 94 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md` (receipt 176).
Searched first: the tree has `det A = −768` by an LU certificate (`RH.AlphaDigits.det_cornerA`) and no resultants; Mathlib has
`Polynomial.resultant` with `resultant_mul_left`, `resultant_X_sub_C_left`, `resultant_X_add_C_left`, `resultant_map_map`.

* **The remainder map** (`remM`). A digit polynomial `g = Σ_{k=1}^{8} c_k z^k` is determined by its remainders modulo the
  four corner polynomials `(z − 1)²`, `(z + 1)²`, `z² + 1`, `z² + z + 1` (degrees `2 + 2 + 2 + 2 = 8`); `remM` is that map
  in the bases `z¹ … z⁸` and `{1, z}` of each quotient (`remM_col_one`, `remM_col_neg`, `remM_col_i`, `remM_col_omega`: column `k` is the remainder of `z^k`, read off
  its values at the roots and, at the double roots, its derivative). Its determinant is `2304` (`det_remM`).
* **The six pairwise resultants** are `16, 4, 9, 4, 1, 1` (`res_values`, by Mathlib's resultant lemmas, no determinant
  evaluation) and multiply to `2304 = det remM` (`det_is_resultants`): the classical fact that the Chinese-remainder map has
  the product of the pairwise resultants as its determinant, checked here on these four polynomials (the general theorem is
  not in Mathlib and is not proved).
* **From the remainders to `A`** (`remM_eq`): `remM = T·A` with `T` converting `(g(±1), g′(±1))` to the remainders mod
  `(z ∓ 1)²` and the mod-3 sums to the remainder mod `z² + z + 1`; `det T = −3` (`det_T`): the factor three of the
  cube-root conversion and the sign of the row order. So **`det A = 2304/(−3) = −768`** (`det_A_from_resultants`), a second
  derivation of the tree's `det_cornerA`, which it does not use.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Resultants

open Matrix Polynomial

/-! ## 1. Determinants by pivoted `LU` -/

theorem det_of_plu {M L U : Matrix (Fin 8) (Fin 8) ℚ} (σ : Equiv.Perm (Fin 8)) (h : M.submatrix σ id = L * U)
    (hL : L.IsLowerTriangular) (hL1 : ∀ i, L i i = 1) (hU : U.IsUpperTriangular) :
    M.det = (σ.sign : ℚ) * ∏ i, U i i := by
  have hp := Matrix.det_permute σ M
  rw [h, det_mul, det_of_isLowerTriangular _ hL, det_of_isUpperTriangular hU] at hp
  simp only [hL1, Finset.prod_const_one, one_mul] at hp
  have hs : ((σ.sign : ℤ) : ℚ) * ((σ.sign : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  calc M.det = ((σ.sign : ℤ) : ℚ) * ((σ.sign : ℤ) : ℚ) * M.det := by rw [hs, one_mul]
    _ = _ := by rw [mul_assoc, ← hp]

theorem lower_of {L : Matrix (Fin 8) (Fin 8) ℚ} (h : ∀ i j : Fin 8, i < j → L i j = 0) : L.IsLowerTriangular :=
  fun i j hij => h i j (by simpa using hij)

theorem upper_of {U : Matrix (Fin 8) (Fin 8) ℚ} (h : ∀ i j : Fin 8, j < i → U i j = 0) : U.IsUpperTriangular :=
  fun i j hij => h i j hij

/-! ## 2. The remainder map -/

/-- **The remainder map**: column `k` (for `z^{k+1}`) lists the remainders of `z^{k+1}` modulo `(z − 1)²`, `(z + 1)²`,
`z² + 1`, `z² + z + 1`, each as (constant, `z`-coefficient). -/
def remM : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, -1, -2, -3, -4, -5, -6, -7;
    1, 2, 3, 4, 5, 6, 7, 8;
    0, -1, 2, -3, 4, -5, 6, -7;
    1, -2, 3, -4, 5, -6, 7, -8;
    0, -1, 0, 1, 0, -1, 0, 1;
    1, 0, -1, 0, 1, 0, -1, 0;
    0, -1, 1, 0, -1, 1, 0, -1;
    1, -1, 0, 1, -1, 0, 1, -1]

/-- The remainder map by formula: for `n = k + 1`, the remainder of `z^n` is `(1 − n) + nz` mod `(z − 1)²`,
`(−1)^n(1 − n) + n(−1)^{n−1}z` mod `(z + 1)²`, `Re iⁿ + (Im iⁿ) z` mod `z² + 1`, and `1`, `z`, `−1 − z` for
`n ≡ 0, 1, 2 (mod 3)` mod `z² + z + 1`. -/
def remF (i k : Fin 8) : ℚ :=
  let n : ℕ := k.val + 1
  if i.val = 0 then 1 - n else if i.val = 1 then n
  else if i.val = 2 then (-1) ^ n * (1 - n) else if i.val = 3 then n * (-1) ^ (n - 1)
  else if i.val = 4 then (if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0)
  else if i.val = 5 then (if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0)
  else if i.val = 6 then (if n % 3 = 0 then 1 else if n % 3 = 2 then -1 else 0)
  else (if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0)

theorem remM_eq_remF : remM = Matrix.of remF := by
  ext i k; fin_cases i <;> fin_cases k <;> norm_num [remM, remF]

/-- **The columns are the remainders**: the remainder `r = r₀ + r₁z` of `z^n`, `n = k + 1`, has the values at the roots
(and the derivative at the double roots) of `z^n`: `r(1) = 1`, `r′(1) = n`; `r(−1) = (−1)^n`, `r′(−1) = n(−1)^{n−1}`;
`r(i) = iⁿ`; `r(ω) = ωⁿ` for `ω² + ω + 1 = 0`. -/
theorem remM_col_one (k : Fin 8) : remM 0 k + remM 1 k = 1 ∧ remM 1 k = k.val + 1 := by
  rw [remM_eq_remF]; simp [remF]

theorem remM_col_neg (k : Fin 8) :
    remM 2 k - remM 3 k = (-1) ^ (k.val + 1) ∧ remM 3 k = (k.val + 1) * (-1) ^ k.val := by
  rw [remM_eq_remF]; simp only [Matrix.of_apply, remF]; norm_num
  rw [pow_succ]; ring

theorem remM_col_i (k : Fin 8) : (remM 4 k : ℂ) + (remM 5 k : ℂ) * Complex.I = Complex.I ^ (k.val + 1) := by
  have hp : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hp, remM_eq_remF]
  simp only [Matrix.of_apply, remF]; norm_num
  have h4 : (k.val + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize (k.val + 1) % 4 = m at h4 ⊢
  interval_cases m <;> simp [pow_succ, Complex.I_mul_I]

theorem remM_col_omega (k : Fin 8) (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    (remM 6 k : ℂ) + (remM 7 k : ℂ) * ω = ω ^ (k.val + 1) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hp : ∀ n : ℕ, ω ^ n = ω ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hω3, one_pow, one_mul]
  rw [hp, remM_eq_remF]
  simp only [Matrix.of_apply, remF]; norm_num
  have h3 : (k.val + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize (k.val + 1) % 3 = m at h3 ⊢
  interval_cases m <;> simp <;> linear_combination -hω

set_option maxRecDepth 4000 in
theorem remM_plu :
    remM.submatrix (Equiv.swap (0 : Fin 8) 1 * Equiv.swap (4 : Fin 8) 5 * Equiv.swap (6 : Fin 8) 7) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0; 1, 4, 2, 1, 0, 0, 0, 0;
        1, 2, 0, 1/2, 1, 0, 0, 0; 0, 1, 1/2, 1, 0, 1, 0, 0; 1, 3, 3/4, 3/2, 0, 3/4, 1, 0; 0, 1, 3/4, 3/4, -3/4, 0, 0, 1] *
      !![1, 2, 3, 4, 5, 6, 7, 8; 0, -1, -2, -3, -4, -5, -6, -7; 0, 0, 4, 0, 8, 0, 12, 0; 0, 0, 0, 4, 0, 8, 0, 12;
        0, 0, 0, 0, 4, 0, 4, 0; 0, 0, 0, 0, 0, -4, 0, -4; 0, 0, 0, 0, 0, 0, 3, -3; 0, 0, 0, 0, 0, 0, 0, -3] := by
  decide +kernel

/-- **`det remM = 2304`.** -/
theorem det_remM : remM.det = 2304 := by
  rw [det_of_plu _ remM_plu]
  · simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, Fin.prod_univ_eight]; norm_num
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-! ## 3. The six resultants -/

theorem deg2 (a b : ℤ) : (X ^ 2 + C a * X + C b : ℤ[X]).natDegree ≤ 2 := by
  compute_degree

/-- `Res((X − r)², g) = g(r)²`. -/
theorem res_sq_sub (r : ℤ) (g : ℤ[X]) (hg : g.natDegree ≤ 2) :
    resultant ((X - C r) * (X - C r)) g 2 2 = g.eval r ^ 2 := by
  have h := resultant_mul_left (X - C r) (X - C r) g 2 hg
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg] at h
  rw [h, sq]

/-- `Res((X + r)², g) = g(−r)²`. -/
theorem res_sq_add (r : ℤ) (g : ℤ[X]) (hg : g.natDegree ≤ 2) :
    resultant ((X + C r) * (X + C r)) g 2 2 = g.eval (-r) ^ 2 := by
  have h := resultant_mul_left (X + C r) (X + C r) g 2 hg
  rw [natDegree_X_add_C, resultant_X_add_C_left _ _ _ hg] at h
  rw [h, sq]

/-- `Res(z² + 1, z² + z + 1) = 1`: over `ℂ`, `z² + 1 = (z − i)(z + i)` and `(i² + i + 1)((−i)² − i + 1) = i·(−i) = 1`. -/
theorem res_i_omega : resultant (X ^ 2 + 1 : ℤ[X]) (X ^ 2 + X + 1) 2 2 = 1 := by
  apply (Int.cast_injective (α := ℂ))
  rw [← eq_intCast (Int.castRingHom ℂ), ← resultant_map_map]
  have hf : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℂ) = (X - C Complex.I) * (X + C Complex.I) := by
    have : (X - C Complex.I) * (X + C Complex.I) = X ^ 2 - C (Complex.I ^ 2) := by rw [C_pow]; ring
    rw [this, Complex.I_sq, C_neg, C_1]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    ring
  have hg : ((X ^ 2 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree ≤ 2 := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]; compute_degree
  rw [hf]
  have h := resultant_mul_left (X - C Complex.I) (X + C Complex.I) ((X ^ 2 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ)) 2 hg
  rw [natDegree_X_sub_C, natDegree_X_add_C, resultant_X_sub_C_left _ _ _ hg, resultant_X_add_C_left _ _ _ hg] at h
  rw [h]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_add, eval_pow, eval_X,
    eval_one]
  ring_nf
  simp [Complex.I_sq]

/-- **The six pairwise resultants of the corner polynomials**: `16, 4, 9, 4, 1, 1`. -/
theorem res_values :
    resultant ((X - C 1) * (X - C 1)) ((X + C 1) * (X + C 1)) 2 2 = (16 : ℤ) ∧
      resultant ((X - C 1) * (X - C 1)) (X ^ 2 + 1 : ℤ[X]) 2 2 = 4 ∧
      resultant ((X - C 1) * (X - C 1)) (X ^ 2 + X + 1 : ℤ[X]) 2 2 = 9 ∧
      resultant ((X + C 1) * (X + C 1)) (X ^ 2 + 1 : ℤ[X]) 2 2 = 4 ∧
      resultant ((X + C 1) * (X + C 1)) (X ^ 2 + X + 1 : ℤ[X]) 2 2 = 1 ∧
      resultant (X ^ 2 + 1 : ℤ[X]) (X ^ 2 + X + 1) 2 2 = 1 := by
  have d1 : ((X + C 1) * (X + C 1) : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have d2 : (X ^ 2 + 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  have d3 : (X ^ 2 + X + 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  refine ⟨?_, ?_, ?_, ?_, ?_, res_i_omega⟩
  · rw [res_sq_sub _ _ d1]; simp
  · rw [res_sq_sub _ _ d2]; simp
  · rw [res_sq_sub _ _ d3]; simp
  · rw [res_sq_add _ _ d2]; simp
  · rw [res_sq_add _ _ d3]; simp

/-- **`det remM` is the product of the six resultants**, `16·4·9·4·1·1 = 2304`. -/
theorem det_is_resultants : remM.det = 16 * 4 * 9 * 4 * 1 * 1 := by rw [det_remM]; norm_num

/-! ## 4. From the remainders to `A` -/

/-- `T`: the remainders from `A`'s rows. Rows: `g(1) − g′(1)`, `g′(1)`, `g(−1) + g′(−1)`, `g′(−1)`, `Re g(i)`, `Im g(i)`,
`s₀ − s₂ = g(1) − s₁ − 2s₂`, `s₁ − s₂` (with `s_j` the mod-3 sums). -/
def T : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, -1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0, -1, -2; 0, 0, 0, 0, 0, 0, 1, -1]

/-- **`remM = T·A`.** -/
theorem remM_eq : remM = T * RH.AlphaDigits.cornerA.map (Int.cast : ℤ → ℚ) := by
  rw [RH.AlphaDigits.cornerA_eq]; decide +kernel

theorem T_plu :
    T.submatrix (Equiv.swap (1 : Fin 8) 2) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 1, 0, 1, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1, 1] *
      !![1, 0, -1, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, -1, -2; 0, 0, 0, 0, 0, 0, 0, -3] := by
  decide +kernel

/-- **`det T = −3`**: the factor three of the cube-root conversion, the sign of the row order. -/
theorem det_T : T.det = -3 := by
  rw [det_of_plu _ T_plu]
  · simp [Equiv.Perm.sign_swap, Fin.prod_univ_eight]
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-- **Item 94: `det A = 2304/(−3) = −768`**, from the remainder map and the resultants (without `det_cornerA`). -/
theorem det_A_from_resultants : (RH.AlphaDigits.cornerA.map (Int.cast : ℤ → ℚ)).det = 2304 / (-3) ∧
    (2304 : ℚ) / (-3) = -768 := by
  refine ⟨?_, by norm_num⟩
  have h := congrArg Matrix.det remM_eq
  rw [det_mul, det_T, det_remM] at h
  linarith

end RH.ThesisCh6.Resultants
