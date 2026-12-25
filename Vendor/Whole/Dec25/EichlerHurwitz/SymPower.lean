import Lib.GLn.SchurModule.Nabla
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# The symmetric powers of `GL₂`: multiplicativity, the Fock adjoint, the character

Part A1 of the link between ym_gap's half-step sums and the Hecke eigenvalues of level 2 (Tom: "Prove the link for every
p and n, starting from what's already in the tree"), the linear algebra, for every `n`.

**Used by name.** grh-compact's symmetric power (`Ports/GrhCompact/Lib/General/Algebra/ZerosCostDegree.lean`, in the
build as `Lib.General.Algebra.ZerosCostDegree`): `linSubst M` (the substitution `X_b ↦ ∑_t M_{tb} X_t`), `Monomials`,
`symPowMatrix n : Matrix σ σ R →* Matrix (Monomials σ n) (Monomials σ n) R` (the matrix of `linSubst M` on forms of
degree `n`, already a monoid homomorphism there), `symPowMatrix_map`; the Fock pairing `fockPairing`
(`⟨x^α, x^β⟩ = α! δ_{αβ}`) with `fockPairing_linSubst` (`linSubst M` and `linSubst Mᵀ` are adjoint), `fockPairing_monomial`
and `fockPairing_comm` (`Lib.GLn.SchurModule.Nabla`). The tree's `RH.RankinPower.symSum` (`∑_{i ≤ k} αⁱβ^{k−i}`), whose
`RH.RankinPower.symTrace_eq_symSum` joins it to `RH.LefschetzTau.symTrace`.

**Here**, for `M : Matrix (Fin 2) (Fin 2) R`:
* `symMat n M`: `symPowMatrix n M` with the monomials `Xⁿ⁻ⁱYⁱ` numbered by `i : Fin (n + 1)` (`mon`); its column `j` is
  `(M₀₀X + M₁₀Y)ⁿ⁻ʲ(M₀₁X + M₁₁Y)ʲ` (`linSubst_monomial`), ym_gap's `HalfStepOperators.symMat` convention.
  `symMat_mul`, `symMat_one`, `symMatHom`, `symMat_map`, `symMat_smul_one` (`Sym^n(c) = cⁿ`), `symMat_smul`.
* **The adjoint.** `fac_mul_symMat_transpose`: `(n−i)! i! · Sym^n(M)ᵢⱼ = (n−j)! j! · Sym^n(Mᵀ)ⱼᵢ`;
  `gram_mul_symMat_conjTranspose`: `G · Sym^n(Mᴴ) = Sym^n(M)ᴴ · G` for the positive diagonal Gram matrix
  `G = gram n = diag((n−i)! i!)`: `Sym^n(Mᴴ)` is the adjoint of `Sym^n(M)` for the Hermitian form `⟨u, v⟩ = uᴴ G v`.
  `symMatU n M = √G · Sym^n(M) · √G⁻¹` (`gramSqrt`, `gramSqrtInv`): `symMatU_mul`, `symMatU_one`, **`symMatU_conjTranspose`**
  (`symMatU n Mᴴ = (symMatU n M)ᴴ`), `trace_symMatU`.
* **The character.** `trace_symMat_of_upper` (triangular case), `trace_symMat_conj` (class function), and
  **`exists_trace_symMat`**: for every complex `M` there are `α, β` with `α + β = tr M`, `αβ = det M` and
  `tr Sym^n(M) = symSum α β n` (triangularise: a root `t` of `M₀₁t² + (M₀₀ − M₁₁)t − M₁₀`).

No bound on `n` anywhere.
-/

noncomputable section

namespace RH.EichlerHurwitz

open MvPolynomial Matrix Finset

variable {R : Type} [CommRing R]

/-- The exponent of `Xⁿ⁻ⁱ Yⁱ`. -/
def monExp (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (n - i) + Finsupp.single 1 i

@[simp] lemma monExp_apply_zero (n i : ℕ) : monExp n i 0 = n - i := by simp [monExp]

@[simp] lemma monExp_apply_one (n i : ℕ) : monExp n i 1 = i := by simp [monExp]

lemma monExp_injective (n : ℕ) : Function.Injective (monExp n) := fun i j h => by
  simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h

lemma monExp_mem (n : ℕ) {i : ℕ} (hi : i ≤ n) :
    monExp n i ∈ (univ : Finset (Fin 2)).finsuppAntidiag n := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  simp [Fin.sum_univ_two]
  omega

/-- The monomials `Xⁿ, Xⁿ⁻¹Y, …, Yⁿ` of degree `n`, numbered by the power of `Y`. -/
def mon (n : ℕ) : Fin (n + 1) ≃ Monomials (Fin 2) n where
  toFun i := ⟨monExp n i, monExp_mem n (Nat.lt_succ_iff.mp i.2)⟩
  invFun α := ⟨α.1 1, by
    have h := (Finset.mem_finsuppAntidiag.mp α.2).1
    simp [Fin.sum_univ_two] at h
    omega⟩
  left_inv i := by ext; simp
  right_inv α := by
    have h := (Finset.mem_finsuppAntidiag.mp α.2).1
    simp [Fin.sum_univ_two] at h
    apply Subtype.ext
    ext k
    fin_cases k <;> simp <;> omega

/- grh-compact's port (`Lib.General.LinearAlgebra.Base`) makes `Classical.decEq` an instance at priority 101 and lowers
the computable ones; the computable equality of `Fin n` is put back from here on, as in `RH.RootlessCount` (after `mon`,
whose target `Monomials` was built with the classical one), so that `1`,
`diagonal` and `det` on matrices indexed by `Fin n` are Mathlib's. -/
attribute [local instance 10000] instDecidableEqFin

/-- **The `n`-th symmetric power of a `2 × 2` matrix**, in the basis `Xⁿ, Xⁿ⁻¹Y, …, Yⁿ`: grh-compact's
`symPowMatrix n M` (the matrix of `linSubst M`, `X ↦ M₀₀X + M₁₀Y`, `Y ↦ M₀₁X + M₁₁Y`, on forms of degree `n`),
with its monomials numbered by the power of `Y`. -/
def symMat (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (symPowMatrix n M).submatrix (mon n) (mon n)

lemma symMat_apply (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    symMat n M i j = coeff (monExp n i) (linSubst M (monomial (monExp n j) 1)) := rfl

/-- **`Sym^n` is multiplicative.** -/
theorem symMat_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) :
    symMat n (M * N) = symMat n M * symMat n N := by
  simp only [symMat, map_mul, Matrix.submatrix_mul_equiv]


lemma linSubst_X (M : Matrix (Fin 2) (Fin 2) R) (b : Fin 2) :
    linSubst M (X b) = M 0 b • X 0 + M 1 b • X 1 := by
  simp [linSubst, Fin.sum_univ_two]

lemma monomial_monExp (n i : ℕ) : (monomial (monExp n i) (1 : R)) = X 0 ^ (n - i) * X 1 ^ i := by
  simp [monExp, X_pow_eq_monomial, monomial_mul]

/-- The column `j` of `symMat n M` is the form `(M₀₀X + M₁₀Y)ⁿ⁻ʲ (M₀₁X + M₁₁Y)ʲ` (ym_gap's `symMat`). -/
lemma linSubst_monomial (M : Matrix (Fin 2) (Fin 2) R) (n i : ℕ) :
    linSubst M (monomial (monExp n i) 1) =
      (M 0 0 • X 0 + M 1 0 • X 1) ^ (n - i) * (M 0 1 • X 0 + M 1 1 • X 1) ^ i := by
  rw [monomial_monExp, map_mul, map_pow, map_pow, linSubst_X, linSubst_X]

@[simp] theorem symMat_one (n : ℕ) : symMat n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  rw [symMat_apply, linSubst_monomial]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_smul, zero_smul, add_zero, zero_add]
  rw [← monomial_monExp, coeff_monomial, Matrix.one_apply]
  simp only [(monExp_injective n).eq_iff, Fin.val_inj, eq_comm]

/-- `Sym^n` as a monoid homomorphism. -/
def symMatHom (n : ℕ) : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun := symMat n
  map_one' := symMat_one n
  map_mul' := symMat_mul n

lemma symMat_map {R' : Type} [CommRing R'] (ψ : R →+* R') (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    symMat n (M.map ψ) = (symMat n M).map ψ := by
  simp only [symMat, symPowMatrix_map, Matrix.submatrix_map]

/-! ## The invariant form -/

/-- `(n − i)! i!`, the Fock norm `⟨Xⁿ⁻ⁱYⁱ, Xⁿ⁻ⁱYⁱ⟩` of the `i`-th monomial. -/
def fac (n : ℕ) (i : ℕ) : ℕ := (n - i).factorial * i.factorial

lemma fac_pos (n i : ℕ) : 0 < fac n i := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

lemma prod_monExp (n i : ℕ) : (monExp n i).prod (fun _ e => e.factorial) = fac n i := by
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, monExp_apply_zero, monExp_apply_one, fac]

/-- **The transpose of `Sym^n`**, from grh-compact's adjunction of `linSubst M` and `linSubst Mᵀ` for the Fock
pairing (`fockPairing_linSubst`): `(n−i)! i! · Sym^n(M)ᵢⱼ = (n−j)! j! · Sym^n(Mᵀ)ⱼᵢ`. -/
theorem fac_mul_symMat_transpose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    (fac n i : R) * symMat n M i j = (fac n j : R) * symMat n Mᵀ j i := by
  have h := fockPairing_linSubst M (monomial (monExp n i) (1 : R)) (monomial (monExp n j) 1)
  rw [fockPairing_monomial, fockPairing_comm, fockPairing_monomial, prod_monExp, prod_monExp] at h
  simpa [symMat_apply] using h

/-- The Gram matrix `diag((n − i)! i!)` of the Fock form on binary forms of degree `n`. -/
def gram (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal fun i => (fac n i : ℂ)

/-- **The adjoint of `Sym^n(M)` for the Fock form is `Sym^n(Mᴴ)`**: `G · Sym^n(Mᴴ) = Sym^n(M)ᴴ · G`. -/
theorem gram_mul_symMat_conjTranspose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    gram n * symMat n Mᴴ = (symMat n M)ᴴ * gram n := by
  ext i j
  have h := fac_mul_symMat_transpose n Mᴴ i j
  have e : (Mᴴ)ᵀ = M.map (starRingEnd ℂ) := by
    ext a b; simp [Matrix.conjTranspose_apply]
  rw [e, symMat_map] at h
  simp only [gram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_apply] at h ⊢
  rw [h]
  simp [mul_comm]

/-! ## The character -/

lemma coeff_single_one_pow (a b : R) (i : ℕ) :
    coeff (Finsupp.single 1 i) ((a • X 0 + b • X 1 : MvPolynomial (Fin 2) R) ^ i) = b ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_add, mul_smul_comm, mul_smul_comm, coeff_add, coeff_smul, coeff_smul,
      coeff_mul_X', coeff_mul_X']
    have h1 : (1 : Fin 2) ∈ (Finsupp.single 1 (i + 1)).support := by simp
    have h0 : (0 : Fin 2) ∉ (Finsupp.single 1 (i + 1)).support := by simp
    rw [if_neg h0, if_pos h1, ← Finsupp.single_tsub, Nat.add_sub_cancel, ih]
    simp [pow_succ, mul_comm]

/-- The diagonal of `Sym^n` of an upper triangular matrix: `M₀₀ⁿ⁻ⁱ M₁₁ⁱ`. -/
theorem symMat_diag_of_upper (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (h : M 1 0 = 0) (i : Fin (n + 1)) :
    symMat n M i i = M 0 0 ^ (n - i) * M 1 1 ^ (i : ℕ) := by
  rw [symMat_apply, linSubst_monomial, h, zero_smul, add_zero, smul_pow, X_pow_eq_monomial,
    smul_monomial, smul_eq_mul, mul_one, coeff_monomial_mul', if_pos (by simp [monExp])]
  have e : monExp n i - Finsupp.single 0 (n - i) = Finsupp.single 1 (i : ℕ) := by
    simp [monExp]
  rw [e, coeff_single_one_pow]

/-- The trace of `Sym^n` of an upper triangular matrix is `∑ M₁₁ⁱ M₀₀ⁿ⁻ⁱ`. -/
theorem trace_symMat_of_upper (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (h : M 1 0 = 0) :
    (symMat n M).trace = RH.RankinPower.symSum (M 1 1) (M 0 0) n := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, symMat_diag_of_upper n M h, RH.RankinPower.symSum]
  rw [Fin.sum_univ_eq_sum_range (fun i => M 0 0 ^ (n - i) * M 1 1 ^ i) (n + 1)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The trace of `Sym^n` is a class function. -/
theorem trace_symMat_conj (n : ℕ) (M P Q : Matrix (Fin 2) (Fin 2) R) (hPQ : P * Q = 1) :
    (symMat n (Q * M * P)).trace = (symMat n M).trace := by
  rw [symMat_mul, symMat_mul, Matrix.trace_mul_cycle, ← symMat_mul, hPQ, symMat_one, one_mul]

/-- **The character of `Sym^n`**: for every complex `2 × 2` matrix `M` there are `α, β` with `α + β = tr M`,
`αβ = det M` and `tr Sym^n(M) = ∑_{i ≤ n} αⁱ β^{n−i}` (`RH.RankinPower.symSum`). -/
theorem exists_trace_symMat (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ α β : ℂ, α + β = M.trace ∧ α * β = M.det ∧ (symMat n M).trace = RH.RankinPower.symSum α β n := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ, M = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  by_cases hb : b = 0
  · subst hb
    have hWW : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨a, d, by simp [Matrix.trace_fin_two], by rw [Matrix.det_fin_two]; simp, ?_⟩
    have h10 : (!![0, 1; 1, 0] * !![a, 0; c, d] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      simp
    rw [← trace_symMat_conj n _ _ _ hWW, trace_symMat_of_upper n _ h10]
    simp
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim b (a - d) (-c))
    obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hb ⟨s, hs⟩
    have hPQ : (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; -t, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h10 : (!![1, 0; -t, 1] * !![a, b; c, d] * !![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      simp
      linear_combination -ht
    refine ⟨d - b * t, a + b * t, by simp [Matrix.trace_fin_two]; ring, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination (-b) * ht
    · rw [← trace_symMat_conj n _ _ _ hPQ, trace_symMat_of_upper n _ h10]
      congr 1 <;> simp <;> ring


/-! ## Scalars -/

/-- **`Sym^n` of a scalar `c` is `cⁿ`.** -/
theorem symMat_smul_one (n : ℕ) (c : R) :
    symMat n (c • (1 : Matrix (Fin 2) (Fin 2) R)) = c ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  rw [symMat_apply, linSubst_monomial]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero,
    zero_add, smul_pow]
  rw [smul_mul_smul_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.2), ← monomial_monExp,
    coeff_smul, coeff_monomial, Matrix.one_apply]
  simp only [(monExp_injective n).eq_iff, Fin.val_inj, eq_comm, smul_eq_mul]

/-- `Sym^n` is homogeneous of degree `n`. -/
theorem symMat_smul (n : ℕ) (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    symMat n (c • M) = c ^ n • symMat n M := by
  have e : c • M = (c • (1 : Matrix (Fin 2) (Fin 2) R)) * M := by rw [smul_mul_assoc, Matrix.one_mul]
  rw [e, symMat_mul, symMat_smul_one, smul_mul_assoc, Matrix.one_mul]

/-! ## An orthonormal basis for the Fock form -/

/-- `diag(√((n − i)! i!))`: the square root of the Gram matrix `gram n`. -/
def gramSqrt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal fun i => ((Real.sqrt (fac n i) : ℝ) : ℂ)

/-- `diag(1/√((n − i)! i!))`. -/
def gramSqrtInv (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal fun i => (((Real.sqrt (fac n i))⁻¹ : ℝ) : ℂ)

lemma sqrt_fac_ne_zero (n i : ℕ) : Real.sqrt (fac n i) ≠ 0 :=
  (Real.sqrt_pos.mpr (by exact_mod_cast fac_pos n i)).ne'

lemma gramSqrt_mul_inv (n : ℕ) : gramSqrt n * gramSqrtInv n = 1 := by
  rw [gramSqrt, gramSqrtInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sqrt_fac_ne_zero n i), Complex.ofReal_one]

lemma gramSqrtInv_mul (n : ℕ) : gramSqrtInv n * gramSqrt n = 1 := by
  rw [gramSqrt, gramSqrtInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sqrt_fac_ne_zero n i), Complex.ofReal_one]

lemma gramSqrt_mul_self (n : ℕ) : gramSqrt n * gramSqrt n = gram n := by
  rw [gramSqrt, gram, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

lemma gramSqrt_conjTranspose (n : ℕ) : (gramSqrt n)ᴴ = gramSqrt n := by
  rw [gramSqrt, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

lemma gramSqrtInv_conjTranspose (n : ℕ) : (gramSqrtInv n)ᴴ = gramSqrtInv n := by
  rw [gramSqrtInv, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

/-- **`Sym^n` in an orthonormal basis for the Fock form**: `√G · Sym^n(M) · √G⁻¹`. -/
def symMatU (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  gramSqrt n * symMat n M * gramSqrtInv n

theorem symMatU_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    symMatU n (M * N) = symMatU n M * symMatU n N := by
  simp only [symMatU, symMat_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gramSqrtInv n) (gramSqrt n),
    gramSqrtInv_mul, Matrix.one_mul]

theorem symMatU_one (n : ℕ) : symMatU n 1 = 1 := by
  rw [symMatU, symMat_one, Matrix.mul_one, gramSqrt_mul_inv]

theorem trace_symMatU (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : (symMatU n M).trace = (symMat n M).trace := by
  rw [symMatU, Matrix.trace_mul_cycle, gramSqrtInv_mul, Matrix.one_mul]

/-- **In the orthonormal basis the adjoint of `Sym^n(M)` is `Sym^n(Mᴴ)`**: `Sym^n` is a `*`-homomorphism. -/
theorem symMatU_conjTranspose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symMatU n Mᴴ = (symMatU n M)ᴴ := by
  have hG := gram_mul_symMat_conjTranspose n M
  rw [← gramSqrt_mul_self] at hG
  rw [symMatU, symMatU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, gramSqrt_conjTranspose,
    gramSqrtInv_conjTranspose]
  calc gramSqrt n * symMat n Mᴴ * gramSqrtInv n
      = gramSqrtInv n * (gramSqrt n * gramSqrt n * symMat n Mᴴ) * gramSqrtInv n := by
        simp only [← Matrix.mul_assoc, gramSqrtInv_mul, Matrix.one_mul]
    _ = gramSqrtInv n * ((symMat n M)ᴴ * (gramSqrt n * gramSqrt n)) * gramSqrtInv n := by rw [hG]
    _ = gramSqrtInv n * ((symMat n M)ᴴ * gramSqrt n) := by
        simp only [Matrix.mul_assoc, gramSqrt_mul_inv, Matrix.mul_one]

end RH.EichlerHurwitz

#print axioms RH.EichlerHurwitz.symMat_mul
#print axioms RH.EichlerHurwitz.symMat_one
#print axioms RH.EichlerHurwitz.symMat_smul_one
#print axioms RH.EichlerHurwitz.gram_mul_symMat_conjTranspose
#print axioms RH.EichlerHurwitz.symMatU_conjTranspose
#print axioms RH.EichlerHurwitz.exists_trace_symMat
