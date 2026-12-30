import Mathlib

/-!
# The `k`-th symmetric power of a `2 × 2` matrix

For a commutative ring `R` and `g ∈ M₂(R)`, `symPow k g ∈ M_{k+1}(R)` is the matrix of `g` acting on binary forms of
degree `k` by the linear substitution `X ↦ g₀₀X + g₁₀Y`, `Y ↦ g₀₁X + g₁₁Y`, in the monomial basis `X^i Y^{k−i}`: its
`(i, j)` entry is the coefficient of `X^i Y^{k−i}` in `(g₀₀X + g₁₀Y)^j (g₀₁X + g₁₁Y)^{k−j}`. Proved here:

* `symPow k : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (k + 1)) (Fin (k + 1)) R`, a monoid hom over every commutative ring
  (no determinant hypothesis), and `symPowGL k : GL (Fin 2) R →* GL (Fin (k + 1)) R`;
* `symPow_map`: natural in ring homs; `symPow_apply_eq_coeff`: the entry as a coefficient of a polynomial in one variable;
* `continuous_symPow`, `continuous_symPowGL`: continuous over a topological commutative ring;
* **`trace_symPow`**: `(symPow k g).trace = symTraceR k g.trace g.det`, with `symTraceR` the recursion
  `h₀ = 1, h₁ = a, h_{k+2} = a·h_{k+1} − d·h_k`, over every commutative ring;
* **`charpoly_symPow`**: for `φ : K →+* L`, `L` a field, `α + β = φ (tr g)`, `αβ = φ (det g)`:
  `(symPow k g).charpoly.map φ = ∏_{i ≤ k} (X − C (αⁱ β^{k−i}))`;
* the weight-`0` twist `(det g)⁻¹ ^ m • symPow k g`: `twistSymPowGL k m : GL (Fin 2) R →* GL (Fin (k + 1)) R`
  (`continuous_twistSymPowGL`), **`charpoly_twist`** `= ∏_{i ≤ k} (X − C (αⁱ β^{k−i} / (αβ)^m))`, and
  **`trace_twist`** `= symTraceR k (tr g) (det g) * (det g)⁻¹ ^ m`.

Method: `map_mul` is the composition of the two substitutions in `MvPolynomial (Fin 2) R`, read on the monomial
coefficients through the decomposition of a homogeneous form of degree `k` (`eq_sum_form`). Over a field with
`α + β = tr M`, `αβ = det M`, `M` is conjugate to an upper triangular `T` with diagonal `(α, β)` (the conjugator of
`RH.EichlerSelberg.trace_actLT`); `symPow T` is lower triangular with diagonal `αⁱ β^{k−i}`. The trace over a
commutative ring comes from the universal matrix over `ℤ[gᵢⱼ]`, embedded in the algebraic closure of its fraction field.

For `τ`: `k = 10`, `m = 5`, `K = ℚ_[ℓ]` gives the weight-`0` `Sym¹⁰` of the monodromy, the `ρ` of
`RH.WeilFamily.pointSum_eq_sym10PointSum`, with character `χ₁₀ = symTraceR 10 (tr σ) (det σ)` (`trace_symPowGL`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymPower

open Finset

/-! ## `h_k(a, d)` over a commutative ring -/

section SymTrace

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `h_k(a, d)`, the `Sym^k` character as a function of trace `a` and determinant `d`: `h₀ = 1`, `h₁ = a`,
`h_{k+2} = a·h_{k+1} − d·h_k`. -/
def symTraceR : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, a, _ => a
  | k + 2, a, d => a * symTraceR (k + 1) a d - d * symTraceR k a d

theorem symTraceR_map (f : R →+* S) (a d : R) : ∀ k, f (symTraceR k a d) = symTraceR k (f a) (f d)
  | 0 => by simp [symTraceR]
  | 1 => by simp [symTraceR]
  | k + 2 => by
    rw [symTraceR, symTraceR, map_sub, map_mul, map_mul, symTraceR_map f a d (k + 1), symTraceR_map f a d k]

theorem geomSum_succ (α β : R) (k : ℕ) :
    ∑ i ∈ range (k + 2), α ^ i * β ^ (k + 1 - i) = α ^ (k + 1) + β * ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

/-- **`h_k` is the complete homogeneous sum**: `h_k(α + β, αβ) = Σ_{i ≤ k} αⁱ β^{k−i}`. -/
theorem symTraceR_add_mul (α β : R) : ∀ k, symTraceR k (α + β) (α * β) = ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i)
  | 0 => by simp [symTraceR]
  | 1 => by simp [symTraceR, sum_range_succ]; ring
  | k + 2 => by
    rw [symTraceR, symTraceR_add_mul α β (k + 1), symTraceR_add_mul α β k, geomSum_succ α β (k + 1),
      geomSum_succ α β k]
    ring

end SymTrace

/-! ## The substitution and the monomial coefficients -/

section Core

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The exponent of `X^i Y^{k−i}` (`X = X 0`, `Y = X 1`). -/
def mono (k i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (k - i)

/-- The binary form `X^j Y^{k−j}`. -/
def form (k j : ℕ) : MvPolynomial (Fin 2) R := X 0 ^ j * X 1 ^ (k - j)

/-- The images of `X`, `Y` under `g`: `g₀₀X + g₁₀Y`, `g₀₁X + g₁₁Y`. -/
def lin (g : Matrix (Fin 2) (Fin 2) R) : Fin 2 → MvPolynomial (Fin 2) R :=
  ![C (g 0 0) * X 0 + C (g 1 0) * X 1, C (g 0 1) * X 0 + C (g 1 1) * X 1]

/-- The linear substitution of `g` on polynomials in `X, Y`. -/
def subst (g : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval (lin g)

theorem subst_C (g : Matrix (Fin 2) (Fin 2) R) (c : R) : subst g (C c) = C c := by
  simp [subst]

theorem subst_form (g : Matrix (Fin 2) (Fin 2) R) (k j : ℕ) :
    subst g (form k j) = lin g 0 ^ j * lin g 1 ^ (k - j) := by
  simp [subst, form]

/-- The substitutions compose as the matrices multiply. -/
theorem subst_mul (g h : Matrix (Fin 2) (Fin 2) R) : subst (g * h) = (subst g).comp (subst h) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [subst, lin, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem subst_one : subst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [subst, lin]

theorem mono_apply_zero (k i : ℕ) : mono k i 0 = i := by simp [mono]

theorem mono_apply_one (k i : ℕ) : mono k i 1 = k - i := by simp [mono]

theorem mono_eq_iff {k i : ℕ} (hi : i ≤ k) (d : Fin 2 →₀ ℕ) : mono k i = d ↔ d 0 = i ∧ d 0 + d 1 = k := by
  constructor
  · rintro rfl
    rw [mono_apply_zero, mono_apply_one]
    omega
  · rintro ⟨h0, h1⟩
    ext a
    fin_cases a
    · simp [mono_apply_zero, h0]
    · simp only [Fin.mk_one, mono_apply_one]
      omega

theorem form_eq_monomial (k j : ℕ) : (form k j : MvPolynomial (Fin 2) R) = monomial (mono k j) 1 := by
  simp [form, mono, X_pow_eq_monomial, monomial_mul]

/-- **A homogeneous form of degree `k` in `X, Y` is `Σ_{l ≤ k} c_l X^l Y^{k−l}`.** -/
theorem eq_sum_form {k : ℕ} {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous k) :
    F = ∑ l ∈ range (k + 1), C (coeff (mono k l) F) * form k l := by
  ext d
  simp only [coeff_sum, form_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hd : d 0 + d 1 = k
  · rw [sum_eq_single (d 0)]
    · rw [if_pos ((mono_eq_iff (by omega) d).2 ⟨rfl, hd⟩), (mono_eq_iff (by omega) d).2 ⟨rfl, hd⟩]
    · intro l hl hne
      rw [if_neg]
      intro h
      exact hne ((mono_eq_iff (Nat.lt_succ_iff.1 (mem_range.1 hl)) d).1 h).1.symm
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [hF.coeff_eq_zero, sum_eq_zero]
    · intro l hl
      rw [if_neg]
      intro h
      exact hd ((mono_eq_iff (Nat.lt_succ_iff.1 (mem_range.1 hl)) d).1 h).2
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      exact hd

theorem isHomogeneous_lin (g : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) : (lin g i).IsHomogeneous 1 := by
  fin_cases i <;> exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem isHomogeneous_subst_form (g : Matrix (Fin 2) (Fin 2) R) {k j : ℕ} (hj : j ≤ k) :
    (subst g (form k j)).IsHomogeneous k := by
  rw [subst_form]
  convert ((isHomogeneous_lin g 0).pow j).mul ((isHomogeneous_lin g 1).pow (k - j)) using 1
  omega

/-- The coefficient of `X^i Y^{k−i}` in `g · X^j Y^{k−j}`. -/
def ent (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (i j : ℕ) : R := coeff (mono k i) (subst g (form k j))

theorem ent_mul (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) R) (i : ℕ) {j : ℕ} (hj : j ≤ k) :
    ent k (g * h) i j = ∑ l ∈ range (k + 1), ent k g i l * ent k h l j := by
  unfold ent
  have e := eq_sum_form (isHomogeneous_subst_form h hj)
  rw [subst_mul, AlgHom.comp_apply]
  conv_lhs => rw [e]
  simp only [map_sum, map_mul, subst_C, coeff_sum, coeff_C_mul]
  exact sum_congr rfl fun l _ => mul_comm _ _

theorem ent_one (k : ℕ) {i j : ℕ} (hj : j ≤ k) :
    ent k (1 : Matrix (Fin 2) (Fin 2) R) i j = if i = j then 1 else 0 := by
  unfold ent
  rw [subst_one, AlgHom.id_apply, form_eq_monomial, coeff_monomial]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro e
    apply h
    have := congrArg (fun d => d 0) e
    simpa [mono_apply_zero] using this.symm

theorem map_lin (f : R →+* S) (g : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    MvPolynomial.map f (lin g i) = lin (g.map f) i := by
  fin_cases i <;> simp [lin]

theorem ent_map (f : R →+* S) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (i j : ℕ) :
    ent k (g.map f) i j = f (ent k g i j) := by
  unfold ent
  rw [← coeff_map, subst_form, subst_form, map_mul, map_pow, map_pow, map_lin, map_lin]

/-- **Evaluating a homogeneous form**: `F(a, b) = Σ_{l ≤ k} c_l a^l b^{k−l}`. -/
theorem aeval_eq_sum {A : Type*} [CommRing A] [Algebra R A] {k : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous k) (v : Fin 2 → A) :
    aeval v F = ∑ l ∈ range (k + 1), algebraMap R A (coeff (mono k l) F) * (v 0 ^ l * v 1 ^ (k - l)) := by
  conv_lhs => rw [eq_sum_form hF]
  simp [form]

end Core

/-! ## The monoid hom -/

section Hom

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix of `g` on binary forms of degree `k`, in the basis `X^i Y^{k−i}`. -/
def symPowMat (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j => ent k g i j

/-- **The `k`-th symmetric power** `M₂(R) →* M_{k+1}(R)`: `g` acting on binary forms of degree `k` by
`X ↦ g₀₀X + g₁₀Y`, `Y ↦ g₀₁X + g₁₁Y`, in the basis `X^i Y^{k−i}`. -/
def symPow (k : ℕ) : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (k + 1)) (Fin (k + 1)) R where
  toFun := symPowMat k
  map_one' := by
    ext i j
    simp only [symPowMat, Matrix.of_apply, Matrix.one_apply]
    rw [ent_one k (Nat.lt_succ_iff.1 j.2)]
    simp [Fin.ext_iff]
  map_mul' g h := by
    ext i j
    simp only [symPowMat, Matrix.of_apply, Matrix.mul_apply]
    rw [ent_mul k g h i (Nat.lt_succ_iff.1 j.2)]
    exact (Fin.sum_univ_eq_sum_range (fun l => ent k g i l * ent k h l j) (k + 1)).symm

theorem symPow_apply (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (k + 1)) :
    symPow k g i j = ent k g i j := rfl

/-- **Naturality**: `symPow` commutes with every ring hom. -/
theorem symPow_map (f : R →+* S) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    symPow k (g.map f) = (symPow k g).map f := by
  ext i j
  simp [symPow_apply, ent_map]

/-- **The entry as a coefficient in one variable**: `symPow k g i j` is the coefficient of `X^i` in
`(g₀₀X + g₁₀)^j (g₀₁X + g₁₁)^{k−j}`. -/
theorem symPow_apply_eq_coeff (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (k + 1)) :
    symPow k g i j = Polynomial.coeff ((Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (j : ℕ) *
      (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ (k - j)) i := by
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
  have h := aeval_eq_sum (isHomogeneous_subst_form g hj) ![(Polynomial.X : Polynomial R), 1]
  have e : MvPolynomial.aeval ![(Polynomial.X : Polynomial R), 1] (subst g (form k j)) =
      (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 1 0)) ^ (j : ℕ) *
        (Polynomial.C (g 0 1) * Polynomial.X + Polynomial.C (g 1 1)) ^ (k - j) := by
    simp [subst_form, lin, Polynomial.algebraMap_eq]
  rw [e] at h
  rw [h, Polynomial.finsetSum_coeff, sum_eq_single (i : ℕ)]
  · simp [Polynomial.algebraMap_eq, symPow_apply, ent]
  · intro l _ hne
    simp [Polynomial.algebraMap_eq, Polynomial.coeff_X_pow, Ne.symm hne]
  · intro h'
    exact absurd (mem_range.2 (Nat.lt_succ_of_le hi)) h'

/-- `symPow` on units: `GL₂(R) →* GL_{k+1}(R)`. -/
def symPowGL (k : ℕ) : GL (Fin 2) R →* GL (Fin (k + 1)) R := Units.map (symPow k)

@[simp] theorem coe_symPowGL (k : ℕ) (g : GL (Fin 2) R) :
    (symPowGL k g : Matrix (Fin (k + 1)) (Fin (k + 1)) R) = symPow k (g : Matrix (Fin 2) (Fin 2) R) := rfl

end Hom

/-! ## Triangular matrices and conjugation -/

section Triangular

open Polynomial

variable {R : Type*} [CommRing R]

theorem symPow_triangular_apply (k : ℕ) (T : Matrix (Fin 2) (Fin 2) R) (hT : T 1 0 = 0) (i j : Fin (k + 1)) :
    symPow k T i j =
      if (j : ℕ) ≤ i then T 0 0 ^ (j : ℕ) * ((C (T 0 1) * X + C (T 1 1)) ^ (k - j)).coeff (i - j) else 0 := by
  rw [symPow_apply_eq_coeff, hT, map_zero, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

/-- For `T₁₀ = 0`, `symPow k T` is lower triangular. -/
theorem symPow_triangular_lt (k : ℕ) (T : Matrix (Fin 2) (Fin 2) R) (hT : T 1 0 = 0) {i j : Fin (k + 1)}
    (h : i < j) : symPow k T i j = 0 := by
  rw [symPow_triangular_apply k T hT, if_neg]
  exact not_le.2 h

/-- For `T₁₀ = 0`, the diagonal of `symPow k T` is `T₀₀ⁱ T₁₁^{k−i}`. -/
theorem symPow_triangular_diag (k : ℕ) (T : Matrix (Fin 2) (Fin 2) R) (hT : T 1 0 = 0) (i : Fin (k + 1)) :
    symPow k T i i = T 0 0 ^ (i : ℕ) * T 1 1 ^ (k - i) := by
  rw [symPow_triangular_apply k T hT, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp

theorem charpoly_smul_symPow_triangular (k : ℕ) (T : Matrix (Fin 2) (Fin 2) R) (hT : T 1 0 = 0) (c : R) :
    (c • symPow k T).charpoly = ∏ i ∈ range (k + 1), (X - C (c * (T 0 0 ^ i * T 1 1 ^ (k - i)))) := by
  have hU : Matrix.IsUpperTriangular (Matrix.transpose (c • symPow k T)) := by
    intro i j hij
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [symPow_triangular_lt k T hT (i := j) (j := i) hij, mul_zero]
  rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ hU,
    ← Fin.prod_univ_eq_prod_range (fun i => X - C (c * (T 0 0 ^ i * T 1 1 ^ (k - i))))]
  refine prod_congr rfl fun i _ => ?_
  simp [symPow_triangular_diag k T hT]

theorem trace_symPow_triangular (k : ℕ) (T : Matrix (Fin 2) (Fin 2) R) (hT : T 1 0 = 0) :
    (symPow k T).trace = ∑ i ∈ range (k + 1), T 0 0 ^ i * T 1 1 ^ (k - i) := by
  rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range (fun i => T 0 0 ^ i * T 1 1 ^ (k - i))]
  exact sum_congr rfl fun i _ => symPow_triangular_diag k T hT i

/-- `M P = P T` with `P` a unit gives `symPow M = U · symPow T · U⁻¹`, `U = symPow P`. -/
theorem symPow_conj (k : ℕ) (P : (Matrix (Fin 2) (Fin 2) R)ˣ) {M T : Matrix (Fin 2) (Fin 2) R}
    (h : M * P = P * T) :
    symPow k M = (Units.map (symPow k) P : Matrix (Fin (k + 1)) (Fin (k + 1)) R) * symPow k T *
      ((Units.map (symPow k) P)⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) R)ˣ) := by
  have hM : M = P * T * ((P⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.coe_map, Units.coe_map_inv, ← map_mul, ← map_mul, ← hM]

/-- **Triangular form over a field**: for `α + β = tr M`, `αβ = det M`, some unit `P` and upper triangular `T` with
diagonal `(α, β)` have `M P = P T` (the conjugator of `RH.EichlerSelberg.trace_actLT` when `M₁₀ ≠ 0`). -/
theorem exists_triangular {L : Type*} [Field L] (M : Matrix (Fin 2) (Fin 2) L) (α β : L)
    (h1 : α + β = M.trace) (h2 : α * β = M.det) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) L)ˣ) (T : Matrix (Fin 2) (Fin 2) L),
      T 1 0 = 0 ∧ T 0 0 = α ∧ T 1 1 = β ∧ M * P = P * T := by
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h2
  by_cases hc : M 1 0 = 0
  · by_cases ha : M 0 0 = α
    · refine ⟨1, M, hc, ha, ?_, by simp⟩
      linear_combination -h1 - ha
    · have hb : M 0 0 = β := by
        have : (M 0 0 - α) * (M 0 0 - β) = 0 := by
          rw [hc, mul_zero, sub_zero] at h2
          linear_combination (-(M 0 0)) * h1 + h2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) ha
        · exact sub_eq_zero.1 h
      have hd : M 1 1 = α := by linear_combination -h1 - hb
      have hab : α - β ≠ 0 := fun h => ha (by rw [hb]; linear_combination -h)
      have hP : IsUnit (!![M 0 1, 1; α - β, 0] : Matrix (Fin 2) (Fin 2) L).det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
        intro h
        exact hab (by linear_combination -h)
      refine ⟨Matrix.nonsingInvUnit _ hP, !![α, 0; 0, β], rfl, rfl, rfl, ?_⟩
      show M * !![M 0 1, 1; α - β, 0] = !![M 0 1, 1; α - β, 0] * !![α, 0; 0, β]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hb, hd] <;> ring
  · have hP : IsUnit (!![α - M 1 1, 1; M 1 0, 0] : Matrix (Fin 2) (Fin 2) L).det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
      intro h
      exact hc (by linear_combination -h)
    refine ⟨Matrix.nonsingInvUnit _ hP, !![α, 1; 0, β], rfl, rfl, rfl, ?_⟩
    show M * !![α - M 1 1, 1; M 1 0, 0] = !![α - M 1 1, 1; M 1 0, 0] * !![α, 1; 0, β]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -α * h1 + h2 | linear_combination -h1

/-- **The characteristic polynomial over a field with the roots**: for `α + β = tr M`, `αβ = det M` and any scalar `c`,
`charpoly (c • symPow k M) = ∏_{i ≤ k} (X − C (c αⁱ β^{k−i}))`. -/
theorem charpoly_smul_symPow_of_roots {L : Type*} [Field L] (k : ℕ) (M : Matrix (Fin 2) (Fin 2) L) (α β c : L)
    (h1 : α + β = M.trace) (h2 : α * β = M.det) :
    (c • symPow k M).charpoly = ∏ i ∈ range (k + 1), (X - C (c * (α ^ i * β ^ (k - i)))) := by
  obtain ⟨P, T, hT, h0, h11, hMP⟩ := exists_triangular M α β h1 h2
  rw [symPow_conj k P hMP, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj, charpoly_smul_symPow_triangular k T hT c, h0, h11]

/-- **The trace over a field with the roots**: `tr (symPow k M) = Σ_{i ≤ k} αⁱ β^{k−i}`. -/
theorem trace_symPow_of_roots {L : Type*} [Field L] (k : ℕ) (M : Matrix (Fin 2) (Fin 2) L) (α β : L)
    (h1 : α + β = M.trace) (h2 : α * β = M.det) :
    (symPow k M).trace = ∑ i ∈ range (k + 1), α ^ i * β ^ (k - i) := by
  obtain ⟨P, T, hT, h0, h11, hMP⟩ := exists_triangular M α β h1 h2
  rw [symPow_conj k P hMP, Matrix.trace_units_conj, trace_symPow_triangular k T hT, h0, h11]

end Triangular

/-! ## The trace over a commutative ring, and the characteristic polynomial under base change -/

section Trace

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem trace_map_ringHom (f : R →+* S) {n : Type*} [Fintype n] (A : Matrix n n R) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, map_sum]

theorem det_map_ringHom (f : R →+* S) {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (A.map f).det = f A.det := by
  rw [RingHom.map_det]
  rfl

/-- The universal `2 × 2` matrix over `ℤ[g₀₀, g₀₁, g₁₀, g₁₁]`. -/
def univ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)

/-- Evaluation of `ℤ[gᵢⱼ]` at the entries of `g`. -/
def evalU (g : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2 × Fin 2) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => g p.1 p.2

theorem univ_map (g : Matrix (Fin 2) (Fin 2) R) : univ.map (evalU g) = g := by
  ext i j
  simp [univ, evalU]

/-- The trace formula for the universal matrix, read in the algebraic closure of the fraction field of `ℤ[gᵢⱼ]`. -/
theorem trace_symPow_univ (k : ℕ) : (symPow k univ).trace = symTraceR k univ.trace univ.det := by
  let F := FractionRing (MvPolynomial (Fin 2 × Fin 2) ℤ)
  let ι : MvPolynomial (Fin 2 × Fin 2) ℤ →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp (algebraMap _ F)
  have hι : Function.Injective ι :=
    (algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective _ F)
  apply hι
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (-ι univ.trace) * X + C (ι univ.det)) (by rw [degree_quadratic one_ne_zero]; decide)
  have hα' : α * (ι univ.trace - α) = ι univ.det := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hα
    linear_combination -hα
  rw [symTraceR_map, ← trace_map_ringHom, ← symPow_map,
    trace_symPow_of_roots k _ α (ι univ.trace - α) (by rw [trace_map_ringHom]; ring)
      (by rw [det_map_ringHom]; exact hα'),
    ← symTraceR_add_mul, add_sub_cancel, hα']

/-- **The trace of the `k`-th symmetric power**: `tr (symPow k g) = h_k(tr g, det g)`, over every commutative ring. -/
theorem trace_symPow (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    (symPow k g).trace = symTraceR k g.trace g.det := by
  have h := congrArg (evalU g) (trace_symPow_univ k)
  rwa [symTraceR_map, ← trace_map_ringHom, ← symPow_map, ← trace_map_ringHom, ← det_map_ringHom, univ_map] at h

theorem trace_symPowGL (k : ℕ) (g : GL (Fin 2) R) :
    (symPowGL k g : Matrix (Fin (k + 1)) (Fin (k + 1)) R).trace =
      symTraceR k (g : Matrix (Fin 2) (Fin 2) R).trace (g : Matrix (Fin 2) (Fin 2) R).det :=
  trace_symPow k _

/-- **The characteristic polynomial of the `k`-th symmetric power**: for `φ : K →+* L` into a field and
`α + β = φ (tr g)`, `αβ = φ (det g)`: `(symPow k g).charpoly.map φ = ∏_{i ≤ k} (X − C (αⁱ β^{k−i}))`. -/
theorem charpoly_symPow {K L : Type*} [CommRing K] [Field L] (φ : K →+* L) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (α β : L) (h1 : α + β = φ g.trace) (h2 : α * β = φ g.det) :
    (symPow k g).charpoly.map φ = ∏ i ∈ range (k + 1), (X - C (α ^ i * β ^ (k - i))) := by
  rw [← Matrix.charpoly_map, ← symPow_map, ← one_smul L (symPow k (g.map φ)),
    charpoly_smul_symPow_of_roots k _ α β 1 (by rw [trace_map_ringHom]; exact h1) (by rw [det_map_ringHom]; exact h2)]
  simp

/-- **The twisted characteristic polynomial**: `ρ(g) = (det g)⁻¹ ^ m • symPow k g` has
`charpoly.map φ = ∏_{i ≤ k} (X − C (αⁱ β^{k−i} / (αβ)^m))`. -/
theorem charpoly_twist {K L : Type*} [Field K] [Field L] (φ : K →+* L) (k m : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (α β : L) (h1 : α + β = φ g.trace) (h2 : α * β = φ g.det) :
    ((g.det)⁻¹ ^ m • symPow k g).charpoly.map φ =
      ∏ i ∈ range (k + 1), (X - C (α ^ i * β ^ (k - i) / (α * β) ^ m)) := by
  rw [← Matrix.charpoly_map, Matrix.map_smul' _ _ _ (map_mul φ), ← symPow_map,
    charpoly_smul_symPow_of_roots k _ α β _ (by rw [trace_map_ringHom]; exact h1) (by rw [det_map_ringHom]; exact h2)]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow, map_inv₀, ← h2, div_eq_inv_mul, inv_pow]

/-- **The twisted trace**: `tr ((det g)⁻¹ ^ m • symPow k g) = h_k(tr g, det g) · (det g)⁻¹ ^ m`. -/
theorem trace_twist {K : Type*} [Field K] (k m : ℕ) (g : Matrix (Fin 2) (Fin 2) K) :
    ((g.det)⁻¹ ^ m • symPow k g).trace = symTraceR k g.trace g.det * (g.det)⁻¹ ^ m := by
  rw [Matrix.trace_smul, smul_eq_mul, trace_symPow, mul_comm]

/-- `Sym¹⁰` of the Fibonacci matrix `(2 1; 1 1)` (eigenvalues `φ^{±2}`) has trace `F₂₂ = 17711`. -/
theorem trace_symPow_ten_fib : (symPow 10 !![(2 : ℤ), 1; 1, 1]).trace = 17711 := by
  rw [trace_symPow, Matrix.trace_fin_two, Matrix.det_fin_two]
  decide

end Trace

/-! ## The weight-`0` twist on `GL₂` -/

section Twist

variable {R : Type*} [CommRing R]

/-- The character `g ↦ (det g)⁻¹ ^ m` of `GL₂(R)`. -/
def detInvPow (m : ℕ) : GL (Fin 2) R →* Rˣ := (Matrix.GeneralLinearGroup.det)⁻¹ ^ m

theorem detInvPow_apply (m : ℕ) (g : GL (Fin 2) R) :
    detInvPow m g = (Matrix.GeneralLinearGroup.det g)⁻¹ ^ m := rfl

theorem coe_detInvPow (m : ℕ) (g : GL (Fin 2) R) :
    (detInvPow m g : R) = (((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det) ^ m := by
  rw [detInvPow_apply, Units.val_pow_eq_pow_val, ← map_inv, Matrix.GeneralLinearGroup.val_det_apply]

/-- **The weight-`0` twist of `Sym^k`**: `g ↦ (det g)⁻¹ ^ m • symPow k g`, a hom `GL₂(R) →* GL_{k+1}(R)`. -/
def twistSymPowGL (k m : ℕ) : GL (Fin 2) R →* GL (Fin (k + 1)) R where
  toFun g := Matrix.GeneralLinearGroup.scalar (Fin (k + 1)) (detInvPow m g) * symPowGL k g
  map_one' := by simp
  map_mul' g h := by
    have hc : Commute (Matrix.GeneralLinearGroup.scalar (Fin (k + 1)) (detInvPow m h)) (symPowGL k g) := by
      apply Units.ext
      exact Matrix.scalar_commute _ (fun r' => Commute.all _ r') _
    simp only [map_mul]
    exact hc.mul_mul_mul_comm _ _

theorem coe_twistSymPowGL (k m : ℕ) (g : GL (Fin 2) R) :
    (twistSymPowGL k m g : Matrix (Fin (k + 1)) (Fin (k + 1)) R) =
      (detInvPow m g : R) • symPow k (g : Matrix (Fin 2) (Fin 2) R) := by
  show Matrix.scalar (Fin (k + 1)) (detInvPow m g : R) * symPow k (g : Matrix (Fin 2) (Fin 2) R) = _
  rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

/-- Over a field the twist is `(det g)⁻¹ ^ m • symPow k g`. -/
theorem coe_twistSymPowGL_field {K : Type*} [Field K] (k m : ℕ) (g : GL (Fin 2) K) :
    (twistSymPowGL k m g : Matrix (Fin (k + 1)) (Fin (k + 1)) K) =
      ((g : Matrix (Fin 2) (Fin 2) K).det)⁻¹ ^ m • symPow k (g : Matrix (Fin 2) (Fin 2) K) := by
  rw [coe_twistSymPowGL, detInvPow_apply, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Matrix.GeneralLinearGroup.val_det_apply]

theorem trace_twistSymPowGL {K : Type*} [Field K] (k m : ℕ) (g : GL (Fin 2) K) :
    (twistSymPowGL k m g : Matrix (Fin (k + 1)) (Fin (k + 1)) K).trace =
      symTraceR k (g : Matrix (Fin 2) (Fin 2) K).trace (g : Matrix (Fin 2) (Fin 2) K).det *
        ((g : Matrix (Fin 2) (Fin 2) K).det)⁻¹ ^ m := by
  rw [coe_twistSymPowGL_field, trace_twist]

theorem charpoly_twistSymPowGL {K L : Type*} [Field K] [Field L] (φ : K →+* L) (k m : ℕ) (g : GL (Fin 2) K)
    (α β : L) (h1 : α + β = φ (g : Matrix (Fin 2) (Fin 2) K).trace)
    (h2 : α * β = φ (g : Matrix (Fin 2) (Fin 2) K).det) :
    (twistSymPowGL k m g : Matrix (Fin (k + 1)) (Fin (k + 1)) K).charpoly.map φ =
      ∏ i ∈ range (k + 1), (Polynomial.X - Polynomial.C (α ^ i * β ^ (k - i) / (α * β) ^ m)) := by
  rw [coe_twistSymPowGL_field, charpoly_twist φ k m _ α β h1 h2]

end Twist

/-! ## Continuity -/

section Continuity

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The universal matrix over `R[gᵢⱼ]`. -/
def univR : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) R) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

omit [TopologicalSpace R] [IsTopologicalRing R] in
/-- The entries of `symPow k g` are fixed polynomials in the entries of `g`. -/
theorem symPow_eq_eval (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (k + 1)) :
    symPow k g i j = MvPolynomial.eval (fun p : Fin 2 × Fin 2 => g p.1 p.2) (symPow k univR i j) := by
  have h : univR.map (MvPolynomial.eval fun p : Fin 2 × Fin 2 => g p.1 p.2) = g := by
    ext a b
    simp [univR]
  conv_lhs => rw [← h]
  rw [symPow_map]
  rfl

theorem continuous_symPow (k : ℕ) :
    Continuous (symPow k : Matrix (Fin 2) (Fin 2) R → Matrix (Fin (k + 1)) (Fin (k + 1)) R) := by
  refine continuous_matrix fun i j => ?_
  rw [show (fun g : Matrix (Fin 2) (Fin 2) R => symPow k g i j) =
    fun g => MvPolynomial.eval (fun p : Fin 2 × Fin 2 => g p.1 p.2) (symPow k univR i j) from
      funext fun g => symPow_eq_eval k g i j]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

theorem continuous_symPowGL (k : ℕ) : Continuous (symPowGL k : GL (Fin 2) R → GL (Fin (k + 1)) R) :=
  Units.continuous_iff.2
    ⟨(continuous_symPow k).comp Units.continuous_val, (continuous_symPow k).comp Units.continuous_coe_inv⟩

/-- The twist is continuous on `GL₂(R)` with its units topology; no continuity of inversion in `R` is used. -/
theorem continuous_twistSymPowGL (k m : ℕ) :
    Continuous (twistSymPowGL k m : GL (Fin 2) R → GL (Fin (k + 1)) R) := by
  have hv : Continuous fun g : GL (Fin 2) R => (twistSymPowGL k m g : Matrix (Fin (k + 1)) (Fin (k + 1)) R) := by
    simp_rw [coe_twistSymPowGL, coe_detInvPow]
    exact ((Units.continuous_coe_inv.matrix_det).pow m).smul ((continuous_symPow k).comp Units.continuous_val)
  have hw : Continuous fun g : GL (Fin 2) R =>
      (twistSymPowGL k m g⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) R) := by
    simp_rw [coe_twistSymPowGL, coe_detInvPow, inv_inv]
    exact ((Units.continuous_val.matrix_det).pow m).smul ((continuous_symPow k).comp Units.continuous_coe_inv)
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  simpa only [map_inv] using hw

end Continuity

end RH.SymPower
