import Vendor.Whole.Dec18.TurokCmHartnollMp.TowerCancellation

/-!
# The characteristic polynomial of the weight-0 twist of `Sym¹⁰`, over `ℚ`

Tom, 2026-12-29: "Go after Sym¹⁰".

For a `2 × 2` matrix `g` with trace `a ∈ ℤ`, determinant `q ∈ ℕ`, `q ≠ 0`, and eigenvalues `α, β` (in any field containing
them), the weight-0 twist `ρ(g) = Sym¹⁰ g ⊗ det g⁻⁵` has eigenvalues `αⁱβ^{10−i}/(αβ)⁵`, `i ≤ 10`. Pairing `i` with
`10 − i` (product `1`, sum `(α^{2j} + β^{2j})/q^j`, `j = 5 − i`) and the middle eigenvalue `1`:

`charpoly ρ(g) = (X − 1) ∏_{j=1}^{5} (X² − s_{2j}(a, q) q^{−j} X + 1)`,

with `s_m(a, q) = αᵐ + βᵐ` the tree's `RH.TowerCancellation.powSum`. This polynomial has **rational** coefficients; it is
`sym10TwistPoly a q`.

* `map_sym10TwistPoly`: for `α + β = a`, `αβ = q ≠ 0` in any field `L` and any `φ : ℚ →+* L`,
  `(sym10TwistPoly a q).map φ = ∏_{i ≤ 10} (X − αⁱβ^{10−i}/(αβ)⁵)`;
* `norm_eq_one_of_isRoot`: if `a² ≤ 4q` (Hasse), every complex root of `sym10TwistPoly a q` has absolute value `1`
  (`α = (a + i√(4q − a²))/2`, `β = ᾱ`, `‖α‖ = ‖β‖`);
* `charpoly_eq_sym10TwistPoly`: the bridge from the shape of `RH.SymPower.charpoly_twist` (the charpoly of `ρ(g)` over an
  extension containing the eigenvalues `α, β` of `g` is `∏ (X − αⁱβ^{10−i}/(αβ)⁵)`) to
  `charpoly ρ(g) = sym10TwistPoly (tr g) (det g)`; `exists_charpoly_eq_mul`: the eigenvalues exist in
  `AlgebraicClosure K`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial RH.TowerCancellation

namespace RH.Sym10Weil

/-- **The characteristic polynomial of the weight-0 twist of `Sym¹⁰`**, as a function of trace `a` and determinant `q`:
`(X − 1) ∏_{j=1}^{5} (X² − (s_{2j}(a, q)/q^j) X + 1)`, `s_m = powSum a q m`. -/
def sym10TwistPoly (a : ℤ) (q : ℕ) : ℚ[X] :=
  (X - 1) * ∏ j ∈ Finset.range 5,
    (X ^ 2 - C ((powSum a (q : ℤ) (2 * (j + 1)) : ℚ) / (q : ℚ) ^ (j + 1)) * X + 1)

/-- The `i`-th eigenvalue `αⁱβ^{10−i}/(αβ)⁵` of the twisted `Sym¹⁰`. -/
def sym10Root {L : Type*} [Field L] (α β : L) (i : ℕ) : L := α ^ i * β ^ (10 - i) / (α * β) ^ 5

/-- `(X − a)(X − b) = X² − (a + b) X + 1` when `ab = 1`. -/
theorem pair_mul {L : Type*} [Field L] (a b : L) (h : a * b = 1) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + 1 := by
  have hC : C a * C b = (1 : L[X]) := by rw [← C_mul, h, C_1]
  rw [C_add]
  linear_combination hC

/-- **The twisted `Sym¹⁰` charpoly in terms of the eigenvalues**: for `α + β = a`, `αβ = q ≠ 0` in a field `L`,
`(sym10TwistPoly a q).map φ = ∏_{i ≤ 10} (X − αⁱβ^{10−i}/(αβ)⁵)` for every `φ : ℚ →+* L`. -/
theorem map_sym10TwistPoly {L : Type*} [Field L] (φ : ℚ →+* L) (a : ℤ) (q : ℕ) (α β : L)
    (hs : α + β = a) (hp : α * β = q) (hq : (q : L) ≠ 0) :
    (sym10TwistPoly a q).map φ = ∏ i ∈ Finset.range 11, (X - C (sym10Root α β i)) := by
  have hαβ : α * β ≠ 0 := hp ▸ hq
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  have hpow : ∀ m, ((powSum a (q : ℤ) m : ℤ) : L) = α ^ m + β ^ m :=
    powSum_eq a q α β (by rw [hs]) (by rw [hp]; push_cast; rfl)
  have hcoef : ∀ m, φ ((powSum a (q : ℤ) (2 * m) : ℚ) / (q : ℚ) ^ m) =
      (α ^ (2 * m) + β ^ (2 * m)) / (α * β) ^ m := by
    intro m
    rw [map_div₀, map_pow, map_natCast, map_intCast, hpow, hp]
  simp only [sym10TwistPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_prod, map_X, Polynomial.map_one, map_C, hcoef]
  have h5 : sym10Root α β 5 = 1 := by
    simp only [sym10Root]
    field_simp
  have p0 : sym10Root α β 4 * sym10Root α β 6 = 1 := by simp only [sym10Root]; field_simp; ring
  have p1 : sym10Root α β 3 * sym10Root α β 7 = 1 := by simp only [sym10Root]; field_simp; ring
  have p2 : sym10Root α β 2 * sym10Root α β 8 = 1 := by simp only [sym10Root]; field_simp; ring
  have p3 : sym10Root α β 1 * sym10Root α β 9 = 1 := by simp only [sym10Root]; field_simp; ring
  have p4 : sym10Root α β 0 * sym10Root α β 10 = 1 := by simp only [sym10Root]; field_simp; ring
  have s0 : sym10Root α β 4 + sym10Root α β 6 =
      (α ^ (2 * (0 + 1)) + β ^ (2 * (0 + 1))) / (α * β) ^ (0 + 1) := by
    simp only [sym10Root]; field_simp; ring
  have s1 : sym10Root α β 3 + sym10Root α β 7 =
      (α ^ (2 * (1 + 1)) + β ^ (2 * (1 + 1))) / (α * β) ^ (1 + 1) := by
    simp only [sym10Root]; field_simp; ring
  have s2 : sym10Root α β 2 + sym10Root α β 8 =
      (α ^ (2 * (2 + 1)) + β ^ (2 * (2 + 1))) / (α * β) ^ (2 + 1) := by
    simp only [sym10Root]; field_simp; ring
  have s3 : sym10Root α β 1 + sym10Root α β 9 =
      (α ^ (2 * (3 + 1)) + β ^ (2 * (3 + 1))) / (α * β) ^ (3 + 1) := by
    simp only [sym10Root]; field_simp; ring
  have s4 : sym10Root α β 0 + sym10Root α β 10 =
      (α ^ (2 * (4 + 1)) + β ^ (2 * (4 + 1))) / (α * β) ^ (4 + 1) := by
    simp only [sym10Root]; field_simp; ring
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, ← s0, ← s1, ← s2, ← s3, ← s4, ← pair_mul _ _ p0,
    ← pair_mul _ _ p1, ← pair_mul _ _ p2, ← pair_mul _ _ p3, ← pair_mul _ _ p4]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  rw [h5, C_1]
  ring

/-! ## The roots in `ℂ` have absolute value `1` under Hasse -/

/-- If `‖α‖ = ‖β‖ ≠ 0`, every eigenvalue `αⁱβ^{10−i}/(αβ)⁵`, `i ≤ 10`, has absolute value `1`. -/
theorem norm_sym10Root (α β : ℂ) (h : ‖α‖ = ‖β‖) (hα : α ≠ 0) {i : ℕ} (hi : i ≤ 10) :
    ‖sym10Root α β i‖ = 1 := by
  have hs : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
  rw [sym10Root, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, ← h, ← pow_add,
    Nat.add_sub_cancel' hi, show (‖α‖ * ‖α‖) ^ 5 = ‖α‖ ^ 10 by ring]
  exact div_self (pow_ne_zero 10 hs)

/-- **Complex eigenvalues under Hasse**: for `a² ≤ 4q` there are `α, β ∈ ℂ` with `α + β = a`, `αβ = q` and `‖α‖ = ‖β‖`
(`α = (a + i√(4q − a²))/2`, `β = ᾱ`). -/
theorem exists_roots_norm_eq (a : ℤ) (q : ℕ) (h : a ^ 2 ≤ 4 * (q : ℤ)) :
    ∃ α β : ℂ, α + β = a ∧ α * β = q ∧ ‖α‖ = ‖β‖ := by
  have hD : (0 : ℝ) ≤ 4 * q - (a : ℝ) ^ 2 := by
    have : ((a : ℝ)) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h
    linarith
  set α : ℂ := ⟨(a : ℝ) / 2, Real.sqrt (4 * q - (a : ℝ) ^ 2) / 2⟩ with hα
  refine ⟨α, (starRingEnd ℂ) α, ?_, ?_, (Complex.norm_conj α).symm⟩
  · rw [Complex.add_conj]
    simp [α]
    ring
  · rw [Complex.mul_conj, Complex.normSq_apply, ← Complex.ofReal_natCast]
    congr 1
    simp only [α]
    nlinarith [Real.mul_self_sqrt hD]

/-- **Every complex root of `sym10TwistPoly a q` has absolute value `1`** when `q ≠ 0` and `a² ≤ 4q`. -/
theorem norm_eq_one_of_isRoot (a : ℤ) (q : ℕ) (hq : q ≠ 0) (h : a ^ 2 ≤ 4 * (q : ℤ)) (φ : ℚ →+* ℂ) (z : ℂ)
    (hz : ((sym10TwistPoly a q).map φ).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨α, β, hs, hp, hn⟩ := exists_roots_norm_eq a q h
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hα : α ≠ 0 := left_ne_zero_of_mul (hp ▸ hqC)
  rw [map_sym10TwistPoly φ a q α β hs hp hqC, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hzi
  rw [hzi]
  exact norm_sym10Root α β hn hα (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-! ## The bridge from the eigenvalue shape -/

/-- The characteristic polynomial of a `2 × 2` matrix splits in `AlgebraicClosure K`. -/
theorem exists_charpoly_eq_mul {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    ∃ α β : AlgebraicClosure K,
      A.charpoly.map (algebraMap K (AlgebraicClosure K)) = (X - C α) * (X - C β) := by
  set t := algebraMap K (AlgebraicClosure K) A.trace
  set d := algebraMap K (AlgebraicClosure K) A.det
  have hp : A.charpoly.map (algebraMap K (AlgebraicClosure K)) = X ^ 2 - C t * X + C d := by
    rw [Matrix.charpoly_fin_two]
    simp [t, d]
  have hdeg : (X ^ 2 - C t * X + C d : (AlgebraicClosure K)[X]).degree ≠ 0 := by
    intro h0
    have h2 : (X ^ 2 - C t * X + C d : (AlgebraicClosure K)[X]).natDegree = 2 := by
      rw [← hp, Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have := natDegree_eq_of_degree_eq_some h0
    simp [h2] at this
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨α, t - α, ?_⟩
  rw [hp]
  have hr : α ^ 2 - t * α + d = 0 := by simpa using hα
  have hd : d = α * (t - α) := by linear_combination hr
  rw [hd, C_mul, C_sub]
  ring

/-- **Vieta for a `2 × 2` matrix**: if `charpoly A` factors as `(X − α)(X − β)` along `φ`, then `α + β = φ (tr A)` and
`αβ = φ (det A)`. -/
theorem add_mul_of_charpoly_eq_mul {K L : Type*} [Field K] [Field L] (φ : K →+* L) (A : Matrix (Fin 2) (Fin 2) K)
    (α β : L) (hA : A.charpoly.map φ = (X - C α) * (X - C β)) :
    α + β = φ A.trace ∧ α * β = φ A.det := by
  have e : (X - C α) * (X - C β) = X ^ 2 - C (α + β) * X + C (α * β) := by
    rw [C_add, C_mul]
    ring
  rw [Matrix.charpoly_fin_two, e] at hA
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] at hA
  have h0 := congrArg (fun P => P.coeff 0) hA
  have h1 := congrArg (fun P => P.coeff 1) hA
  simp at h0 h1
  exact ⟨by linear_combination h1, h0.symm⟩

/-- **The bridge**: if `A` (`2 × 2`, trace `a`, determinant `q ≠ 0`) has eigenvalues `α, β` in an extension `L`, and the
characteristic polynomial of `B` (`11 × 11`) over `L` is `∏_{i ≤ 10} (X − αⁱβ^{10−i}/(αβ)⁵)` (the shape of
`RH.SymPower.charpoly_twist` for `B = ρ(g)`, `A = g`), then `charpoly B = sym10TwistPoly a q` over `K`. -/
theorem charpoly_eq_sym10TwistPoly {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    (A : Matrix (Fin 2) (Fin 2) K) (B : Matrix (Fin 11) (Fin 11) K) (a : ℤ) (q : ℕ)
    (htr : A.trace = a) (hdet : A.det = q) (hq : q ≠ 0) (α β : L)
    (hA : A.charpoly.map (algebraMap K L) = (X - C α) * (X - C β))
    (hB : B.charpoly.map (algebraMap K L) =
      ∏ i ∈ Finset.range 11, (X - C (α ^ i * β ^ (10 - i) / (α * β) ^ 5))) :
    B.charpoly = (sym10TwistPoly a q).map (algebraMap ℚ K) := by
  obtain ⟨h1, h0⟩ := add_mul_of_charpoly_eq_mul (algebraMap K L) A α β hA
  have hs : α + β = ((a : ℤ) : L) := by rw [h1, htr, map_intCast]
  have hp : α * β = ((q : ℕ) : L) := by rw [h0, hdet, map_natCast]
  have hqL : ((q : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hq)
  have hmap := map_sym10TwistPoly ((algebraMap K L).comp (algebraMap ℚ K)) a q α β hs hp hqL
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hB, Polynomial.map_map, hmap]
  rfl

end RH.Sym10Weil
