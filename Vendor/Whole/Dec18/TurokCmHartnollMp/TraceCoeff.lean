import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# Rationality with coefficients: the `Sym^m` point sums of the Weierstrass family as exponential sums

Weil I needs the point sums of a lisse sheaf along the tower `𝔽_{qⁿ}` to be finite exponential sums `∑ cᵢ λᵢⁿ` (the
trace formula's shape). For `Sym^m` of the Weierstrass family `y² = x³ + Ax + B`, this file reduces that to constant
coefficients, i.e. to point counts of varieties.

* Exponential sums (`IsExpSum`) are closed under sums, products and powers of a base.
* `Sym^m` of a Frobenius with trace `q − X` and determinant `q` is a polynomial in `X` with coefficients in `ℤ[q]`
  (`symPoly`, `eval_symPoly`).
* Over a finite field `L` with `q` elements, the `Sym^m` sum over the nonsingular models is a `ℤ[q]`-combination of the
  fibre-power counts `N_j = ∑_{Δ(A,B) ≠ 0} aff(A, B)^j`, where `aff` counts affine points (`symSumField_eq`).
* So along any tower `#L_n = Q^{n+1}` on which every `N_j` is an exponential sum, so is every `Sym^m` sum
  (`symSum_isExpSum`).
* `N_j` is the solution count of an explicit polynomial system in `3 + 2j` variables, `w Δ = 1`, `y_i² = x_i³ + Ax_i + B`
  (`fibreSystem`, `card_fibreSystem`). Dwork's rationality theorem (in the tree, P2M) applies to it.
-/

namespace RH.TraceCoeff

open Finset Polynomial RH.LefschetzTau

/-! ## 1. Exponential sums -/

/-- `s` is a finite exponential sum: `s n = ∑ᵢ cᵢ λᵢⁿ` over `i : Fin r`. -/
def IsExpSum (s : ℕ → ℂ) : Prop := ∃ (r : ℕ) (c lam : Fin r → ℂ), ∀ n, s n = ∑ i, c i * lam i ^ n

theorem IsExpSum.const_mul_pow (c b : ℂ) : IsExpSum fun n => c * b ^ n :=
  ⟨1, fun _ => c, fun _ => b, fun n => by simp⟩

theorem IsExpSum.zero : IsExpSum fun _ => 0 := ⟨0, Fin.elim0, Fin.elim0, fun n => by simp⟩

theorem IsExpSum.add {s t : ℕ → ℂ} (hs : IsExpSum s) (ht : IsExpSum t) : IsExpSum fun n => s n + t n := by
  obtain ⟨r, c, lam, hL⟩ := hs
  obtain ⟨r', c', lam', hM⟩ := ht
  refine ⟨r + r', Fin.append c c', Fin.append lam lam', fun n => ?_⟩
  show s n + t n = _
  rw [hL, hM, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem IsExpSum.mul {s t : ℕ → ℂ} (hs : IsExpSum s) (ht : IsExpSum t) : IsExpSum fun n => s n * t n := by
  obtain ⟨r, c, lam, hL⟩ := hs
  obtain ⟨r', c', lam', hM⟩ := ht
  refine ⟨r * r', fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2,
    fun k => lam (finProdFinEquiv.symm k).1 * lam' (finProdFinEquiv.symm k).2, fun n => ?_⟩
  show s n * t n = _
  rw [hL, hM, sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp finProdFinEquiv]
  apply Fintype.sum_congr; intro x
  simp only [Equiv.symm_apply_apply, mul_pow]
  ring

theorem IsExpSum.finset_sum {ι : Type*} (S : Finset ι) {s : ι → ℕ → ℂ} (h : ∀ i ∈ S, IsExpSum (s i)) :
    IsExpSum fun n => ∑ i ∈ S, s i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsExpSum.zero
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A polynomial in `Q^{n+1}` with integer coefficients is an exponential sum in `n`. -/
theorem IsExpSum.poly_eval (f : ℤ[X]) (Q : ℂ) : IsExpSum fun n => (f.map (Int.castRingHom ℂ)).eval (Q ^ (n + 1)) := by
  have : ∀ n, (f.map (Int.castRingHom ℂ)).eval (Q ^ (n + 1)) =
      ∑ i ∈ range (f.natDegree + 1), ((f.coeff i : ℂ) * Q ^ i) * (Q ^ i) ^ n := by
    intro n
    rw [eval_eq_sum_range' (n := f.natDegree + 1) (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]; omega)]
    apply sum_congr rfl
    intro i _
    rw [coeff_map, eq_intCast, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    ring_nf
  simp only [this]
  exact IsExpSum.finset_sum _ fun i _ => IsExpSum.const_mul_pow _ _

/-! ## 2. `Sym^m` as a polynomial -/

/-- `Sym^m` of a Frobenius with trace `Q − X` and determinant `Q`, as a polynomial in `X` with coefficients in `ℤ[Q]`:
`P₀ = 1`, `P₁ = Q − X`, `P_{m+2} = (Q − X) P_{m+1} − Q P_m`. -/
noncomputable def symPoly : ℕ → (ℤ[X])[X]
  | 0 => 1
  | 1 => C X - X
  | m + 2 => (C X - X) * symPoly (m + 1) - C X * symPoly m

/-- Evaluating `symPoly m` at `Q = q`, `X = a` gives `h_m(q − a, q)`. -/
theorem eval_symPoly (q a : ℤ) : ∀ m,
    ((symPoly m).map (evalRingHom q)).eval a = symTrace m (q - a) q
  | 0 => by simp [symPoly, symTrace]
  | 1 => by simp [symPoly, symTrace]
  | m + 2 => by
    simp only [symPoly, symTrace, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_X,
      eval_sub, eval_mul, eval_C, eval_X, coe_evalRingHom, eval_X]
    rw [eval_symPoly q a (m + 1), eval_symPoly q a m]

/-! ## 3. The `Sym^m` sum over a finite field -/

variable (L : Type*) [Field L] [Fintype L] [DecidableEq L]

/-- The affine points of `y² = x³ + Ax + B` over `L`. -/
def aff (A B : L) : ℕ := (univ.filter fun xy : L × L => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B).card

/-- The `j`-th fibre-power count: `∑_{Δ(A,B) ≠ 0} aff(A, B)^j`. -/
def fibreCount (j : ℕ) : ℕ :=
  ∑ A : L, ∑ B : L, if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else aff L A B ^ j

/-- The `Sym^m` sum over the nonsingular short Weierstrass models: `∑ h_m(q − aff, q)`, `q = #L`. -/
def symSumField (m : ℕ) : ℤ :=
  ∑ A : L, ∑ B : L, if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else
    symTrace m ((Fintype.card L : ℤ) - aff L A B) (Fintype.card L)

/-- **The `Sym^m` sum is a `ℤ[q]`-combination of fibre-power counts**: `∑ h_m(q − aff, q) = ∑_j c_j(q) N_j`, with
`c_j = coeff_j (symPoly m)`. On the proof path it reduces the trace formula with coefficients for `Sym^m` to point
counts of varieties. -/
theorem symSumField_eq (m : ℕ) :
    symSumField L m = ∑ j ∈ range ((symPoly m).natDegree + 1),
      ((symPoly m).coeff j).eval (Fintype.card L : ℤ) * fibreCount L j := by
  set q : ℤ := (Fintype.card L : ℤ)
  set D := range ((symPoly m).natDegree + 1)
  have hpt : ∀ A B : L, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else symTrace m (q - aff L A B) q) =
      ∑ j ∈ D, ((symPoly m).coeff j).eval q *
        (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else (aff L A B : ℤ) ^ j) := by
    intro A B
    split_ifs with h
    · simp
    · rw [← eval_symPoly, eval_eq_sum_range' (n := (symPoly m).natDegree + 1)]
      · apply sum_congr rfl; intro j _
        rw [coeff_map, coe_evalRingHom]
      · have := natDegree_map_le (f := evalRingHom q) (p := symPoly m)
        omega
  unfold symSumField fibreCount
  calc (∑ A : L, ∑ B : L, if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else symTrace m (q - aff L A B) q)
      = ∑ A : L, ∑ B : L, ∑ j ∈ D, ((symPoly m).coeff j).eval q *
          (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else (aff L A B : ℤ) ^ j) :=
        sum_congr rfl fun A _ => sum_congr rfl fun B _ => hpt A B
    _ = ∑ A : L, ∑ j ∈ D, ∑ B : L, ((symPoly m).coeff j).eval q *
          (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else (aff L A B : ℤ) ^ j) :=
        sum_congr rfl fun A _ => sum_comm
    _ = ∑ j ∈ D, ∑ A : L, ∑ B : L, ((symPoly m).coeff j).eval q *
          (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else (aff L A B : ℤ) ^ j) := sum_comm
    _ = _ := by
        apply sum_congr rfl; intro j _
        push_cast
        rw [mul_sum]
        apply sum_congr rfl; intro A _
        rw [mul_sum]

/-- **Rationality with coefficients, reduced to constant coefficients**: along a tower of finite fields `L n` with
`#L n = Q^{n+1}`, if every fibre-power count `N_j` is an exponential sum in `n`, then so is every `Sym^m` sum. -/
theorem symSum_isExpSum (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    (Q : ℕ) (hcard : ∀ n, Fintype.card (L n) = Q ^ (n + 1))
    (hN : ∀ j, IsExpSum fun n => (fibreCount (L n) j : ℂ)) (m : ℕ) :
    IsExpSum fun n => (symSumField (L n) m : ℂ) := by
  have e : ∀ n, (symSumField (L n) m : ℂ) = ∑ j ∈ range ((symPoly m).natDegree + 1),
      (((symPoly m).coeff j).map (Int.castRingHom ℂ)).eval ((Q : ℂ) ^ (n + 1)) * (fibreCount (L n) j : ℂ) := by
    intro n
    rw [symSumField_eq, hcard n, Int.cast_sum]
    apply sum_congr rfl; intro j _
    rw [Int.cast_mul, Int.cast_natCast]
    congr 1
    rw [eval_map, show ((Q : ℂ)) ^ (n + 1) = Int.castRingHom ℂ ((Q : ℤ) ^ (n + 1)) by simp [map_pow],
      eval₂_hom]
    simp
  simp only [e]
  exact IsExpSum.finset_sum _ fun j _ => (IsExpSum.poly_eval _ _).mul (hN j)

/-! ## 4. The fibre powers as polynomial systems -/

/-- The variables of the `j`-fold fibre power: `A, B, w` (`Fin 3`) and `xᵢ, yᵢ` (`(i, false)`, `(i, true)`). -/
abbrev FibreVar (j : ℕ) := Fin 3 ⊕ (Fin j × Bool)

variable (k : Type*) [Field k]

/-- `w (4A³ + 27B²) − 1`: the discriminant is invertible. -/
noncomputable def discEq (j : ℕ) : MvPolynomial (FibreVar j) k :=
  MvPolynomial.X (Sum.inl 2) * (4 * MvPolynomial.X (Sum.inl 0) ^ 3 + 27 * MvPolynomial.X (Sum.inl 1) ^ 2) - 1

/-- `yᵢ² − (xᵢ³ + A xᵢ + B)`: the `i`-th point lies on the curve. -/
noncomputable def curveEq (j : ℕ) (i : Fin j) : MvPolynomial (FibreVar j) k :=
  MvPolynomial.X (Sum.inr (i, true)) ^ 2 - (MvPolynomial.X (Sum.inr (i, false)) ^ 3 +
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr (i, false)) + MvPolynomial.X (Sum.inl 1))

open Classical in
/-- The `j`-fold fibre power of the Weierstrass family over `Δ ≠ 0`, as a finite polynomial system. -/
noncomputable def fibreSystem (j : ℕ) : Finset (MvPolynomial (FibreVar j) k) :=
  insert (discEq k j) (univ.image (curveEq k j))

variable {k} (L : Type*) [Field L] [Fintype L] [DecidableEq L] [Algebra k L]

omit [Fintype L] [DecidableEq L] in
theorem mem_fibreSystem_iff (j : ℕ) (u : FibreVar j → L) :
    (∀ g ∈ fibreSystem k j, MvPolynomial.aeval u g = 0) ↔
      u (Sum.inl 2) * (4 * u (Sum.inl 0) ^ 3 + 27 * u (Sum.inl 1) ^ 2) = 1 ∧
        ∀ i, u (Sum.inr (i, true)) ^ 2 = u (Sum.inr (i, false)) ^ 3 + u (Sum.inl 0) * u (Sum.inr (i, false)) +
          u (Sum.inl 1) := by
  classical
  simp only [fibreSystem, mem_insert, mem_image, mem_univ, true_and, forall_eq_or_imp,
    forall_exists_index, forall_apply_eq_imp_iff]
  simp only [discEq, curveEq, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
    sub_eq_zero]

/-- The solutions of the fibre system, as pairs `(A, B)` with `Δ ≠ 0` and `j` points on `y² = x³ + Ax + B`. -/
noncomputable def fibreSolEquiv (j : ℕ) :
    {u : FibreVar j → L // ∀ g ∈ fibreSystem k j, MvPolynomial.aeval u g = 0} ≃
      Σ ab : {ab : L × L // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0},
        (Fin j → {xy : L × L // xy.2 ^ 2 = xy.1 ^ 3 + ab.1.1 * xy.1 + ab.1.2}) where
  toFun u :=
    have h := (mem_fibreSystem_iff L j u.1).1 u.2
    ⟨⟨(u.1 (Sum.inl 0), u.1 (Sum.inl 1)), right_ne_zero_of_mul_eq_one h.1⟩,
      fun i => ⟨(u.1 (Sum.inr (i, false)), u.1 (Sum.inr (i, true))), h.2 i⟩⟩
  invFun x :=
    ⟨Sum.elim ![x.1.1.1, x.1.1.2, (4 * x.1.1.1 ^ 3 + 27 * x.1.1.2 ^ 2)⁻¹]
        (fun pb => if pb.2 then (x.2 pb.1).1.2 else (x.2 pb.1).1.1),
      (mem_fibreSystem_iff L j _).2 ⟨by simp [inv_mul_cancel₀ x.1.2], fun i => by simpa using (x.2 i).2⟩⟩
  left_inv u := by
    have h := (mem_fibreSystem_iff L j u.1).1 u.2
    apply Subtype.ext
    funext v
    rcases v with t | ⟨i, b⟩
    · fin_cases t
      · rfl
      · rfl
      · simp only [Sum.elim_inl]
        show (4 * u.1 (Sum.inl 0) ^ 3 + 27 * u.1 (Sum.inl 1) ^ 2)⁻¹ = u.1 (Sum.inl 2)
        exact (eq_inv_of_mul_eq_one_left h.1).symm
    · cases b <;> rfl
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, xy⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr

/-- **The fibre system counts the fibre power**: it has `N_j = ∑_{Δ(A,B) ≠ 0} aff(A, B)^j` solutions over `L`. -/
theorem card_fibreSystem (j : ℕ) :
    Fintype.card {u : FibreVar j → L // ∀ g ∈ fibreSystem k j, MvPolynomial.aeval u g = 0} = fibreCount L j := by
  classical
  rw [Fintype.card_congr (fibreSolEquiv L j), Fintype.card_sigma]
  unfold fibreCount
  rw [← Finset.sum_product' (f := fun A B => if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else aff L A B ^ j),
    Finset.univ_product_univ]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ab : L × L => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)]
  rw [Finset.sum_eq_zero (fun ab h => by simp [(mem_filter.1 h).2]), zero_add]
  rw [Finset.sum_subtype (univ.filter fun ab : L × L => ¬ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)
    (p := fun ab : L × L => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) (fun ab => by simp)]
  apply Fintype.sum_congr; intro ab
  rw [if_neg ab.2, Fintype.card_fun, Fintype.card_fin, aff, Fintype.card_subtype]

end RH.TraceCoeff
