import Mathlib

/-!
# A finite-order endomorphism is a rung of roots of unity

The common algebra of the two Artin joins (`ArtinSeedRung` on Alpöge's side, `ArtinSeedMight` on OpenAI's side).

An endomorphism `A` of a finite-dimensional complex space with `A ^ n = 1` (`n > 0`) has
`det (1 − z A) = ∏_{α} (1 − α z)` over the roots `α` of its characteristic polynomial, counted with multiplicity; there
are `dim` of them, each a root of unity of order dividing `n`, so of modulus `1` and phase a rational multiple of `2π`. A
`2 × 2` complex matrix of finite order has trace of modulus at most `2`.

Used by name (Mathlib): `LinearMap.eval_charpoly`, `LinearMap.charpoly_natDegree`, `IsAlgClosed.card_roots_eq_natDegree`,
`Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq`, `Module.End.hasEigenvalue_iff_isRoot_charpoly`,
`Complex.mem_rootsOfUnity`, `Complex.norm_eq_one_of_pow_eq_one`, `Matrix.trace_eq_sum_roots_charpoly`,
`Matrix.charpoly_toLin'`. New: the statements below.
-/

set_option autoImplicit false

namespace RH.InputJoins.ArtinSeed

open Polynomial Module Complex

private theorem prod_one_sub (s : Multiset ℂ) (z : ℂ) (hz : z ≠ 0) :
    (s.map fun α => 1 - α * z).prod = z ^ Multiset.card s * (s.map fun α => z⁻¹ - α).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have : 1 - a * z = z * (z⁻¹ - a) := by rw [mul_sub, mul_inv_cancel₀ hz]; ring
    rw [this]; ring

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The characteristic polynomial of an endomorphism of a finite-dimensional complex space has `dim` roots. -/
theorem card_roots_charpoly (A : Module.End ℂ W) :
    Multiset.card A.charpoly.roots = finrank ℂ W := by
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]

/-- **The Euler factor is the product over the roots.** `det (1 − z A) = ∏ (1 − α z)` over the roots of the
characteristic polynomial of `A`. -/
theorem det_one_sub_smul_eq_prod (A : Module.End ℂ W) (z : ℂ) :
    LinearMap.det (1 - z • A) = (A.charpoly.roots.map fun α => 1 - α * z).prod := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hc : (A.charpoly.roots.map fun a => X - C a).prod = A.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic (IsAlgClosed.card_roots_eq_natDegree)
  have h1 : (1 : Module.End ℂ W) - z • A = z • (algebraMap ℂ (Module.End ℂ W) z⁻¹ - A) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly, prod_one_sub _ _ hz, card_roots_charpoly]
  congr 1
  conv_lhs => rw [← hc]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp

/-- An eigenvalue of an endomorphism of order dividing `n` is an `n`-th root of unity. -/
theorem pow_eq_one_of_mem_roots {A : Module.End ℂ W} {n : ℕ} (hA : A ^ n = 1) {α : ℂ}
    (hα : α ∈ A.charpoly.roots) : α ^ n = 1 := by
  have hroot : A.charpoly.IsRoot α := (Polynomial.mem_roots A.charpoly_monic.ne_zero).1 hα
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A α).2 hroot).exists_hasEigenvector
  have hAv : A v = α • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hpow : ∀ k : ℕ, (A ^ k) v = α ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAv, smul_smul, ← pow_succ]
  have h := hpow n
  rw [hA, Module.End.one_apply] at h
  have h0 : (α ^ n - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  rcases smul_eq_zero.1 h0 with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' hv.2

/-- A root of unity is `exp (2π i a)` with `a` rational. -/
theorem exists_rat_phase {α : ℂ} {n : ℕ} (hn : 0 < n) (h : α ^ n = 1) :
    ∃ a : ℚ, α = exp (2 * Real.pi * I * (a : ℂ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h
  have hmem : Units.mk0 α hα0 ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity']
    exact h
  obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity n _).1 hmem
  refine ⟨(i : ℚ) / n, ?_⟩
  rw [← show ((Units.mk0 α hα0 : ℂˣ) : ℂ) = α from rfl, ← hi]
  push_cast
  ring_nf

/-- **A finite-order endomorphism is a rung of roots of unity.** If `A ^ n = 1` with `n > 0`, there is a multiset `s` of
`dim W` complex numbers, each with `α ^ n = 1`, of modulus `1`, and `exp (2π i a)` for a rational `a`, with
`det (1 − z A) = ∏_{α ∈ s} (1 − α z)` for every `z`. -/
theorem finiteOrder_rung (A : Module.End ℂ W) {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) :
    ∃ s : Multiset ℂ, Multiset.card s = finrank ℂ W ∧
      (∀ α ∈ s, α ^ n = 1 ∧ ‖α‖ = 1 ∧ ∃ a : ℚ, α = exp (2 * Real.pi * I * (a : ℂ))) ∧
      ∀ z : ℂ, LinearMap.det (1 - z • A) = (s.map fun α => 1 - α * z).prod := by
  refine ⟨A.charpoly.roots, card_roots_charpoly A, fun α hα => ?_, det_one_sub_smul_eq_prod A⟩
  have h := pow_eq_one_of_mem_roots hA hα
  exact ⟨h, Complex.norm_eq_one_of_pow_eq_one h hn.ne', exists_rat_phase hn h⟩

/-- **Ramanujan for a finite-order `2 × 2` matrix.** If `M ^ n = 1` with `n > 0`, then `‖tr M‖ ≤ 2`. -/
theorem norm_trace_le_two_of_pow_eq_one (M : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : 0 < n) (hM : M ^ n = 1) :
    ‖M.trace‖ ≤ 2 := by
  have hA : (Matrix.toLin' M) ^ n = 1 := by
    rw [← Matrix.toLin'_pow, hM, Matrix.toLin'_one]; rfl
  have hcard : Multiset.card M.charpoly.roots = 2 := by
    rw [← Matrix.charpoly_toLin', card_roots_charpoly]; simp
  rw [Matrix.trace_eq_sum_roots_charpoly]
  calc ‖M.charpoly.roots.sum‖ ≤ (M.charpoly.roots.map fun α => ‖α‖).sum := by
        simpa using norm_multiset_sum_le M.charpoly.roots
    _ = (M.charpoly.roots.map fun _ => (1 : ℝ)).sum := by
        congr 1
        apply Multiset.map_congr rfl
        intro α hα
        rw [← Matrix.charpoly_toLin'] at hα
        exact Complex.norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_roots hA hα) hn.ne'
    _ = 2 := by norm_num [hcard]

end RH.InputJoins.ArtinSeed

#print axioms RH.InputJoins.ArtinSeed.det_one_sub_smul_eq_prod
#print axioms RH.InputJoins.ArtinSeed.finiteOrder_rung
#print axioms RH.InputJoins.ArtinSeed.norm_trace_le_two_of_pow_eq_one
