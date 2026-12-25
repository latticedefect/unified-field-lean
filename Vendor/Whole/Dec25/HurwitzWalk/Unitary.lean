import Vendor.Whole.Dec25.EichlerLink.Link

/-!
# The Hurwitz walk, W1: each step is `√N` times a unitary, and Hecke's trivial bound from the quaternion side

The spectral reading of Eichler's link at the Hurwitz order (Lubotzky–Phillips–Sarnak at level 2), part 1.

**Used by name.** Part A (`Vendor/Whole/Dec25/EichlerHurwitz/`): `ρ`, `ρU`, `ρU_eq`, `ρU_mul`, `ρU_hstar`, `ρ_natCast`,
`gramSqrt_mul_inv`, `BU`, `TU_eq`, `isSymmetric_TU`, `heckeTr`; Part C (`Vendor/Whole/Dec25/EichlerLink/`): `V`, `Idx`,
`heckeOp`, `eigenbasis`, `eigenval`, `heckeOp_eigenbasis`, `eigenval_eq_zero_of_ne_one`, `card_invariant`,
`heckeTr_eq_sum_invariant`, `IsNormalizedEigenformWt`, `exists_eigenform`, and the proof pattern of
`eichler_link_all` (`Link.lean`); the Hurwitz order of `Vendor/Nov02/DLadderFour.lean`: `S`, `mem_S`, `nrm`, `hstar`,
`hstar_mul_self`, `card_S_prime'`. Mathlib's `Matrix.toEuclideanLin_conjTranspose_eq_adjoint`,
`LinearMap.adjoint_inner_left`, `norm_sum_le`, `norm_sub_sq`.

**Here (new), for every `n` and `m`, no hypothesis:**
* `ρU_conjTranspose_mul_self`: `ρU(x)ᴴ ρU(x) = N(x)ⁿ`; **`norm_ρU_apply`**: `‖ρU(x) v‖ = √N(x)ⁿ ‖v‖`. In the orthonormal
  basis of the Fock form each step of norm `m` is `m^{n/2}` times a unitary.
* `heckeOp_apply`: `TU n m = (1/24) ∑_{N x = m} ρU(x)`; **`norm_heckeOp_le`**: `‖TU n m v‖ ≤ (#S(m)/24) √mⁿ ‖v‖`.
* **`norm_eigenval_le`**: `‖λ_a(m)‖ ≤ (#S(m)/24) m^{n/2}`; **`norm_eigenval_prime_le`**: `‖λ_a(p)‖ ≤ (p + 1) p^{n/2}` at
  every odd prime. `eigenval_conj`, `eigenval_ofReal_re`: every eigenvalue is real.
* **`eichler_link_bounded`**: Eichler's link with, for each of its eigenforms, Hecke's trivial bound
  `‖a_g(m)‖ ≤ (#S(m)/24) m^{n/2}` for every `m` and `‖a_g(p)‖ ≤ (p + 1) p^{n/2}` at every odd prime: the trivial bound for
  Hecke eigenvalues of weight `n + 2` on `Γ₀(2)`, proved from the quaternions.
* `heckeTr_prime_le`: `|heckeTr n p| ≤ 24 · invDim n · (p + 1) p^{n/2}`.
* **The equality case** (`smul_of_norm_eigenval_eq`): if `‖λ_a(m)‖` reaches the bound then every step of norm `m` acts on
  the `a`-th eigenvector by one and the same scalar; conversely (`norm_eigenval_eq_of_smul`).

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Matrix Finset CongruenceSubgroup UpperHalfPlane
  ModularFormClass

/-! ## Each step is `√N` times a unitary -/

theorem ρU_natCast (n k : ℕ) : ρU n (k : ℌ) = ((k : ℂ) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rw [ρU_eq, ρ_natCast, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gramSqrt_mul_inv]

/-- **`ρU(x)ᴴ ρU(x) = N(x)ⁿ`.** -/
theorem ρU_conjTranspose_mul_self (n : ℕ) (x : ℌ) :
    (ρU n x)ᴴ * ρU n x = ((nrm x : ℂ) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rw [← ρU_hstar, ← ρU_mul, hstar_mul_self, ρU_natCast]

/-- The step `x` as an operator on `V n`. -/
abbrev step (n : ℕ) (x : ℌ) : V n →ₗ[ℂ] V n := Matrix.toEuclideanLin (ρU n x)

theorem inner_step_self (n : ℕ) (x : ℌ) (v : V n) :
    inner ℂ (step n x v) (step n x v) = ((nrm x : ℂ) ^ n) * inner ℂ v v := by
  have h := LinearMap.adjoint_inner_left (step n x) v (step n x v)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  rw [← h]
  have e : Matrix.toEuclideanLin (ρU n x)ᴴ (step n x v) = ((nrm x : ℂ) ^ n) • v := by
    rw [step, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      ρU_conjTranspose_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [e, inner_smul_left]
  congr 1
  simp

/-- **`‖ρU(x) v‖ = √N(x)ⁿ ‖v‖`**: the step `x` is `N(x)^{n/2}` times a unitary. -/
theorem norm_step (n : ℕ) (x : ℌ) (v : V n) : ‖step n x v‖ = Real.sqrt (nrm x) ^ n * ‖v‖ := by
  have h := inner_step_self n x v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖step n x v‖ ^ 2 : ℝ) : ℂ) = (((nrm x : ℝ) ^ n * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h
  have h2 : ‖step n x v‖ ^ 2 = (Real.sqrt (nrm x) ^ n * ‖v‖) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact Complex.ofReal_injective h'
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-! ## The Hecke operator is the average of the steps -/

/-- **`TU n m = (1/24) ∑_{N x = m} ρU(x)`** as operators on `V n`. -/
theorem heckeOp_apply (n m : ℕ) (v : V n) :
    heckeOp n m v = (1 / 24 : ℂ) • ∑ x ∈ S m, step n x v := by
  rw [heckeOp, TU_eq, BU, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]

theorem sum_norm_step (n m : ℕ) (v : V n) :
    ∑ x ∈ S m, ‖step n x v‖ = (S m).card * (Real.sqrt m ^ n * ‖v‖) := by
  rw [Finset.sum_congr rfl fun x hx => by rw [norm_step, mem_S.mp hx], Finset.sum_const, nsmul_eq_mul]

/-- **`‖TU n m v‖ ≤ (#S(m)/24) √mⁿ ‖v‖`.** -/
theorem norm_heckeOp_le (n m : ℕ) (v : V n) :
    ‖heckeOp n m v‖ ≤ ((S m).card : ℝ) / 24 * (Real.sqrt m ^ n * ‖v‖) := by
  rw [heckeOp_apply, norm_smul]
  have h := norm_sum_le (S m) (fun x => step n x v)
  rw [sum_norm_step] at h
  have h24 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
  rw [h24]
  calc 1 / 24 * ‖∑ x ∈ S m, step n x v‖ ≤ 1 / 24 * ((S m).card * (Real.sqrt m ^ n * ‖v‖)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

theorem norm_eigenval_eq (n : ℕ) (a : Idx n) (m : ℕ) : ‖eigenval n a m‖ = ‖heckeOp n m (eigenbasis n a)‖ := by
  rw [heckeOp_eigenbasis, norm_smul, (eigenbasis n).norm_eq_one, mul_one]

/-- **Hecke's trivial bound from the walk**: `‖λ_a(m)‖ ≤ (#S(m)/24) · √mⁿ`, for every `n`, `m`, `a`. -/
theorem norm_eigenval_le (n : ℕ) (a : Idx n) (m : ℕ) :
    ‖eigenval n a m‖ ≤ ((S m).card : ℝ) / 24 * Real.sqrt m ^ n := by
  have h := norm_heckeOp_le n m (eigenbasis n a)
  rwa [(eigenbasis n).norm_eq_one, mul_one, ← norm_eigenval_eq] at h

theorem sqrt_pow_eq_rpow (m n : ℕ) : Real.sqrt m ^ n = (m : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

/-- The same with `m^{n/2}` as a real power. -/
theorem norm_eigenval_le_rpow (n : ℕ) (a : Idx n) (m : ℕ) :
    ‖eigenval n a m‖ ≤ ((S m).card : ℝ) / 24 * (m : ℝ) ^ ((n : ℝ) / 2) := by
  rw [← sqrt_pow_eq_rpow]; exact norm_eigenval_le n a m

/-- **At an odd prime**: `‖λ_a(p)‖ ≤ (p + 1) p^{n/2}` (`#S(p) = 24(p + 1)`, `card_S_prime'`). -/
theorem norm_eigenval_prime_le (n : ℕ) (a : Idx n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ‖eigenval n a p‖ ≤ ((p : ℝ) + 1) * Real.sqrt p ^ n := by
  have h := norm_eigenval_le n a p
  rw [card_S_prime' hp hp2] at h
  push_cast at h
  linarith

/-! ## The eigenvalues are real -/

theorem eigenval_conj (n : ℕ) (a : Idx n) (m : ℕ) : starRingEnd ℂ (eigenval n a m) = eigenval n a m := by
  have h := isSymmetric_TU n m (eigenbasis n a) (eigenbasis n a)
  change inner ℂ (heckeOp n m (eigenbasis n a)) (eigenbasis n a) =
    inner ℂ (eigenbasis n a) (heckeOp n m (eigenbasis n a)) at h
  rw [heckeOp_eigenbasis, inner_smul_left, inner_smul_right, (eigenbasis n).inner_eq_one, mul_one, mul_one] at h
  exact h

/-- **Every eigenvalue is real.** -/
theorem eigenval_ofReal_re (n : ℕ) (a : Idx n) (m : ℕ) : ((eigenval n a m).re : ℂ) = eigenval n a m :=
  Complex.conj_eq_iff_re.mp (eigenval_conj n a m)

theorem norm_eigenval_eq_abs_re (n : ℕ) (a : Idx n) (m : ℕ) : ‖eigenval n a m‖ = |(eigenval n a m).re| := by
  conv_lhs => rw [← eigenval_ofReal_re]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-! ## Eichler's link with Hecke's trivial bound -/

/-- **Eichler's link, with Hecke's trivial bound for each eigenform.** For `n ≥ 1`: `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` on `Γ₀(2)`, each with `q^m` coefficient an eigenvalue `λ_a(m)` of the walk on an invariant
eigenvector, with `heckeTr n m = 24 ∑_i a_{g_i}(m)` for every `m`, `‖a_{g_i}(m)‖ ≤ (#S(m)/24) m^{n/2}` for every `m`,
and `‖a_{g_i}(p)‖ ≤ (p + 1) p^{n/2}` at every odd prime `p`. -/
theorem eichler_link_bounded (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      (∀ i, ∃ a : Idx n, eigenval n a 1 = 1 ∧ ∀ m : ℕ, (qExpansion 1 (g i)).coeff m = eigenval n a m) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      (∀ i (m : ℕ), ‖(qExpansion 1 (g i)).coeff m‖ ≤ ((S m).card : ℝ) / 24 * Real.sqrt m ^ n) ∧
      ∀ i (p : ℕ), p.Prime → p ≠ 2 → ‖(qExpansion 1 (g i)).coeff p‖ ≤ ((p : ℝ) + 1) * Real.sqrt p ^ n := by
  have hJ : Fintype.card {a : Idx n // eigenval n a 1 = 1} = invDim n := by
    rw [Fintype.card_subtype]
    convert card_invariant n
  let e : {a : Idx n // eigenval n a 1 = 1} ≃ Fin (invDim n) := Fintype.equivFinOfCardEq hJ
  have hex := fun a : {a : Idx n // eigenval n a 1 = 1} => exists_eigenform n hn a.1 a.2
  choose G hG1 hG2 _ using hex
  refine ⟨fun i => G (e.symm i), fun i => hG2 _, fun i => ⟨(e.symm i).1, (e.symm i).2, hG1 _⟩, fun m => ?_,
    fun i m => ?_, fun i p hp hp2 => ?_⟩
  · rw [heckeTr_eq_sum_invariant]
    congr 1
    simp only [hG1]
    rw [Equiv.sum_comp e.symm (fun a => eigenval n a.1 m)]
    exact Finset.sum_subtype _ (fun a => by simp) _
  · rw [hG1]; exact norm_eigenval_le n _ m
  · rw [hG1]; exact norm_eigenval_prime_le n _ hp hp2

/-- **The character sums, trivially**: `|heckeTr n p| ≤ 24 · invDim n · (p + 1) p^{n/2}` at every odd prime. -/
theorem heckeTr_prime_le (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |(heckeTr n p : ℝ)| ≤ 24 * invDim n * (((p : ℝ) + 1) * Real.sqrt p ^ n) := by
  have h := heckeTr_eq_sum_invariant n p
  have h2 : ‖(heckeTr n p : ℂ)‖ ≤ 24 * ((univ.filter fun a : Idx n => eigenval n a 1 = 1).card *
      (((p : ℝ) + 1) * Real.sqrt p ^ n)) := by
    rw [h, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => norm_eigenval_prime_le n a hp hp2
  rw [card_invariant] at h2
  have e : ‖(heckeTr n p : ℂ)‖ = |(heckeTr n p : ℝ)| := by
    rw [show ((heckeTr n p : ℤ) : ℂ) = (((heckeTr n p : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  rw [e] at h2
  linarith

/-! ## The equality case -/

/-- **If a step of norm `m` acts on `v` by the same scalar `c` for every `x ∈ S m`, then the Hecke operator acts by
`#S(m) c / 24`.** -/
theorem heckeOp_of_smul (n m : ℕ) (v : V n) (c : ℂ) (h : ∀ x ∈ S m, step n x v = c • v) :
    heckeOp n m v = (((S m).card : ℂ) * c / 24) • v := by
  rw [heckeOp_apply, Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1; ring

/-- **The converse of the equality case**: if every step of norm `m ≥ 1` acts on the `a`-th eigenvector by one scalar,
then `‖λ_a(m)‖` reaches Hecke's trivial bound. -/
theorem norm_eigenval_eq_of_smul (n : ℕ) (a : Idx n) (m : ℕ) (hS : (S m).Nonempty) (c : ℂ)
    (h : ∀ x ∈ S m, step n x (eigenbasis n a) = c • eigenbasis n a) :
    ‖eigenval n a m‖ = ((S m).card : ℝ) / 24 * Real.sqrt m ^ n := by
  obtain ⟨x, hx⟩ := hS
  have hc : ‖c‖ = Real.sqrt m ^ n := by
    have := norm_step n x (eigenbasis n a)
    rw [h x hx, norm_smul, (eigenbasis n).norm_eq_one, mul_one, mul_one, mem_S.mp hx] at this
    exact this
  rw [norm_eigenval_eq, heckeOp_of_smul n m _ c h, norm_smul, (eigenbasis n).norm_eq_one, mul_one, norm_div,
    norm_mul, hc, Complex.norm_natCast, show ‖(24 : ℂ)‖ = 24 by norm_num]
  ring

/-- **The equality case**: if `‖λ_a(m)‖ = (#S(m)/24) √mⁿ`, then every step of norm `m` acts on the `a`-th eigenvector
by the one scalar `24 λ_a(m)/#S(m)`: `‖∑ w_x‖ = ∑ ‖w_x‖` with all `‖w_x‖` equal forces all `w_x` equal
(`∑ ‖w_x − w̄‖² = ∑ ‖w_x‖² − N ‖w̄‖² = 0`). -/
theorem smul_of_norm_eigenval_eq (n : ℕ) (a : Idx n) (m : ℕ) (hS : (S m).Nonempty)
    (h : ‖eigenval n a m‖ = ((S m).card : ℝ) / 24 * Real.sqrt m ^ n) :
    ∀ x ∈ S m, step n x (eigenbasis n a) = (24 * eigenval n a m / (S m).card) • eigenbasis n a := by
  set e := eigenbasis n a
  set N : ℕ := (S m).card with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hS.card_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set u : V n := (24 * eigenval n a m / N) • e with hu
  have hsum : ∑ x ∈ S m, step n x e = (N : ℂ) • u := by
    have h1 := heckeOp_apply n m e
    rw [heckeOp_eigenbasis] at h1
    have h2 : ∑ x ∈ S m, step n x e = (24 : ℂ) • (eigenval n a m • e) := by
      rw [h1, smul_smul]; norm_num
    rw [h2, hu, smul_smul, smul_smul]
    congr 1
    field_simp
  have hnu : ‖u‖ = Real.sqrt m ^ n := by
    rw [hu, norm_smul, (eigenbasis n).norm_eq_one, mul_one, norm_div, norm_mul, h, Complex.norm_natCast,
      show ‖(24 : ℂ)‖ = 24 by norm_num]
    field_simp
  have hvar : ∑ x ∈ S m, ‖step n x e - u‖ ^ 2 = 0 := by
    simp_rw [@norm_sub_sq ℂ]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, ← sum_inner, hsum,
      inner_smul_left, inner_self_eq_norm_sq_to_K, Finset.sum_congr rfl fun x hx => by rw [norm_step, mem_S.mp hx],
      Finset.sum_const, Finset.sum_const, (eigenbasis n).norm_eq_one, hnu]
    simp only [nsmul_eq_mul, ← hN, RCLike.re_to_complex, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    norm_num [Complex.mul_re, pow_two] <;>
      simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  intro x hx
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖step n y e - u‖)).mp hvar x hx
  have := pow_eq_zero_iff two_ne_zero |>.mp h0
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.ρU_conjTranspose_mul_self
#print axioms RH.HurwitzWalk.norm_step
#print axioms RH.HurwitzWalk.heckeOp_apply
#print axioms RH.HurwitzWalk.norm_heckeOp_le
#print axioms RH.HurwitzWalk.norm_eigenval_le
#print axioms RH.HurwitzWalk.norm_eigenval_le_rpow
#print axioms RH.HurwitzWalk.norm_eigenval_prime_le
#print axioms RH.HurwitzWalk.eigenval_ofReal_re
#print axioms RH.HurwitzWalk.eichler_link_bounded
#print axioms RH.HurwitzWalk.heckeTr_prime_le
#print axioms RH.HurwitzWalk.norm_eigenval_eq_of_smul
#print axioms RH.HurwitzWalk.smul_of_norm_eigenval_eq
