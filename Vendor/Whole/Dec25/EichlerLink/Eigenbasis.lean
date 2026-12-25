import Vendor.Whole.Dec25.EichlerHurwitz.Hecke
import Theorems.Thm_RH_exists_joint_basis
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Eichler's link at level 2, C1: a joint eigenbasis of the Hecke operators on the binary forms of degree `n`

Part C1 of Eichler's link between the Hurwitz sums `B n m = ∑_{N x = m} ρ n x` and the Hecke eigenvalues of level 2.

**Used by name.** The tree's joint orthonormal eigenbasis of a commuting family of symmetric operators,
`RH.exists_joint_basis` (`Theorems/Thm_RH_exists_joint_basis.lean`, on Mathlib's
`LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute`). From Part A (`EichlerHurwitz/Hecke.lean`,
`UnitInvariants.lean`, `SymPower.lean`): `TU`, `T`, `P`, `B`, `heckeTr`, `invDim`, `isSymmetric_TU`, `commute_TU`,
`TU_mul`, `TU_mul_coprime`, `TU_prime_pow`, `TU_two_pow`, `trace_TU`, `T_one`, `T_mul_prime_odd`, `B_mul_P`, `P_mul_P`,
`heckeTr_one`, `mem_range_P_iff`, `gramSqrt_mul_inv`, `gramSqrtInv_mul`. Mathlib's `LinearMap.trace_eq_sum_inner`,
`Matrix.trace_toLin_eq`.

**Here**, for every `n`:
* `eigenbasis n`: an orthonormal basis of `ℂ^{n+1}` (the binary forms of degree `n` in the orthonormal basis of the Fock
  form) of joint eigenvectors of all the `TU n m`, `m : ℕ`; `eigenval n a m`, the eigenvalue of `TU n m` on the `a`-th
  vector (`TU_mulVec_evec`). In the original coordinates the vector is `fvec n a = √G⁻¹ · evec n a` with
  `T n m · fvec = eigenval · fvec` and `B n m · fvec = 24 eigenval · fvec` (`T_mulVec_fvec`, `B_mulVec_fvec`).
* The Hecke relations of the eigenvalues: `eigenval_mul_coprime`, `eigenval_prime_pow` (odd `p`),
  `eigenval_two_pow`, `eigenval_mul_prime_odd` (for every `m`).
* The projection: `eigenval n a 1 ∈ {0, 1}`; if it is `0`, every `eigenval n a m` is `0`
  (`eigenval_eq_zero_of_ne_one`: `T n m = T n m · P n`); it is `1` exactly when `fvec n a` lies in the range of `P n`,
  i.e. is fixed by the 24 units (`fvec_mem_range_P_iff`, `eigenval_one_eq_one_iff_units`).
* **`card_invariant`**: exactly `invDim n` of the basis vectors have `eigenval n a 1 = 1`.
* **`heckeTr_eq_sum_invariant`**: `heckeTr n m = 24 · ∑_{eigenval n a 1 = 1} eigenval n a m`, for every `m`.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerLink

open RH.EichlerHurwitz RH.DLadder.Four Matrix Finset

/-- `ℂ^{n+1}` with its standard inner product: the binary forms of degree `n` in the orthonormal basis of the Fock
form. -/
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The index type of the joint eigenbasis. -/
abbrev Idx (n : ℕ) := Fin (Module.finrank ℂ (V n))

/-- The Hecke operator `TU n m` as an operator on `V n`. -/
def heckeOp (n m : ℕ) : V n →ₗ[ℂ] V n := Matrix.toEuclideanLin (TU n m)

/-- **A joint orthonormal eigenbasis** of the commuting symmetric operators `TU n m`, `m : ℕ` (the tree's
`RH.exists_joint_basis`, with Part A's `isSymmetric_TU` and `commute_TU`). -/
theorem exists_eigenbasis (n : ℕ) :
    ∃ b : OrthonormalBasis (Idx n) ℂ (V n), ∀ a m, ∃ c : ℂ, heckeOp n m (b a) = c • b a :=
  RH.exists_joint_basis (heckeOp n) (isSymmetric_TU n) (fun a b _ => commute_TU n a b)

/-- The joint eigenbasis. -/
def eigenbasis (n : ℕ) : OrthonormalBasis (Idx n) ℂ (V n) := (exists_eigenbasis n).choose

/-- The eigenvalue of `TU n m` on the `a`-th vector of the joint eigenbasis. -/
def eigenval (n : ℕ) (a : Idx n) (m : ℕ) : ℂ := ((exists_eigenbasis n).choose_spec a m).choose

theorem heckeOp_eigenbasis (n : ℕ) (a : Idx n) (m : ℕ) :
    heckeOp n m (eigenbasis n a) = eigenval n a m • eigenbasis n a :=
  ((exists_eigenbasis n).choose_spec a m).choose_spec

/-- The `a`-th joint eigenvector as a vector of `ℂ^{n+1}`. -/
def evec (n : ℕ) (a : Idx n) : Fin (n + 1) → ℂ := WithLp.ofLp (eigenbasis n a)

/-- **`TU n m · w_a = λ_a(m) w_a`**, for every `m`. -/
theorem TU_mulVec_evec (n : ℕ) (a : Idx n) (m : ℕ) : TU n m *ᵥ evec n a = eigenval n a m • evec n a := by
  have h := congrArg WithLp.ofLp (heckeOp_eigenbasis n a m)
  rw [WithLp.ofLp_smul] at h
  exact h

theorem evec_ne_zero (n : ℕ) (a : Idx n) : evec n a ≠ 0 := by
  rw [evec, Ne, WithLp.ofLp_eq_zero]
  exact (eigenbasis n).orthonormal.ne_zero a

theorem eigenval_eq_of (n : ℕ) (a : Idx n) (m : ℕ) {c : ℂ} (h : TU n m *ᵥ evec n a = c • evec n a) :
    eigenval n a m = c :=
  smul_left_injective ℂ (evec_ne_zero n a) ((TU_mulVec_evec n a m).symm.trans h)

/-! ## The Hecke relations of the eigenvalues -/

/-- **Multiplicativity**: `λ(m m') = λ(m) λ(m')` for coprime `m, m'`. -/
theorem eigenval_mul_coprime (n : ℕ) (a : Idx n) {m m' : ℕ} (h : Nat.Coprime m m') :
    eigenval n a (m * m') = eigenval n a m * eigenval n a m' := by
  apply eigenval_eq_of
  rw [← TU_mul_coprime n h, ← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul, TU_mulVec_evec, smul_smul,
    mul_comm]

/-- **At an odd prime**: `λ(p^{k+2}) = λ(p) λ(p^{k+1}) − p^{n+1} λ(p^k)`. -/
theorem eigenval_prime_pow (n : ℕ) (a : Idx n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    eigenval n a (p ^ (k + 2)) =
      eigenval n a p * eigenval n a (p ^ (k + 1)) - (p : ℂ) ^ (n + 1) * eigenval n a (p ^ k) := by
  have h : TU n (p ^ (k + 2)) *ᵥ evec n a =
      (eigenval n a p * eigenval n a (p ^ (k + 1)) - (p : ℂ) ^ (n + 1) * eigenval n a (p ^ k)) • evec n a := by
    have e : TU n (p ^ (k + 2)) = TU n p * TU n (p ^ (k + 1)) - ((p : ℂ) ^ (n + 1)) • TU n (p ^ k) := by
      rw [TU_prime_pow n hp hp2 k]; abel
    rw [e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, TU_mulVec_evec, Matrix.mulVec_smul,
      TU_mulVec_evec, TU_mulVec_evec, smul_smul, smul_smul, sub_smul, mul_comm (eigenval n a (p ^ (k + 1)))]
  exact eigenval_eq_of n a _ h

/-- **At `2`**: `λ(2^{k+1}) = λ(2) λ(2^k)`. -/
theorem eigenval_two_pow (n : ℕ) (a : Idx n) (k : ℕ) :
    eigenval n a (2 ^ (k + 1)) = eigenval n a 2 * eigenval n a (2 ^ k) := by
  apply eigenval_eq_of
  rw [← TU_two_pow, ← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul, TU_mulVec_evec, smul_smul,
    mul_comm]

/-- `TU n m · TU n p = TU n (pm) + p^{n+1} TU n (m/p)` (the last term when `p ∣ m`), odd prime `p`, every `m`. -/
theorem TU_mul_prime_odd (n : ℕ) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    TU n m * TU n p = TU n (p * m) + if p ∣ m then ((p : ℂ) ^ (n + 1)) • TU n (m / p) else 0 := by
  rw [TU_mul, T_mul_prime_odd n hp hp2]
  split_ifs
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; rfl
  · rw [add_zero, add_zero]; rfl

/-- **The Hecke relation at an odd prime, for every `m`**: `λ(m) λ(p) = λ(pm) + p^{n+1} λ(m/p)` (the last term when
`p ∣ m`). -/
theorem eigenval_mul_prime_odd (n : ℕ) (a : Idx n) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    eigenval n a m * eigenval n a p =
      eigenval n a (p * m) + if p ∣ m then (p : ℂ) ^ (n + 1) * eigenval n a (m / p) else 0 := by
  have h := congrArg (· *ᵥ evec n a) (TU_mul_prime_odd n (m := m) hp hp2)
  rw [← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul, TU_mulVec_evec, smul_smul, Matrix.add_mulVec,
    TU_mulVec_evec] at h
  split_ifs at h ⊢
  · rw [Matrix.smul_mulVec, TU_mulVec_evec, smul_smul, ← add_smul] at h
    have := smul_left_injective ℂ (evec_ne_zero n a) h
    rw [← this, mul_comm]
  · rw [Matrix.zero_mulVec, add_zero] at h
    have := smul_left_injective ℂ (evec_ne_zero n a) h
    rw [add_zero, ← this, mul_comm]

/-! ## The projection onto the vectors fixed by the units -/

theorem T_mul_P (n m : ℕ) : T n m * P n = T n m := by
  rw [T, Matrix.smul_mul, B_mul_P]

/-- **`TU n m · TU n 1 = TU n m`**: `T n m = T n m · P n` in the orthonormal basis. -/
theorem TU_mul_TU_one (n m : ℕ) : TU n m * TU n 1 = TU n m := by
  rw [TU_mul, T_one, T_mul_P]; rfl

theorem eigenval_one_mul (n : ℕ) (a : Idx n) (m : ℕ) : eigenval n a 1 * eigenval n a m = eigenval n a m := by
  have h : TU n m *ᵥ evec n a = (eigenval n a 1 * eigenval n a m) • evec n a := by
    conv_lhs => rw [← TU_mul_TU_one n m]
    rw [← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul, TU_mulVec_evec, smul_smul]
  exact (eigenval_eq_of n a m h).symm

/-- **`λ(1) ∈ {0, 1}`**: `TU n 1` is an idempotent. -/
theorem eigenval_one_eq_zero_or_one (n : ℕ) (a : Idx n) : eigenval n a 1 = 0 ∨ eigenval n a 1 = 1 := by
  have h := eigenval_one_mul n a 1
  have h2 : eigenval n a 1 * (eigenval n a 1 - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp h2 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- **Off the invariants every eigenvalue vanishes**: if `λ(1) ≠ 1` then `λ(m) = 0` for every `m`. -/
theorem eigenval_eq_zero_of_ne_one (n : ℕ) (a : Idx n) (h : eigenval n a 1 ≠ 1) (m : ℕ) : eigenval n a m = 0 := by
  have h0 : eigenval n a 1 = 0 := (eigenval_one_eq_zero_or_one n a).resolve_right h
  have := eigenval_one_mul n a m
  rw [h0, zero_mul] at this
  exact this.symm

/-! ## The eigenvectors in the original coordinates -/

/-- The `a`-th joint eigenvector in the coordinates of `Sym^n`: `√G⁻¹ · w_a`. -/
def fvec (n : ℕ) (a : Idx n) : Fin (n + 1) → ℂ := gramSqrtInv n *ᵥ evec n a

/-- **`T n m · v_a = λ_a(m) v_a`**. -/
theorem T_mulVec_fvec (n : ℕ) (a : Idx n) (m : ℕ) : T n m *ᵥ fvec n a = eigenval n a m • fvec n a := by
  have e : T n m * gramSqrtInv n = gramSqrtInv n * TU n m := by
    rw [TU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gramSqrtInv_mul, Matrix.one_mul]
  rw [fvec, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul]

/-- **`B n m · v_a = 24 λ_a(m) v_a`**. -/
theorem B_mulVec_fvec (n : ℕ) (a : Idx n) (m : ℕ) : B n m *ᵥ fvec n a = (24 * eigenval n a m) • fvec n a := by
  have e : B n m = (24 : ℂ) • T n m := by rw [T, smul_smul]; norm_num
  rw [e, Matrix.smul_mulVec, T_mulVec_fvec, smul_smul]

theorem fvec_ne_zero (n : ℕ) (a : Idx n) : fvec n a ≠ 0 := by
  intro h
  apply evec_ne_zero n a
  have e : gramSqrt n *ᵥ fvec n a = evec n a := by
    rw [fvec, Matrix.mulVec_mulVec, gramSqrt_mul_inv, Matrix.one_mulVec]
  rw [← e, h, Matrix.mulVec_zero]

/-- **`λ_a(1) = 1` exactly when `v_a` lies in the range of the projection `P n`.** -/
theorem fvec_mem_range_P_iff (n : ℕ) (a : Idx n) :
    fvec n a ∈ LinearMap.range (Matrix.toLin' (P n)) ↔ eigenval n a 1 = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Matrix.toLin'_apply] at hx
    have h1 : P n *ᵥ fvec n a = fvec n a := by rw [← hx, Matrix.mulVec_mulVec, P_mul_P]
    have h2 := T_mulVec_fvec n a 1
    rw [T_one, h1] at h2
    have h3 : eigenval n a 1 • fvec n a = (1 : ℂ) • fvec n a := by rw [one_smul]; exact h2.symm
    exact smul_left_injective ℂ (fvec_ne_zero n a) h3
  · intro h
    refine ⟨fvec n a, ?_⟩
    rw [Matrix.toLin'_apply, ← T_one, T_mulVec_fvec, h, one_smul]

/-- **`λ_a(1) = 1` exactly when `v_a` is fixed by the 24 Hurwitz units** (Part A's `mem_range_P_iff`). -/
theorem eigenval_one_eq_one_iff_units (n : ℕ) (a : Idx n) :
    eigenval n a 1 = 1 ↔ ∀ u ∈ S 1, ρ n u *ᵥ fvec n a = fvec n a := by
  rw [← fvec_mem_range_P_iff, mem_range_P_iff]

/-! ## The trace -/

theorem trace_heckeOp (n m : ℕ) : LinearMap.trace ℂ (V n) (heckeOp n m) = (TU n m).trace :=
  Matrix.trace_toLin_eq (TU n m) (PiLp.basisFun 2 ℂ (Fin (n + 1)))

/-- **`tr TU n m = ∑_a λ_a(m)`**. -/
theorem trace_TU_eq_sum (n m : ℕ) : (TU n m).trace = ∑ a, eigenval n a m := by
  rw [← trace_heckeOp, LinearMap.trace_eq_sum_inner _ (eigenbasis n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [heckeOp_eigenbasis, inner_smul_right, (eigenbasis n).inner_eq_one, mul_one]

/-- **`heckeTr n m = 24 · ∑_a λ_a(m)`**, for every `m`. -/
theorem heckeTr_eq_sum (n m : ℕ) : (heckeTr n m : ℂ) = 24 * ∑ a, eigenval n a m := by
  rw [← trace_TU_eq_sum, trace_TU]; ring

/-- **Exactly `invDim n` of the joint eigenvectors lie in the range of the projection.** -/
theorem card_invariant (n : ℕ) : (univ.filter fun a : Idx n => eigenval n a 1 = 1).card = invDim n := by
  have h1 : ((univ.filter fun a : Idx n => eigenval n a 1 = 1).card : ℂ) = ∑ a, eigenval n a 1 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases eigenval_one_eq_zero_or_one n a with h | h <;> simp [h]
  have h2 : ∑ a, eigenval n a 1 = (invDim n : ℂ) := by
    rw [← trace_TU_eq_sum, trace_TU, heckeTr_one]; push_cast; ring
  exact_mod_cast h1.trans h2

/-- The non-invariant eigenvectors contribute nothing. -/
theorem sum_eigenval_eq_sum_invariant (n m : ℕ) :
    ∑ a, eigenval n a m = ∑ a ∈ univ.filter (fun a : Idx n => eigenval n a 1 = 1), eigenval n a m :=
  (Finset.sum_filter_of_ne fun a _ ha => by_contra fun h => ha (eigenval_eq_zero_of_ne_one n a h m)).symm

/-- **`heckeTr n m = 24 · ∑_{λ_a(1) = 1} λ_a(m)`**, for every `m`. -/
theorem heckeTr_eq_sum_invariant (n m : ℕ) :
    (heckeTr n m : ℂ) = 24 * ∑ a ∈ univ.filter (fun a : Idx n => eigenval n a 1 = 1), eigenval n a m := by
  rw [heckeTr_eq_sum, sum_eigenval_eq_sum_invariant]

end RH.EichlerLink

#print axioms RH.EichlerLink.exists_eigenbasis
#print axioms RH.EichlerLink.TU_mulVec_evec
#print axioms RH.EichlerLink.eigenval_mul_coprime
#print axioms RH.EichlerLink.eigenval_prime_pow
#print axioms RH.EichlerLink.eigenval_two_pow
#print axioms RH.EichlerLink.eigenval_mul_prime_odd
#print axioms RH.EichlerLink.eigenval_eq_zero_of_ne_one
#print axioms RH.EichlerLink.B_mulVec_fvec
#print axioms RH.EichlerLink.fvec_mem_range_P_iff
#print axioms RH.EichlerLink.eigenval_one_eq_one_iff_units
#print axioms RH.EichlerLink.card_invariant
#print axioms RH.EichlerLink.heckeTr_eq_sum_invariant
