import Vendor.Whole.Dec25.HurwitzWalk.Unitary
import Vendor.Whole.Dec25.EichlerLink.Check

/-!
# The Hurwitz walk, W2: Ramanujan at level 2 as a statement about the walk (Lubotzky–Phillips–Sarnak)

**Used by name.** `Unitary.lean`: `step`, `heckeOp_apply`, `norm_eigenval_eq`, `sqrt_pow_eq_rpow`,
`norm_eigenval_prime_le`. Part C (`Vendor/Whole/Dec25/EichlerLink/`): `eigenbasis`, `eigenval`, `heckeOp_eigenbasis`,
`eigenval_eq_zero_of_ne_one`, `card_invariant`, `heckeTr_eq_sum_invariant`, `exists_eigenform`, `IsNormalizedEigenformWt`,
`heckeTr_six_three`, `heckeTr_eq_box` (`Check.lean`). Part A: `isSymmetric_TU`, `invDim`, `invDim_checks`,
`invDim_eq_zero_iff`. `card_S_prime'` (`Vendor/Nov02/DLadderFour.lean`). Mathlib's
`OrthonormalBasis.sum_sq_norm_inner_right` (Parseval).

**Here (new).**
* `RamanujanAtTwo n p`: every invariant eigenvalue has `‖λ_a(p)‖ ≤ 2 p^{(n+1)/2}`.
* **`ramanujanAtTwo_iff_coeff`** (i): it holds exactly when every eigenform of weight `n + 2` and level 2 that
  `exists_eigenform` gives has `‖a(p)‖ ≤ 2 p^{(n+1)/2}`; **`eichler_link_ramanujan`**: Eichler's link with, at every `p`,
  `RamanujanAtTwo n p ⇔` the bound for each of the link's `invDim n` eigenforms.
* **`ramanujanAtTwo_iff_op`** (ii): it holds exactly when `‖TU n p v‖ ≤ 2 p^{(n+1)/2} ‖v‖` on the unit-invariant vectors
  (`TU n 1 v = v`); `norm_heckeOp_le_of_ramanujan`: then on every vector.
* **`ramanujanAtTwo_iff_walk`** (iii): at an odd prime, it holds exactly when the normalized walk
  `W = (1/#S(p)) ∑_{x ∈ S p} ρU(x)/p^{n/2}` has norm at most `2√p/(p + 1)` on the invariants.
* **`heckeTr_le_of_ramanujan`**: under it `|heckeTr n p| ≤ 48 · invDim n · p^{(n+1)/2}`.
* What holds with no hypothesis: `ramanujanAtTwo_of_invDim_eq_zero` (vacuous: `n` odd or `n ∈ {2, 4, 10}`, no invariant
  eigenvector), and **`ramanujanAtTwo_six_three`, `ramanujanAtTwo_eight_three`, `ramanujanAtTwo_fourteen_three`**:
  the single invariant eigenvalue at `p = 3` is `12`, `−156`, `6252` (the newforms `2.8.a.a`, `2.10.a.a`, `2.16.a.a`),
  each within `2·3^{(n+1)/2}`, by the kernel on the 96 Hurwitz quaternions of norm 3.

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

/-- **Ramanujan at level 2 for the walk** at spin `n/2` and norm `p`: every eigenvalue of `TU n p` on an invariant
joint eigenvector has `‖λ_a(p)‖ ≤ 2 p^{(n+1)/2}`. -/
def RamanujanAtTwo (n p : ℕ) : Prop :=
  ∀ a : Idx n, eigenval n a 1 = 1 → ‖eigenval n a p‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2)

theorem rpow_eq_sqrt_pow (n p : ℕ) : (p : ℝ) ^ (((n : ℝ) + 1) / 2) = Real.sqrt p ^ (n + 1) := by
  rw [sqrt_pow_eq_rpow]; push_cast; rfl

theorem bound_nonneg (n p : ℕ) : 0 ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by positivity

/-- **The bound on non-invariant eigenvectors is free**: there every eigenvalue is `0`. -/
theorem norm_eigenval_le_of_ramanujan {n p : ℕ} (h : RamanujanAtTwo n p) (a : Idx n) :
    ‖eigenval n a p‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  by_cases h1 : eigenval n a 1 = 1
  · exact h a h1
  · rw [eigenval_eq_zero_of_ne_one n a h1, norm_zero]; exact bound_nonneg n p

/-! ## (i) The eigenforms -/

/-- **(i) Ramanujan for the walk is Ramanujan for the eigenforms**: for `n ≥ 1`, `RamanujanAtTwo n p` holds exactly when
every cusp form of weight `n + 2` on `Γ₀(2)` whose coefficients are the eigenvalues on an invariant eigenvector (the
normalized eigenforms of `exists_eigenform`) has `‖a(p)‖ ≤ 2 p^{(n+1)/2}`. -/
theorem ramanujanAtTwo_iff_coeff {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 → ∀ g : CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) →
        ‖(qExpansion 1 g).coeff p‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  constructor
  · intro h a h1 g hg
    rw [hg]; exact h a h1
  · intro h a h1
    obtain ⟨g, hg, -⟩ := exists_eigenform n hn a h1
    have := h a h1 g hg
    rwa [hg] at this

/-- **Eichler's link, with Ramanujan read on both sides**: for `n ≥ 1`, `invDim n` normalized Hecke eigenforms `g_i` of
weight `n + 2` on `Γ₀(2)` with `heckeTr n m = 24 ∑_i a_{g_i}(m)` for every `m`, such that at every `p`,
`RamanujanAtTwo n p` holds exactly when every `g_i` has `‖a_{g_i}(p)‖ ≤ 2 p^{(n+1)/2}`. -/
theorem eichler_link_ramanujan (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ p : ℕ, RamanujanAtTwo n p ↔
        ∀ i, ‖(qExpansion 1 (g i)).coeff p‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hJ : Fintype.card {a : Idx n // eigenval n a 1 = 1} = invDim n := by
    rw [Fintype.card_subtype]
    convert card_invariant n
  let e : {a : Idx n // eigenval n a 1 = 1} ≃ Fin (invDim n) := Fintype.equivFinOfCardEq hJ
  have hex := fun a : {a : Idx n // eigenval n a 1 = 1} => exists_eigenform n hn a.1 a.2
  choose G hG1 hG2 _ using hex
  refine ⟨fun i => G (e.symm i), fun i => hG2 _, fun m => ?_, fun p => ⟨fun h i => ?_, fun h a h1 => ?_⟩⟩
  · rw [heckeTr_eq_sum_invariant]
    congr 1
    simp only [hG1]
    rw [Equiv.sum_comp e.symm (fun a => eigenval n a.1 m)]
    exact Finset.sum_subtype _ (fun a => by simp) _
  · rw [hG1]; exact h _ (e.symm i).2
  · have := h (e ⟨a, h1⟩)
    simp only [Equiv.symm_apply_apply, hG1] at this
    exact this

/-! ## (ii) The operator on the invariants -/

/-- **Under Ramanujan the Hecke operator has norm at most `2 p^{(n+1)/2}` on every vector** (Parseval in the joint
eigenbasis; off the invariants every eigenvalue is `0`). -/
theorem norm_heckeOp_le_of_ramanujan {n p : ℕ} (h : RamanujanAtTwo n p) (v : V n) :
    ‖heckeOp n p v‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) * ‖v‖ := by
  set R := 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2)
  have hR : 0 ≤ R := bound_nonneg n p
  have hcoef : ∀ a, ‖inner ℂ (eigenbasis n a) (heckeOp n p v)‖ ≤ R * ‖inner ℂ (eigenbasis n a) v‖ := by
    intro a
    have hs := isSymmetric_TU n p (eigenbasis n a) v
    change inner ℂ (heckeOp n p (eigenbasis n a)) v = inner ℂ (eigenbasis n a) (heckeOp n p v) at hs
    rw [← hs, heckeOp_eigenbasis, inner_smul_left, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (norm_eigenval_le_of_ramanujan h a) (norm_nonneg _)
  have hsq : ‖heckeOp n p v‖ ^ 2 ≤ (R * ‖v‖) ^ 2 := by
    rw [← (eigenbasis n).sum_sq_norm_inner_right, mul_pow, ← (eigenbasis n).sum_sq_norm_inner_right,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoef a) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **(ii) Ramanujan for the walk is the operator bound on the invariants**: `RamanujanAtTwo n p` holds exactly when
`‖TU n p v‖ ≤ 2 p^{(n+1)/2} ‖v‖` for every `v` fixed by the projection `TU n 1` on the unit-invariant forms. -/
theorem ramanujanAtTwo_iff_op (n p : ℕ) :
    RamanujanAtTwo n p ↔
      ∀ v : V n, heckeOp n 1 v = v → ‖heckeOp n p v‖ ≤ 2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2) * ‖v‖ := by
  constructor
  · intro h v _
    exact norm_heckeOp_le_of_ramanujan h v
  · intro h a h1
    have hv : heckeOp n 1 (eigenbasis n a) = eigenbasis n a := by rw [heckeOp_eigenbasis, h1, one_smul]
    have := h _ hv
    rwa [(eigenbasis n).norm_eq_one, mul_one, ← norm_eigenval_eq] at this

/-! ## (iii) The normalized walk -/

/-- **The normalized walk** at spin `n/2` and norm `p`: `W = (1/#S(p)) ∑_{x ∈ S p} ρU(x)/p^{n/2}`, the average over the
Hurwitz quaternions of norm `p` of the unit quaternions `x/√p` acting on the binary forms of degree `n`. -/
def walk (n p : ℕ) : V n →ₗ[ℂ] V n :=
  (((S p).card : ℂ) * ((Real.sqrt p ^ n : ℝ) : ℂ))⁻¹ • ∑ x ∈ S p, step n x

theorem walk_apply (n p : ℕ) (v : V n) :
    walk n p v = (((S p).card : ℂ) * ((Real.sqrt p ^ n : ℝ) : ℂ))⁻¹ • ∑ x ∈ S p, step n x v := by
  rw [walk, LinearMap.smul_apply, LinearMap.sum_apply]

/-- `W = TU n p / ((p + 1) p^{n/2})` at an odd prime. -/
theorem norm_walk_apply {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : V n) :
    ‖walk n p v‖ = ‖heckeOp n p v‖ / (((p : ℝ) + 1) * Real.sqrt p ^ n) := by
  have hs : 0 < Real.sqrt p ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  have e : ∑ x ∈ S p, step n x v = (24 : ℂ) • heckeOp n p v := by
    rw [heckeOp_apply, smul_smul]; norm_num
  rw [walk_apply, e, smul_smul, norm_smul, card_S_prime' hp hp2, norm_mul, norm_inv, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le, show ‖(24 : ℂ)‖ = 24 by norm_num]
  push_cast
  rw [show ‖(24 * ((p : ℂ) + 1))‖ = 24 * ((p : ℝ) + 1) by
    rw [norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num, show (p : ℂ) + 1 = ((p + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]; push_cast; rfl]
  field_simp

/-- **(iii) Ramanujan for the walk is the spectral gap of the normalized walk**: at an odd prime, `RamanujanAtTwo n p`
holds exactly when `‖W v‖ ≤ (2√p/(p + 1)) ‖v‖` for every unit-invariant `v`. -/
theorem ramanujanAtTwo_iff_walk (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p ↔
      ∀ v : V n, heckeOp n 1 v = v → ‖walk n p v‖ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖v‖ := by
  have hs : 0 < Real.sqrt p ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [ramanujanAtTwo_iff_op]
  refine forall₂_congr fun v _ => ?_
  rw [norm_walk_apply hp hp2, div_le_iff₀ (mul_pos hp1 hs), rpow_eq_sqrt_pow, pow_succ]
  constructor <;> intro h
  · calc ‖heckeOp n p v‖ ≤ 2 * (Real.sqrt p ^ n * Real.sqrt p) * ‖v‖ := h
      _ = 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖v‖ * (((p : ℝ) + 1) * Real.sqrt p ^ n) := by field_simp
  · calc ‖heckeOp n p v‖ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖v‖ * (((p : ℝ) + 1) * Real.sqrt p ^ n) := h
      _ = 2 * (Real.sqrt p ^ n * Real.sqrt p) * ‖v‖ := by field_simp

/-! ## The character sums -/

/-- **The character sums under Ramanujan**: `|heckeTr n p| ≤ 48 · invDim n · p^{(n+1)/2}`. -/
theorem heckeTr_le_of_ramanujan {n p : ℕ} (h : RamanujanAtTwo n p) :
    |(heckeTr n p : ℝ)| ≤ 48 * invDim n * (p : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have h2 : ‖(heckeTr n p : ℂ)‖ ≤ 24 * ((univ.filter fun a : Idx n => eigenval n a 1 = 1).card *
      (2 * (p : ℝ) ^ (((n : ℝ) + 1) / 2))) := by
    rw [heckeTr_eq_sum_invariant, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha => h a (Finset.mem_filter.mp ha).2
  rw [card_invariant] at h2
  have e : ‖(heckeTr n p : ℂ)‖ = |(heckeTr n p : ℝ)| := by
    rw [show ((heckeTr n p : ℤ) : ℂ) = (((heckeTr n p : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  rw [e] at h2
  linarith

/-! ## What holds with no hypothesis -/

/-- **Vacuous cases**: when the units fix no form (`n` odd or `n ∈ {2, 4, 10}`) there is no invariant eigenvector and
`RamanujanAtTwo n p` holds for every `p`, with nothing in it. -/
theorem ramanujanAtTwo_of_invDim_eq_zero {n : ℕ} (h : invDim n = 0) (p : ℕ) : RamanujanAtTwo n p := by
  intro a h1
  have hc := card_invariant n
  rw [h, Finset.card_eq_zero] at hc
  have : a ∈ (univ.filter fun a : Idx n => eigenval n a 1 = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩
  rw [hc] at this
  exact absurd this (Finset.notMem_empty a)

/-- When the units fix exactly one form, the invariant eigenvalue is `heckeTr n m / 24`. -/
theorem eigenval_of_invDim_eq_one {n : ℕ} (h : invDim n = 1) (a : Idx n) (h1 : eigenval n a 1 = 1) (m : ℕ) :
    eigenval n a m = (heckeTr n m : ℂ) / 24 := by
  have hc := card_invariant n
  rw [h, Finset.card_eq_one] at hc
  obtain ⟨b, hb⟩ := hc
  have ha : a ∈ (univ.filter fun a : Idx n => eigenval n a 1 = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩
  rw [hb, Finset.mem_singleton] at ha
  have ht := heckeTr_eq_sum_invariant n m
  rw [hb, Finset.sum_singleton, ← ha] at ht
  rw [ht]; ring

theorem heckeTr_eight_three : heckeTr 8 3 = 24 * (-156) := by
  rw [heckeTr_eq_box 8 3 3 (by norm_num) (by norm_num)]
  decide +kernel

theorem heckeTr_fourteen_three : heckeTr 14 3 = 24 * 6252 := by
  rw [heckeTr_eq_box 14 3 3 (by norm_num) (by norm_num)]
  decide +kernel

theorem ramanujanAtTwo_of_one {n p : ℕ} (h : invDim n = 1) (c : ℤ) (hc : heckeTr n p = 24 * c)
    (hb : |(c : ℝ)| ≤ 2 * Real.sqrt p ^ (n + 1)) : RamanujanAtTwo n p := by
  intro a h1
  rw [eigenval_of_invDim_eq_one h a h1, hc, rpow_eq_sqrt_pow]
  rw [show ((24 * c : ℤ) : ℂ) / 24 = ((c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  exact hb

theorem sqrt_three_ge : (3 : ℝ) / 2 ≤ Real.sqrt ((3 : ℕ) : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem sqrt_three_pow_odd (k : ℕ) :
    Real.sqrt ((3 : ℕ) : ℝ) ^ (2 * k + 1) = 3 ^ k * Real.sqrt ((3 : ℕ) : ℝ) := by
  rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num

/-- **Ramanujan at `p = 3`, spin 3** (weight 8, `2.8.a.a`): the invariant eigenvalue is `12`, and `12 ≤ 2·3^{7/2}`. -/
theorem ramanujanAtTwo_six_three : RamanujanAtTwo 6 3 := by
  refine ramanujanAtTwo_of_one invDim_checks.1 12 (by rw [heckeTr_six_three]; norm_num) ?_
  rw [show 6 + 1 = 2 * 3 + 1 by norm_num, sqrt_three_pow_odd]
  have := sqrt_three_ge
  push_cast
  rw [abs_of_nonneg (by norm_num)]
  nlinarith

/-- **Ramanujan at `p = 3`, spin 4** (weight 10, `2.10.a.a`): the invariant eigenvalue is `−156 `, within `2·3^{9/2}`. -/
theorem ramanujanAtTwo_eight_three : RamanujanAtTwo 8 3 := by
  refine ramanujanAtTwo_of_one invDim_checks.2.1 (-156) heckeTr_eight_three ?_
  rw [show 8 + 1 = 2 * 4 + 1 by norm_num, sqrt_three_pow_odd]
  have := sqrt_three_ge
  push_cast
  rw [abs_of_neg (by norm_num)]
  nlinarith

/-- **Ramanujan at `p = 3`, spin 7** (weight 16, `2.16.a.a`): the invariant eigenvalue is `6252`, within `2·3^{15/2}`. -/
theorem ramanujanAtTwo_fourteen_three : RamanujanAtTwo 14 3 := by
  refine ramanujanAtTwo_of_one invDim_checks.2.2.2.2.1 6252 heckeTr_fourteen_three ?_
  rw [show 14 + 1 = 2 * 7 + 1 by norm_num, sqrt_three_pow_odd]
  have := sqrt_three_ge
  push_cast
  rw [abs_of_nonneg (by norm_num)]
  nlinarith

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_coeff
#print axioms RH.HurwitzWalk.eichler_link_ramanujan
#print axioms RH.HurwitzWalk.norm_heckeOp_le_of_ramanujan
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_op
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_walk
#print axioms RH.HurwitzWalk.heckeTr_le_of_ramanujan
#print axioms RH.HurwitzWalk.ramanujanAtTwo_of_invDim_eq_zero
#print axioms RH.HurwitzWalk.eigenval_of_invDim_eq_one
#print axioms RH.HurwitzWalk.ramanujanAtTwo_six_three
#print axioms RH.HurwitzWalk.ramanujanAtTwo_eight_three
#print axioms RH.HurwitzWalk.ramanujanAtTwo_fourteen_three
