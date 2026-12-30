import Vendor.Nov15.WilsonCycles
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops
import Vendor.Dec13.Rank16Reduction

/-!
# The closed rounds of one step: Feynman's paths, Hecke's operators, Ihara's weights and Wilson's loops are one determinant

Tom, 2026-12-30: "the scattering and the feynman", "the qunatum mechanics the harnomics and the wilons vaccum coorrections",
"get it into lean and see how it connects".

A step on a network is a matrix `B` with the rule `ψₖ₊₁ = B ψₖ − q ψₖ₋₁` (Hecke's recursion, the step of a `(q + 1)`-regular
tree read on the network). Its **transfer** `T = [[B, −q], [1, 0]]` carries `(ψₖ, ψₖ₋₁)` to `(ψₖ₊₁, ψₖ)`.

* **`det_one_sub_transfer`**: `det(1 − uT) = det((1 + qu²) − uB)`. The right side is the closed network's determinant `N(u)` of
  `Echo.lean` (`RH.OpenEnd.open_closed`, `closed_mirror`, `echo_ihara`): the echo of an opened network is fixed by it.
* **`transfer_pow`**: `T^{k+2} = [[P_{k+2}, −q P_{k+1}], [P_{k+1}, −q P_k]]`, with `P_k = RH.GapSurvival.heckeMat q B k` the Hecke
  operator at `q^k` built from `B`. So **`trace_transfer_pow`**: `Tr T^{k+2} = Tr P_{k+2} − q Tr P_k`, the matrix form of Ihara's
  cycle weight `p_{m+2} = a_{m+2} − q a_m` (`RH.BrandtLoops.ihPow_eq_hecke`).
* **`trace_transfer_diagonal`**: for a step that is diagonal in its modes `λᵢ`, `Tr T^m = Σᵢ ihPow q λᵢ m`: the closed rounds of
  the transfer are Ihara's cycle weights summed over the modes (`RH.BrandtLoops.ihPow`, which are `2 q^{m/2} cos mθ` on a
  Ramanujan mode, `ihPow_cos`). On a mode `P_k` acts by the spin-`k/2` character (`RH.BrandtLoops.heckeMat_mulVec_eigen`,
  `heckeSeq_satake`): the harmonics.
* `rounds_are_paths`: `Tr T^{k+1}` is the sum over closed chains of `k + 1` steps of the product of the entries: Feynman's sum over
  closed paths (`RH.IharaKM.trace_pow_succ_vendored`). `eval_charpolyRev_transfer`, `closed_newton`: the coefficients of
  `det(1 − uT)` are fixed by those traces (Newton, `RH.IharaKM.charpolyRev_newton_vendored`).
* **`wilson_transfer`**: on a `(q + 1)`-regular graph with links `X`, `(1 − u²)^{KV} det(1 − uW) = (1 − u²)^{KE} det(1 − uT)` with
  `B` the twisted adjacency matrix: the transfer's determinant is the generating function of Wilson's loops
  (`RH.IharaKM.extended_ihara_regular_vendored`; the loops are `RH.IharaKM.trace_W_pow_vendored`).
* **`km_transfer`**: and it is the Kazakov–Migdal determinant, Wilson's vacuum factor, `det(M − uA_U) = det(1 − uT)`
  (`RH.IharaKM.gKM_det_eq_ihara_vendored`).
* `closed_rounds`: these together.

**What it teaches.** One determinant, `det(1 − uT)`, read five ways: as the sum over closed paths (Feynman), through Newton's
identities; as the generating function of Wilson's loops; as the Kazakov–Migdal vacuum determinant; as the product of Ihara's
cycle weights over the modes, which are the Hecke operators' characters (the harmonics); and, in `Echo.lean`, as the determinant
whose values at the two mirror points `u` and `1/(qu)` give the echo of the network opened at one cell. The scattering and the sum
over paths are the same object.

**Triviality check.** `det_one_sub_transfer` is the Schur complement; `transfer_pow` is an induction on block matrices; the
joins are rewrites with the tree's theorems. The transfer of Hecke's recursion is the matrix `[[λ, −q], [1, 0]]` of
`RH.WilsonPencil` on one mode; here it is the same matrix for the whole network.

What is not here: a graph for the Brandt network at 167 (its loops at the cells with extra automorphisms are half-edges, which
`RH.IharaKM.Graph` does not model); there the closed determinant is used directly (`At167.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd

open Matrix RH.GapSurvival

section Transfer

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The transfer of one step**: `T = [[B, −q], [1, 0]]`, which carries `(ψₖ, ψₖ₋₁)` to `(ψₖ₊₁, ψₖ)` for `ψₖ₊₁ = B ψₖ − q ψₖ₋₁`. -/
def transfer (q : R) (B : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks B (-(q • 1)) 1 0

/-- **The closed network's determinant is the transfer's**: `det(1 − uT) = det((1 + qu²) − uB)`. -/
theorem det_one_sub_transfer (q u : R) (B : Matrix ι ι R) :
    (1 - u • transfer q B).det = ((1 + q * u ^ 2) • (1 : Matrix ι ι R) - u • B).det := by
  have e : 1 - u • transfer q B =
      fromBlocks (1 - u • B) ((q * u) • (1 : Matrix ι ι R)) (-(u • (1 : Matrix ι ι R))) 1 := by
    rw [transfer, fromBlocks_smul, ← fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> ring
  rw [e, det_fromBlocks_one₂₂]
  congr 1
  rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul]
  module

theorem heckeMat_add_two (q : R) (B : Matrix ι ι R) (k : ℕ) :
    heckeMat q B (k + 2) = B * heckeMat q B (k + 1) - q • heckeMat q B k := rfl

/-- **The powers of the transfer are the Hecke operators**:
`T^{k+2} = [[P_{k+2}, −q P_{k+1}], [P_{k+1}, −q P_k]]`, `P_k = heckeMat q B k`. -/
theorem transfer_pow (q : R) (B : Matrix ι ι R) (k : ℕ) :
    transfer q B ^ (k + 2) = fromBlocks (heckeMat q B (k + 2)) (-(q • heckeMat q B (k + 1)))
      (heckeMat q B (k + 1)) (-(q • heckeMat q B k)) := by
  induction k with
  | zero =>
    rw [pow_two, transfer, fromBlocks_multiply, heckeMat_add_two]
    show fromBlocks _ _ _ _ = fromBlocks (B * B - q • 1) (-(q • B)) B (-(q • (1 : Matrix ι ι R)))
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_eq_add_neg]
  | succ k ih =>
    rw [pow_succ', ih, transfer, fromBlocks_multiply, heckeMat_add_two q B (k + 1), heckeMat_add_two q B k]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_neg, Matrix.mul_sub, smul_sub]
    congr 1 <;> module

/-- **Ihara's cycle weights, on the whole network**: `Tr T^{k+2} = Tr P_{k+2} − q Tr P_k`. -/
theorem trace_transfer_pow (q : R) (B : Matrix ι ι R) (k : ℕ) :
    (transfer q B ^ (k + 2)).trace = (heckeMat q B (k + 2)).trace - q * (heckeMat q B k).trace := by
  rw [transfer_pow, RH.Rank16Holonomy.trace_fromBlocks_eq_vendored, trace_neg, trace_smul, smul_eq_mul]
  ring

theorem trace_transfer (q : R) (B : Matrix ι ι R) : (transfer q B).trace = B.trace := by
  rw [transfer, RH.Rank16Holonomy.trace_fromBlocks_eq_vendored, trace_zero, add_zero]

/-- **Feynman's sum**: `Tr T^{k+1}` is the sum over the closed chains of `k + 1` steps of the products of the entries. -/
theorem rounds_are_paths (q : R) (B : Matrix ι ι R) (k : ℕ) :
    (transfer q B ^ (k + 1)).trace =
      ∑ g : Fin (k + 1) → ι ⊕ ι, ∏ i : Fin (k + 1), transfer q B (g i) (g (i + 1)) :=
  RH.IharaKM.trace_pow_succ_vendored (transfer q B) k

/-- The polynomial `det(1 − XT)` at `u` is `det(1 − uT)`. -/
theorem eval_charpolyRev_transfer (q u : R) (B : Matrix ι ι R) :
    (transfer q B).charpolyRev.eval u = (1 - u • transfer q B).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a b
  by_cases h : a = b <;> simp [h] <;> exact mul_comm _ _

/-- **Newton**: the coefficients `c_m` of `det(1 − XT)` are fixed by the closed rounds,
`(n + 1) c_{n+1} + Σ_{i + j = n} c_i Tr T^{j+1} = 0`. -/
theorem closed_newton (q : R) (B : Matrix ι ι R) (k : ℕ) :
    (transfer q B).charpolyRev.coeff (k + 1) * ((k : R) + 1) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (transfer q B).charpolyRev.coeff p.1 * (transfer q B ^ (p.2 + 1)).trace = 0 :=
  RH.IharaKM.charpolyRev_newton_vendored (transfer q B) k

end Transfer

section Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem heckeMat_diagonal (q : ℝ) (lam : ι → ℝ) :
    ∀ k : ℕ, heckeMat q (diagonal lam) k = diagonal fun i => heckeSeq q (lam i) k
  | 0 => by rw [show heckeMat q (diagonal lam) 0 = 1 from rfl, ← diagonal_one]; rfl
  | 1 => rfl
  | k + 2 => by
    rw [heckeMat_add_two, heckeMat_diagonal q lam (k + 1), heckeMat_diagonal q lam k, diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs
    · rfl
    · ring

/-- **The closed rounds of a step diagonal in its modes are Ihara's cycle weights**: `Tr T^m = Σᵢ ihPow q λᵢ m`. -/
theorem trace_transfer_diagonal (q : ℝ) (lam : ι → ℝ) :
    ∀ m : ℕ, (transfer q (diagonal lam) ^ m).trace = ∑ i, RH.BrandtLoops.ihPow q (lam i) m
  | 0 => by
    rw [pow_zero, trace_one, Fintype.card_sum]
    simp only [RH.BrandtLoops.ihPow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  | 1 => by
    rw [pow_one, trace_transfer, trace_diagonal]
    rfl
  | m + 2 => by
    rw [trace_transfer_pow, heckeMat_diagonal, heckeMat_diagonal, trace_diagonal, trace_diagonal, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RH.BrandtLoops.ihPow_eq_hecke]

end Modes

section Graphs

variable {𝕜 : Type*} [Field 𝕜] {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]

/-- **Wilson's loops on a regular graph are the transfer's closed rounds**: for a `(q + 1)`-regular graph with links `X`,
`(1 − u²)^{KV} det(1 − uW) = (1 − u²)^{KE} det(1 − uT)`, `T` the transfer of the twisted adjacency matrix. -/
theorem wilson_transfer (G : RH.IharaKM.Graph V E) (X : E → Matrix κ κ 𝕜) (hX : ∀ e, IsUnit (X e).det) (q : ℕ)
    (hreg : ∀ v, RH.IharaKM.deg G v = q + 1) (u : 𝕜) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card V) * (1 - u • RH.IharaKM.W G X).det =
      (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card E) * (1 - u • transfer (q : 𝕜) (RH.IharaKM.A G X)).det := by
  rw [RH.IharaKM.extended_ihara_regular_vendored G hX q hreg u hu, det_one_sub_transfer]
  congr 2
  module

/-- **Wilson's vacuum factor is the transfer's determinant**: on a `(q + 1)`-regular graph the Kazakov–Migdal determinant
`det(M − uA_X)` at Matsuura–Ohta's tuning is `det(1 − uT)`. -/
theorem km_transfer (G : RH.IharaKM.Graph V E) (X : E → Matrix κ κ 𝕜) (hX : ∀ e, IsUnit (X e).det) (q : ℕ)
    (hreg : ∀ v, RH.IharaKM.deg G v = q + 1) (u : 𝕜) (hu : 1 - u ^ 2 ≠ 0) :
    (RH.IharaKM.kmMass G u - u • RH.IharaKM.A G X).det = (1 - u • transfer (q : 𝕜) (RH.IharaKM.A G X)).det := by
  have h1 := RH.IharaKM.gKM_det_eq_ihara_vendored G X hX u hu
  have h2 := wilson_transfer G X hX q hreg u hu
  rw [h2] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ hu) h1

/-- **The closed rounds, one determinant.** For a step `B`: the closed network's determinant is `det(1 − uT)`; the traces of
`T`'s powers are the sums over closed paths and Ihara's weights in the Hecke operators; Newton's identities tie them to the
determinant's coefficients. -/
theorem closed_rounds {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (B : Matrix ι ι ℝ) (u : ℝ) (k : ℕ) :
    (1 - u • transfer q B).det = ((1 + q * u ^ 2) • (1 : Matrix ι ι ℝ) - u • B).det ∧
      (transfer q B ^ (k + 1)).trace =
        ∑ g : Fin (k + 1) → ι ⊕ ι, ∏ i : Fin (k + 1), transfer q B (g i) (g (i + 1)) ∧
      (transfer q B ^ (k + 2)).trace = (heckeMat q B (k + 2)).trace - q * (heckeMat q B k).trace ∧
      (transfer q B).charpolyRev.eval u = (1 - u • transfer q B).det :=
  ⟨det_one_sub_transfer q u B, rounds_are_paths q B k, trace_transfer_pow q B k, eval_charpolyRev_transfer q u B⟩

end Graphs

end RH.OpenEnd
