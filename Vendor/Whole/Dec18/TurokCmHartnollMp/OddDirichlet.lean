import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.LinearCombination

/-!
# Odd under a swap and zero on its fixed points: the general statement

A function that is odd under an involution vanishes at the involution's fixed points (`odd_fixed`). Hartnoll–Yang's
Dirichlet walls (arXiv:2502.02661 eq. 8, 41, 46), De Clerck–Hartnoll–Yang's (arXiv:2507.08788 eq. 76, 78) and
Boyle–Turok's odd fields on the fixed surface of the sheet swap (arXiv:1803.08928 eq. 1; arXiv:2109.06204 eq. 12–13)
are instances.

The converse is a statement about an operator. Let `B` be any square matrix over a field, on any finite set of cells,
and `F` any map of the cells. A cell `c` is *even-cyclic* (`EvenCyclic`) when every even functional `e_i + e_{F i}` is
in the span of the rows `e_c Bᵏ`. Then, for every eigenvector `B v = μ v`:

* `krylov_dot`, `span_dot`: if `v c = 0`, every row `e_c Bᵏ`, and everything in their span, annihilates `v`;
* `odd_of_dirichlet`: at an even-cyclic cell, `v c = 0` forces `v (F i) = −v i` for all `i`;
* `dirichlet_iff_odd`: at an even-cyclic cell fixed by `F`, `v c = 0` iff `v` is odd;
* `not_evenCyclic_of_even`: a non-zero even eigenvector that vanishes at `c` shows that `c` is not even-cyclic.

No level, no graph and no symmetry of `B` enters. The Hecke operator `T₂` on the supersingular cells at 167 with the
Frobenius swap is the instance `RH.DirichletCells.evenCyclic_167`.
-/

set_option autoImplicit false

namespace RH.OddDirichlet

open Matrix

/-- **A function odd under an involution vanishes at its fixed points.** -/
theorem odd_fixed {α R : Type*} [Field R] [CharZero R] (f : α → R) (σ : α → α) (hodd : ∀ x, f (σ x) = -f x) {p : α}
    (hp : σ p = p) : f p = 0 := by
  have h := hodd p
  rw [hp] at h
  have h2 : (2 : R) * f p = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

variable {X K : Type*} [Fintype X] [DecidableEq X] [Field K]

/-- An eigenvector of `B` is an eigenvector of every power. -/
lemma pow_mulVec (B : Matrix X X K) {v : X → K} {μ : K} (hv : B *ᵥ v = μ • v) (k : ℕ) : (B ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- **The rows `e_c Bᵏ` annihilate an eigenvector that vanishes at `c`**: `e_c Bᵏ · v = μᵏ v(c)`. -/
theorem krylov_dot (B : Matrix X X K) {c : X} {v : X → K} {μ : K} (hv : B *ᵥ v = μ • v) (hc : v c = 0) (k : ℕ) :
    (Pi.single c 1 ᵥ* B ^ k) ⬝ᵥ v = 0 := by
  rw [← dotProduct_mulVec, pow_mulVec B hv, dotProduct_smul, single_dotProduct, one_mul, hc, smul_zero]

/-- The span of the rows `e_c Bᵏ`. -/
def krylov (B : Matrix X X K) (c : X) : Submodule K (X → K) :=
  Submodule.span K (Set.range fun k : ℕ => Pi.single c 1 ᵥ* B ^ k)

/-- Everything in the span of the rows annihilates such an eigenvector. -/
theorem span_dot (B : Matrix X X K) {c : X} {v : X → K} {μ : K} (hv : B *ᵥ v = μ • v) (hc : v c = 0) {w : X → K}
    (hw : w ∈ krylov B c) : w ⬝ᵥ v = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact krylov_dot B hv hc k
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- `c` is **even-cyclic** for `B` and the swap `F`: every even functional `e_i + e_{F i}` is in the span of the rows
`e_c Bᵏ`. -/
def EvenCyclic (B : Matrix X X K) (F : X → X) (c : X) : Prop :=
  ∀ i, (Pi.single i 1 + Pi.single (F i) 1 : X → K) ∈ krylov B c

/-- **Dirichlet at an even-cyclic cell forces the odd sector**: an eigenvector that vanishes at `c` is odd under `F`. -/
theorem odd_of_dirichlet {B : Matrix X X K} {F : X → X} {c : X} (hcyc : EvenCyclic B F c) {v : X → K} {μ : K}
    (hv : B *ᵥ v = μ • v) (hc : v c = 0) (i : X) : v (F i) = -v i := by
  have h := span_dot B hv hc (hcyc i)
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at h
  linear_combination h

/-- **The two boundary conditions coincide** at an even-cyclic cell fixed by the swap: an eigenvector vanishes there
iff it is odd. -/
theorem dirichlet_iff_odd [CharZero K] {B : Matrix X X K} {F : X → X} {c : X} (hcyc : EvenCyclic B F c)
    (hfix : F c = c) {v : X → K} {μ : K} (hv : B *ᵥ v = μ • v) : v c = 0 ↔ ∀ i, v (F i) = -v i :=
  ⟨fun hc i => odd_of_dirichlet hcyc hv hc i, fun h => odd_fixed v F h hfix⟩

/-- **The hypothesis is needed**: a non-zero even eigenvector that vanishes at `c` shows `c` is not even-cyclic. -/
theorem not_evenCyclic_of_even [CharZero K] {B : Matrix X X K} {F : X → X} {c : X} {v : X → K} {μ : K}
    (hv : B *ᵥ v = μ • v) (hc : v c = 0) (heven : ∀ i, v (F i) = v i) (hne : v ≠ 0) : ¬ EvenCyclic B F c := by
  intro hcyc
  apply hne
  funext i
  have h := odd_of_dirichlet hcyc hv hc i
  rw [heven i] at h
  have h2 : (2 : K) * v i = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

end RH.OddDirichlet
