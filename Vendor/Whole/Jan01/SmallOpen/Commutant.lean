import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Joining two strings: the commutant of one nilpotent string of length 4 has dimension 4, of two strings of length 2, 8

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper IX ("Higgs bundles and logarithmic
connections"), Example 12.5 and Corollary 14.3. There the local monodromy at `v` of two separate strings of length two
`e₂ ↦ e₁ ↦ 0`, `e₂′ ↦ e₁′ ↦ 0` is joined by one extra map into a single string `e₂ ↦ e₁ ↦ e₂′ ↦ e₁′ ↦ 0`.
For the two strings a commuting endomorphism has two free entries in each of four blocks, so 8. For the single string it
is a polynomial of degree at most three in `N`, so 4. Inertia acts trivially, so the endomorphism conductor rises from
`16 − 8 = 8` to `16 − 4 = 12`. Corollary 14.3 counts such drops as orders of `L(End M, s)` at `s = 0`.

**What is proved here** (linear algebra over `ℚ`, entry by entry):
* **`comm_J_eq_span`**: for the nilpotent shift `J` of one string of length 4, the commutant `{A | A J = J A}` is
  `span {1, J, J², J³}`. **`finrank_comm_J`**: it has dimension 4 (`1, J, J², J³` are independent).
* **`finrank_comm_N`**: for `N = J₂ ⊕ J₂`, two strings of length 2, the commutant has dimension 8: it is exactly the block
  matrices whose four `2 × 2` blocks are `[[a, b], [0, a]]`.
* **`conductor_rise`**: `16 − 8 = 8` and `16 − 4 = 12`.

**What it teaches.** Gluing two strings into one lowers the symmetry that commutes with monodromy from 8 to 4 and raises
the endomorphism conductor from 8 to 12. So a local drop in symmetry is seen as a higher order of vanishing of
`L(End M, s)` at the centre.

**What is not proved here.** The Weil action, the grades, and Corollary 14.3 itself.
-/

set_option autoImplicit false

namespace RH.SmallOpen

open Matrix Module

abbrev M4 := Matrix (Fin 4) (Fin 4) ℚ

/-- The commutant of `N`. -/
def comm (N : M4) : Submodule ℚ M4 where
  carrier := {A | A * N = N * A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    rw [add_mul, mul_add, hA, hB]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    rw [smul_mul_assoc, mul_smul_comm, hA]

/-- One string of length 4: `e₄ ↦ e₃ ↦ e₂ ↦ e₁ ↦ 0`. -/
def J : M4 := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
/-- Two strings of length 2. -/
def N : M4 := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

def J2 : M4 := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
def J3 : M4 := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem J_sq : J ^ 2 = J2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, J, J2, Matrix.mul_apply, Fin.sum_univ_four]

theorem J_cube : J ^ 3 = J3 := by
  rw [pow_succ, J_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, J2, J3, Matrix.mul_apply, Fin.sum_univ_four]

/-- The basis `1, J, J², J³`. -/
def powsJ : Fin 4 → M4 := ![1, J, J ^ 2, J ^ 3]

theorem powsJ_mem : ∀ k, powsJ k ∈ comm J := by
  intro k
  show powsJ k * J = J * powsJ k
  fin_cases k <;> simp [powsJ, ← pow_succ, ← pow_succ']

theorem comm_J_eq_span : comm J = Submodule.span ℚ (Set.range powsJ) := by
  apply le_antisymm
  · intro A hA
    have e : ∀ i j, (A * J) i j = (J * A) i j := fun i j => by rw [show A * J = J * A from hA]
    have h00 := e 0 0
    have h01 := e 0 1
    have h02 := e 0 2
    have h03 := e 0 3
    have h10 := e 1 0
    have h11 := e 1 1
    have h12 := e 1 2
    have h13 := e 1 3
    have h20 := e 2 0
    have h21 := e 2 1
    have h22 := e 2 2
    have h23 := e 2 3
    have h30 := e 3 0
    have h31 := e 3 1
    have h32 := e 3 2
    have h33 := e 3 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, J] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
    have hA' : A = A 0 0 • powsJ 0 + A 0 1 • powsJ 1 + A 0 2 • powsJ 2 + A 0 3 • powsJ 3 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [powsJ, J_sq, J_cube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] <;> simp [J, J2, J3, Matrix.one_apply] <;> linarith
    rw [hA']
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact powsJ_mem k

theorem powsJ_independent : LinearIndependent ℚ powsJ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ j, (∑ i, g i • powsJ i) 0 j = 0 := fun j => by rw [hg]; rfl
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [Fin.sum_univ_four, powsJ, J_sq, J_cube, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at e0 e1 e2 e3
  simp [J, J2, J3, Matrix.one_apply] at e0 e1 e2 e3
  intro i; fin_cases i <;> simp [e0, e1, e2, e3]

/-- **One string of length 4: the commutant has dimension 4.** -/
theorem finrank_comm_J : finrank ℚ (comm J) = 4 := by
  rw [comm_J_eq_span, finrank_span_eq_card powsJ_independent, Fintype.card_fin]

/-- The block matrices with four upper-triangular Toeplitz `2 × 2` blocks. -/
def blocks : (Fin 8 → ℚ) →ₗ[ℚ] M4 where
  toFun c := !![c 0, c 1, c 2, c 3; 0, c 0, 0, c 2; c 4, c 5, c 6, c 7; 0, c 4, 0, c 6]
  map_add' c d := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' a c := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem blocks_injective : Function.Injective blocks := by
  intro c d h
  have e : ∀ i j, blocks c i j = blocks d i j := fun i j => by rw [h]
  funext k
  fin_cases k
  · simpa [blocks] using e 0 0
  · simpa [blocks] using e 0 1
  · simpa [blocks] using e 0 2
  · simpa [blocks] using e 0 3
  · simpa [blocks] using e 2 0
  · simpa [blocks] using e 2 1
  · simpa [blocks] using e 2 2
  · simpa [blocks] using e 2 3

theorem comm_N_eq_range : comm N = LinearMap.range blocks := by
  apply le_antisymm
  · intro A hA
    have e : ∀ i j, (A * N) i j = (N * A) i j := fun i j => by rw [show A * N = N * A from hA]
    have h00 := e 0 0
    have h01 := e 0 1
    have h02 := e 0 2
    have h03 := e 0 3
    have h10 := e 1 0
    have h11 := e 1 1
    have h12 := e 1 2
    have h13 := e 1 3
    have h20 := e 2 0
    have h21 := e 2 1
    have h22 := e 2 2
    have h23 := e 2 3
    have h30 := e 3 0
    have h31 := e 3 1
    have h32 := e 3 2
    have h33 := e 3 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, N] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
    refine ⟨![A 0 0, A 0 1, A 0 2, A 0 3, A 2 0, A 2 1, A 2 2, A 2 3], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blocks] <;> linarith
  · rintro _ ⟨c, rfl⟩
    show blocks c * N = N * blocks c
    ext i j; fin_cases i <;> fin_cases j <;> simp [blocks, N, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Two strings of length 2: the commutant has dimension 8.** -/
theorem finrank_comm_N : finrank ℚ (comm N) = 8 := by
  rw [comm_N_eq_range, LinearMap.finrank_range_of_inj blocks_injective, Module.finrank_fin_fun]

/-- **The endomorphism conductor rises from 8 to 12** when the two strings are joined. -/
theorem conductor_rise : 16 - finrank ℚ (comm N) = 8 ∧ 16 - finrank ℚ (comm J) = 12 := by
  rw [finrank_comm_N, finrank_comm_J]; exact ⟨rfl, rfl⟩

end RH.SmallOpen

#print axioms RH.SmallOpen.comm_J_eq_span
#print axioms RH.SmallOpen.finrank_comm_J
#print axioms RH.SmallOpen.comm_N_eq_range
#print axioms RH.SmallOpen.finrank_comm_N
#print axioms RH.SmallOpen.conductor_rise
