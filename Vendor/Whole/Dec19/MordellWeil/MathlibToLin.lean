/-
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `LinearAlgebra/Matrix/ToLin.lean`, the declarations our pin
-- 0df444a lacks (`LinearMap.toMatrix_prod_eq_fromBlocks`), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

open LinearMap Matrix Module Set Submodule

section ToMatrix

variable {R : Type*} [CommSemiring R]
variable {l m n : Type*} [Fintype n] [DecidableEq n]
variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂]
variable (v₁ : Basis n R M₁) (v₂ : Basis m R M₂)

variable [Fintype m]

variable {m' n' M₁' M₂' : Type*} [Finite n'] [Finite m'] [AddCommMonoid M₁'] [AddCommMonoid M₂']
  [Module R M₁'] [Module R M₂'] (v₁' : Basis n' R M₁') (v₂' : Basis m' R M₂')

variable [DecidableEq m]

/-- Disambiguation: This statement is about maps between product modules. For the statement about
`LinearMap.prod` see `LinearMap.toMatrix_prod_eq_fromRows`. -/
lemma LinearMap.toMatrix_prod_eq_fromBlocks (φ : M₁ × M₂ →ₗ[R] M₁' × M₂') :
    toMatrix (v₁.prod v₂) (v₁'.prod v₂') φ =
      fromBlocks (toMatrix v₁ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂))
        (toMatrix v₁ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂)) := by
  ext (i | i) (j | j) <;> simp [toMatrix_apply]

end ToMatrix
