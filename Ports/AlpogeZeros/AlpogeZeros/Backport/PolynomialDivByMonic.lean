/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# PORT: `add_divByMonic`, `smul_divByMonic`, `divByMonicHom`, from Mathlib newer than this repository's pin

Verbatim from leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin): `add_divByMonic_modByMonic` and
`add_divByMonic` from `Algebra/Polynomial/Div.lean` lines 695-710 (its `CommRing` section), and
`smul_divByMonic_modByMonic`, `smul_divByMonic`, `divByMonicHom` from `Algebra/Polynomial/RingDivision.lean` lines
52-73 (its `CommRing` section). Our pin has `add_modByMonic`, `smul_modByMonic` and `modByMonicHom`, not these.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R] {p q : R[X]}

private lemma add_divByMonic_modByMonic (p₁ p₂ : R[X]) :
    (p₁ + p₂) /ₘ q = p₁ /ₘ q + p₂ /ₘ q ∧
    (p₁ + p₂) %ₘ q = p₁ %ₘ q + p₂ %ₘ q := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with hR | hR
    · simp [eq_iff_true_of_subsingleton]
    · exact div_modByMonic_unique (p₁ /ₘ q + p₂ /ₘ q) (p₁ %ₘ q + p₂ %ₘ q) hq
        ⟨by
          rw [mul_add, add_left_comm, add_assoc, modByMonic_add_div, ← add_assoc,
            add_comm (q * _), modByMonic_add_div],
          (degree_add_le _ _).trans_lt
            (max_lt (degree_modByMonic_lt _ hq) (degree_modByMonic_lt _ hq))⟩
  · simp [divByMonic_eq_of_not_monic _ hq, modByMonic_eq_of_not_monic _ hq]

lemma add_divByMonic (p₁ p₂ : R[X]) : (p₁ + p₂) /ₘ q = p₁ /ₘ q + p₂ /ₘ q :=
  (add_divByMonic_modByMonic p₁ p₂).1

private theorem smul_divByMonic_modByMonic (c : R) (p : R[X]) :
    c • p /ₘ q = c • (p /ₘ q) ∧ c • p %ₘ q = c • (p %ₘ q) := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with hR | hR
    · simp [eq_iff_true_of_subsingleton]
    · exact div_modByMonic_unique (c • (p /ₘ q)) (c • (p %ₘ q)) hq
        ⟨by rw [mul_smul_comm, ← smul_add, modByMonic_add_div],
         (degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hq)⟩
  · simp [divByMonic_eq_of_not_monic _ hq, modByMonic_eq_of_not_monic _ hq]

theorem smul_divByMonic (c : R) (p : R[X]) : c • p /ₘ q = c • (p /ₘ q) :=
  (smul_divByMonic_modByMonic c p).1

/-- `_ /ₘ q` as an `R`-linear map. -/
@[simps]
def divByMonicHom (q : R[X]) : R[X] →ₗ[R] R[X] where
  toFun p := p /ₘ q
  map_add' := add_divByMonic
  map_smul' := smul_divByMonic

end Polynomial
