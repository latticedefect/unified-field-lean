/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker
-/
module

public import Mathlib.Algebra.Polynomial.Div

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `Algebra/Polynomial/Div.lean`, the declarations our pin
-- 0df444a lacks (`Polynomial.add_divByMonic` and the private lemma it is the first half of), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

open AddMonoidAlgebra Polynomial

namespace Polynomial

universe u v w z

variable {R : Type u} {S : Type v} {a b : R} {n : ℕ}

variable [CommRing R] {p p₁ p₂ q : R[X]}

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

end Polynomial
