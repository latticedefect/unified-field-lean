/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Vendor.Whole.Dec19.MordellWeil.MathlibPolynomialDiv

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

-- PORT: `add_divByMonic` (and its private first half) comes from the tree's copy, `Vendor.Whole.Dec19.MordellWeil.
-- MathlibPolynomialDiv`; a second copy stops any module importing both.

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
