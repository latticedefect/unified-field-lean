/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# PORT: from Mathlib `Mathlib/Algebra/Polynomial/Roots.lean` at d13f23b723b8a846827a245b89c10fc7d3f11612 (project-05's
pin), the one declaration our pin 0df444a lacks that the port uses: `Polynomial.rootSet_map`, verbatim (its
`variable (T R) in`, `@[simp]`, statement and proof), with the `namespace`, `universe` and `variable` lines in force there
(`R S T`, `[CommRing R] [IsDomain R]`, `[CommRing T]`). Read from
`https://raw.githubusercontent.com/leanprover-community/mathlib4/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Polynomial/Roots.lean`.
Its proof uses `rootSet_def` and `aroots_map`, which our pin has with the same statements.
-/

public section

namespace Polynomial

universe u v w

variable {R : Type u} {S : Type v} {T : Type w}

section CommRing

variable [CommRing R] [IsDomain R]

variable [CommRing T]

variable (T R) in
@[simp]
theorem rootSet_map [CommRing S] (p : S[X]) [Algebra S T] [Algebra T R] [Algebra S R]
    [IsScalarTower S T R] : (p.map (algebraMap S T)).rootSet R = p.rootSet R := by
  classical
  rw [rootSet_def, rootSet_def, aroots_map]

end CommRing

end Polynomial
