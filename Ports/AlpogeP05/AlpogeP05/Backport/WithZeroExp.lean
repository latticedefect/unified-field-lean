/-
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Johan Commelin, Patrick Massot
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# PORT: from Mathlib `Mathlib/Algebra/Order/GroupWithZero/Canonical.lean` at d13f23b723b8a846827a245b89c10fc7d3f11612
(project-05's pin), the declarations our pin 0df444a lacks: `WithZero.exp_le_one_iff`, `WithZero.exp_lt_one_iff`,
`WithZero.one_le_exp_iff`, `WithZero.one_lt_exp_iff`, their `section AddMonoid` of the "Exponential and logarithm" part,
verbatim, with the `namespace` and `variable` lines in force there. Read from
`https://raw.githubusercontent.com/leanprover-community/mathlib4/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Order/GroupWithZero/Canonical.lean`.
Our file has the lemmas before and after that section (`exp_le_exp`, `exp_lt_exp`, `exp_pos`, `le_log_iff_exp_le`, …).
-/

public section

namespace WithZero

variable {G : Type*} [Preorder G] {a b : G}

section AddMonoid
variable [AddMonoid G]

@[simp] lemma exp_le_one_iff : exp a ≤ 1 ↔ a ≤ 0 := by rw [← exp_zero (M := G), exp_le_exp]
@[simp] lemma exp_lt_one_iff : exp a < 1 ↔ a < 0 := by rw [← exp_zero (M := G), exp_lt_exp]
@[simp] lemma one_le_exp_iff : 1 ≤ exp a ↔ 0 ≤ a := by rw [← exp_zero (M := G), exp_le_exp]
@[simp] lemma one_lt_exp_iff : 1 < exp a ↔ 0 < a := by rw [← exp_zero (M := G), exp_lt_exp]

end AddMonoid

end WithZero
