/-
Copyright (c) 2019 Neil Strickland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Neil Strickland, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Algebra.Group.Units.Equiv

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6, the declarations on units our pin 0df444a lacks:
-- `exists_unit_eq_pow_iff` (and its additive twin), verbatim from `Algebra/Group/Commute/Units.lean`; and the
-- `@[to_additive]` attributes their `Algebra/Group/Units/Equiv.lean` puts on `Units.mapEquiv`, `Units.mapEquiv_symm`,
-- `Units.coe_mapEquiv` (our pin has the three declarations without them, so `AddUnits.mapEquiv` is missing here).
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

variable {M : Type*}

section Monoid
variable [Monoid M] {n : ℕ} {a b : M} {u u₁ u₂ : Mˣ}

/-- The unit `a` is an `n`-th power in `Mˣ` if and only if `a` is an `n`-th power in `M`. -/
@[to_additive /-- The additive unit `a` is an `n`-th multiple in `AddUnits M` if and only
if `a` is an `n`-th multiple in `M`. -/]
lemma exists_unit_eq_pow_iff {a : Mˣ} : (∃ x, a = x ^ n) ↔ ∃ (x : M), a = x ^ n := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simp [hx]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  match n with
  | 0 => exact ⟨1, Units.ext <| by simp [hx]⟩
  | n + 1 => exact ⟨isUnit_pow_succ_iff.mp (hx ▸ a.isUnit) |>.unit, Units.ext <| by simp [← hx]⟩

end Monoid

variable {N : Type*}

namespace Units

variable [Monoid M] [Monoid N]

-- PORT: their `@[to_additive /-- ... -/] def mapEquiv` and `@[to_additive (attr := simp)]` on `mapEquiv_symm`,
-- `coe_mapEquiv`. Our pin has the three without `to_additive`, and `attribute [to_additive]` cannot translate
-- them after the fact (the auxiliary `mapEquiv._proof_1` and the imported theorem bodies are not visible), so the
-- additive twins are written as the image of their bodies under `to_additive` (Units → AddUnits, `*` → `+`), and
-- `to_additive existing` links each pair, which is what their attribute does.
end Units

namespace AddUnits

variable [AddMonoid M] [AddMonoid N]

/-- An additive equivalence of additive monoids defines an additive equivalence
of their groups of additive units. -/
def mapEquiv (h : M ≃+ N) : AddUnits M ≃+ AddUnits N :=
  { map h.toAddMonoidHom with
    invFun := map h.symm.toAddMonoidHom,
    left_inv := fun u => ext <| h.left_inv u,
    right_inv := fun u => ext <| h.right_inv u }

@[simp]
theorem mapEquiv_symm (h : M ≃+ N) : (mapEquiv h).symm = mapEquiv h.symm :=
  rfl

@[simp]
theorem coe_mapEquiv (h : M ≃+ N) (x : AddUnits M) : (mapEquiv h x : N) = h x :=
  rfl

end AddUnits

attribute [to_additive existing] Units.mapEquiv Units.mapEquiv_symm Units.coe_mapEquiv
