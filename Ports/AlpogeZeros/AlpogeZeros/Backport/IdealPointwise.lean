/-
Copyright (c) 2024 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import AlpogeZeros.PortShim

/-!
# PORT: `Ideal.inertia_smul`, from Mathlib newer than this repository's pin

Verbatim from leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin), `RingTheory/Ideal/Pointwise.lean`
lines 159-165, in that file's `Group` section. Our pin's file lacks it. Its proof's `mem_inertia` is our
`AlpogeZeros.PortShim`'s `Ideal.mem_inertia`.
-/

@[expose] public section

open Set

variable {M R : Type*}

namespace Ideal

variable [Group M] [Semiring R] [MulSemiringAction M R]

open scoped Pointwise

theorem inertia_smul {R : Type*} [Ring R] [MulSemiringAction M R]
    (g : M) (I : Ideal R) : (g • I).inertia M = (I.inertia M).map (MulAut.conj g) := by
  ext x
  simp_rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_coe,
    MulAut.conj_symm_apply, mem_inertia, mem_pointwise_smul_iff_inv_smul_mem]
  rw [← (MulAction.toPerm g).forall_congr_right]
  simp [mul_smul, smul_sub]

end Ideal
