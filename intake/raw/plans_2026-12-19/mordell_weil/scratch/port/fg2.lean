import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
variable {G : Type*} [AddCommGroup G] in
instance isAddFG_addSubgroup [AddGroup.FG G] {H : AddSubgroup G} : AddGroup.FG H :=
  Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H)))
variable {G : Type*} in
instance isMulFG_subgroup [CommGroup G] [Group.FG G] {H : Subgroup G} : Group.FG H :=
  (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff_add_fg H).mpr
    ((AddGroup.fg_iff_addSubgroup_fg _).mp inferInstance))
open NumberField in
instance (K : Type*) [Field K] [NumberField K] : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
