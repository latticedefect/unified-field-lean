-- PORT: declarations of Mathlib 16edf57 `Mathlib.LinearAlgebra.ExteriorPower.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] (n : ℕ) {M N N' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

namespace exteriorPower

open Function Set Set.powersetCard

section map

variable {R n}  -- PORT: 16edf57 `variable {R M n}`; `M` is already implicit here

-- PORT: 16edf57 (copied)
theorem subtype_comp_map_eq (f : M →ₗ[R] N) :
    (Submodule.subtype _) ∘ₗ (map n f) =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (Submodule.subtype _) :=
  linearMap_ext <| AlternatingMap.ext fun m ↦ (by simp)

-- PORT: 16edf57 (copied)
@[simp]
theorem coe_map (f : M →ₗ[R] N) (x : ⋀[R]^n M) : map n f x = ExteriorAlgebra.map f x.1 :=
  congr($(subtype_comp_map_eq f) x)

end map

section ιMulti_family

variable {R n}  -- PORT: at 16edf57 this lemma follows `end ιMulti_family`, under `variable {R M n}`

-- PORT: 16edf57 (copied)
lemma subsingleton_of_span_eq_top_of_card_lt {ι : Type*} [Finite ι] [LinearOrder ι] (g : ι → M)
    (hg : Submodule.span R (range g) = ⊤) (i : ℕ) (hi : Nat.card ι < i) :
    Subsingleton (⋀[R]^i M) := by
  replace hi : range (ιMulti_family R i g) = ∅ := by
    rw [range_eq_empty_iff, powersetCard.eq_empty_iff.mpr hi, isEmpty_coe_sort]
  suffices (⊥ : Submodule R (⋀[R]^i M)) = ⊤ by
    rwa [subsingleton_iff_bot_eq_top, Submodule.subsingleton_iff] at this
  rw [← ιMulti_family_span_of_span R hg, hi, Submodule.span_empty]

end ιMulti_family

end exteriorPower
