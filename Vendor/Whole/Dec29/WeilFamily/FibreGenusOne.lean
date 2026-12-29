import Vendor.Whole.Dec29.WeilFamily.R1Rank
import Vendor.Whole.Dec29.WeilFamily.FibreGenus

/-!
# `τ`'s universal curve: genus one at every geometric point, `R¹` free of rank two, the monodromy representation

Tom, 2026-12-29: "build the universal curve for tau too".

`R1Rank.lean` reduced rank two, and the `ℓ`-adic monodromy representation of the universal curve `E → U`, to one named
input, `GeomFibreGenusOne k x`: `genus (E_x̄ → Spec Ω) = 1`. `FibreGenus.lean` proves the genus of every fibre over every
field is one (`genus_fibre`). So, with no hypothesis beyond `2 ≠ 0` and `ℓ ≠ 0` in `k`:

* **`geomFibreGenusOne`**: `GeomFibreGenusOne k x` for every geometric point `x̄` of `U` (no hypothesis at all);
* **`H1_geomFibre_addEquiv`**: `H¹(E_x̄, ℤ/N) ≃+ (ℤ/N)²` for `N` invertible in `k`;
* **`monodromyModule_addEquiv`**, **`natCard_monodromyModule_eq`**: each level of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `x̄` is
  `(ℤ/ℓⁿ⁺¹)²`, of order `ℓ^{2(n+1)}`;
* **`r1FreeRankTwo`**: `R1FreeRankTwo k h2 ℓ hℓ x`;
* **`exists_monodromy_rep`'s unconditional form, `exists_monodromy_rep_univ`**: a continuous
  `ρ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with entries in `ℤ_ℓ` whose reduction mod `ℓⁿ⁺¹` is the action of `π₁(U, x̄)` on
  `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `x̄` in the bases of a constructed trivialization.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
  Stacks.GroupCohomology

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- **Every geometric fibre of `τ`'s universal curve has genus one**: `genus (E_x̄ → Spec Ω) = 1` for every geometric
point `x̄ : Spec Ω → U` (`genus_fibre` at `x̄`). No hypothesis on `k`. -/
theorem geomFibreGenusOne (k : Type u) [Field k] (x : GeometricPoint (UBase k)) : GeomFibreGenusOne k x :=
  genus_fibre k x.residueField x.hom

section Main

variable (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  (x : GeometricPoint (UBase k))

include h2 in
/-- **`H¹(E_x̄, ℤ/N) ≃+ (ℤ/N)²`** for every geometric fibre of the universal curve and every `N` invertible in `k`,
`2 ≠ 0` in `k`. -/
theorem H1_geomFibre_addEquiv (N : ℕ) (hN : (N : k) ≠ 0) :
    letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ (geomFibre k x)
    Nonempty (Sheaf.H.{u + 1} ((constantSheaf (geomFibre k x).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod N)))) 1 ≃+ (Fin 2 → ZMod N)) := by
  have h := nonempty_H1_geomFibre_addEquiv k x h2 N hN
  rw [show genus (geomFibreMap k x) = 1 from geomFibreGenusOne k x] at h
  exact h

/-- **Each level of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `x̄` is `(ℤ/ℓⁿ⁺¹)²`.** -/
theorem monodromyModule_addEquiv (n : ℕ) :
    Nonempty ((monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V ≃+ (Fin 2 → ZMod (ℓ ^ (n + 1)))) := by
  have h := nonempty_monodromyModule_addEquiv k h2 ℓ hℓ x n
  rw [show genus (geomFibreMap k x) = 1 from geomFibreGenusOne k x] at h
  exact h

/-- **`#R¹toU_*(ℤ/ℓⁿ⁺¹)_x̄ = ℓ^{2(n+1)}`.** -/
theorem natCard_monodromyModule_eq (n : ℕ) :
    Nat.card (monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V = (ℓ ^ (n + 1)) ^ 2 := by
  rw [natCard_monodromyModule, show genus (geomFibreMap k x) = 1 from geomFibreGenusOne k x]

/-- **`R¹` of `τ`'s universal curve is free of rank two, compatibly in `n`**, with no hypothesis beyond `2, ℓ ≠ 0` in
`k`. -/
theorem r1FreeRankTwo : R1FreeRankTwo k h2 ℓ hℓ x :=
  r1FreeRankTwo_of_genusOne k h2 ℓ hℓ x (geomFibreGenusOne k x)

/-- **The `ℓ`-adic monodromy representation of `τ`'s universal curve**: a continuous `ρ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with
entries in `ℤ_ℓ` whose reduction mod `ℓⁿ⁺¹` is the action of `π₁(U, x̄)` on `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `x̄` (Tag 0DV5 (3)) in
the bases of a constructed trivialization. No hypothesis beyond `2, ℓ ≠ 0` in `k`. -/
theorem exists_monodromy_rep_univ :
    ∃ τ : LevelTrivialization ℓ (fun n => monodromyModule k h2 ℓ hℓ n 1 x) 2,
      ∃ σ : EtaleFundamentalGroup (UBase k) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
        ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
          ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
            (levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n) g :
              Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j :=
  exists_monodromy_rep_of_genusOne k h2 ℓ hℓ x (geomFibreGenusOne k x)

end Main

end RH.WeilFamily
