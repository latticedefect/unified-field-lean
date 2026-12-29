import Vendor.Whole.Dec29.WeilFamily.UniversalSmooth
import Vendor.Whole.Dec29.WeilFamily.LAdicPassageProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveHigherDirectImageLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity

/-!
# The monodromy of the universal curve `E → U`: `R¹π_*(ℤ/ℓⁿ⁺¹)` as `π₁(U)`-modules, and the `ℓ`-adic `ρ`

Tom, 2026-12-29: "build the universal curve for tau too".

`toU k : E k ⟶ U = Spec k[A, B][1/(4A³ + 27B²)]` is smooth of relative dimension one and proper when `2 ≠ 0` in `k`
(`UniversalSmooth.lean`). This file reads its higher direct images through the port's étale cohomology.

**Local constancy at every level.** The port proves (`Stacks.EtaleCohomology.isFiniteTypeLocallyConstant_rightDerivedConstantUnit_of_isUnit`,
case (a) of Tag 0GKV) that `Rᵠ f_*(ℤ/ℓ)` is locally constant of finite type for `f` proper and smooth with fibres of
dimension `≤ 1` over a Noetherian base on which the prime `ℓ` is invertible: finite stalks (proper base change, Tags 0DDF,
03SC), bijective specialization maps (Tag 0GKD) and Tag 0GJ7. The only place where `ℓ` (rather than a power of `ℓ`)
enters is the torsion lemma `constantSheaf_zmod_stalk_torsion`. Here:

* `constantSheaf_zmodPow_stalk_torsion`: the torsion lemma for `ℤ/ℓᵐ`;
* `isFiniteLocallyConstant_rightDerived_zmodPow`, `isFiniteTypeLocallyConstant_rightDerivedConstantUnit_zmodPow`: the
  port's two theorems for `ℤ/ℓᵐ`, for every proper smooth `f` with fibres of dimension `≤ 1` over a Noetherian base;
* for `E → U`: `fiberDim_toU` (the port's `topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension`), `U` Noetherian,
  `isUnit_ell_U`, **`isFiniteTypeLocallyConstant_R_toU`**: every `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)` is locally constant of finite type.

**The `π₁`-modules (Tag 0DV5 (3)).** `U` is connected (`k[A, B][1/Δ]` is a domain, `disc_ne_zero` with no hypothesis on
`k`). **`monodromyModule`**: `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)` read through the port's
`finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite`, a finite `ℤ/ℓⁿ⁺¹`-module with a continuous action of
`π₁(U, x̄)`. `levelRep`: its action in a basis, `π₁ →* GL_r(ℤ/ℓⁿ⁺¹)`; `isOpen_ker_levelRep`: the kernel is open (the
port's `exists_isOpen_normal_subgroup_ρ_eq_one_finiteType`).

**The `ℓ`-adic passage.** `LevelTrivialization M r`: equivariant transitions `Tₙ : Mₙ₊₁ → Mₙ` and linear coordinates
`Mₙ ≃ (ℤ/ℓⁿ⁺¹)ʳ` carrying `Tₙ` to reduction. `levelRep_compat`: the level matrices are then compatible;
**`exists_lAdic_of_levelTrivialization`**: with `RH.WeilFamily.lAdicPassage_of_isTopologicalGroup`, one continuous
`σ : π₁ →* GL_r(ℚ_ℓ)` with `ℤ_ℓ` entries reducing to every level. **`exists_monodromy_rep`**: for `E → U`, `q = 1`,
`r = 2`, granted `R1FreeRankTwo` (the named input: `H¹` of the geometric fibre free of rank 2 over `ℤ/ℓⁿ⁺¹`, with the
reduction maps), the monodromy representation `ρ : π₁(U, x̄) → GL₂(ℚ_ℓ)` exists.

**Frobenius traces (named).** `MonodromyFrobeniusTrace p ℓ x σ`: `Tr σ(F_y) = a_{E_y}` at every closed point `y` of
`U_{𝔽_p}`, `F_y` the port's `geometricFrobeniusFamily`.

**The other route.** The port's `LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero` (Trace/LowerShriekLocallyConstantClosure)
makes `Rʳ g_! G` lisse once the `Rˢ g_!` of the level zero of the flat model of `G` are locally constant of finite type over
`ℤ_ℓ`, and `LAdicSheaf.lisseRepresentation` turns a lisse sheaf into a continuous `π₁ →* GL_r(ℤ_ℓ)`. For `G` constant on `E`
and `jg = CompactificationOf.ofProper (toU k)` the level-zero input is `isFiniteTypeLocallyConstant_R_toU` at `n = 0`, read
on `ℤ_ℓ`-module sheaves through `R g_! = R g_*`. Unless `HigherDirectImageShriekCondition` is shown, `higherDirectImageShriek`
is the zero system (lisse, rank 0). This file takes the level-wise route instead.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-! ## `Rᵠ f_*(ℤ/ℓᵐ)` is locally constant, for a smooth proper family of curves -/

section General

/-- **The torsion condition of Tag 0GKD for `ℤ/ℓᵐ`**: on a scheme where the prime `ℓ` is invertible, every element of
every stalk of the constant sheaf `ℤ/ℓᵐ` is killed by `ℓᵐ`, which is prime to the residue characteristic. -/
theorem constantSheaf_zmodPow_stalk_torsion {X : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)
    (hℓ : IsUnit ((ℓ : ℕ) : Γ(X, ⊤))) (x : GeometricPoint X)
    (a : (smallEtaleStalkAb x.hom).obj
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ m)))))) :
    ∃ n : ℕ, 0 < n ∧
      (ringChar x.residueField = 0 ∨ Nat.Coprime n (ringChar x.residueField)) ∧ n • a = 0 := by
  have hp : ℓ.Prime := Fact.out
  refine ⟨ℓ ^ m, pow_pos hp.pos m, ?_, ?_⟩
  · have hu : IsUnit (ℓ : x.residueField) := by
      have h1 := Stacks.EtaleCohomology.isUnit_natCast_of_hom x.hom hℓ
      rw [natCast_ΓSpec] at h1
      have h2 := h1.map (Scheme.ΓSpecIso (CommRingCat.of x.residueField)).hom.hom
      rwa [← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply] at h2
    rcases CharP.char_is_prime_or_zero x.residueField (ringChar x.residueField) with hc | hc
    · refine Or.inr (Nat.Coprime.pow_left m ((Nat.coprime_primes hp hc).2 fun h => ?_))
      have : ((ℓ : ℕ) : x.residueField) = 0 := by
        rw [h]
        exact ringChar.Nat.cast_ringChar
      exact hu.ne_zero this
    · exact Or.inl hc
  · let e := (Sites.constantSheafFiberNatIso (D := AddCommGrpCat.{u + 1})
      (Scheme.pointSmallEtale x.hom)).app (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ m))))
    let ε := e.addCommGroupIsoToAddEquiv
    apply ε.injective
    rw [map_nsmul, map_zero]
    apply ULift.ext
    show (ℓ ^ m) • (ε a).down = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f]
  (hdim : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ 1) [IsNoetherian S]
  (ℓ : ℕ) [Fact ℓ.Prime] (m q : ℕ)

include hdim in
/-- **`Rᵠ f_*(ℤ/ℓᵐ)` is finite locally constant** as an abelian sheaf, for `f` proper and smooth with fibres of dimension
at most one over a Noetherian base on which the prime `ℓ` is invertible: the proof of the port's
`isFiniteLocallyConstant_rightDerived_constantSheaf_of_isUnit` (finite stalks, Tag 0GKD, Tag 0GJ7) with the torsion lemma
for `ℤ/ℓᵐ`. -/
theorem isFiniteLocallyConstant_rightDerived_zmodPow (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant S.smallEtaleTopology
      (((etaleAbelianDirectImage.{u, 0} f).rightDerived q).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ m)))))) := by
  let S₀ : Set Scheme.{u} := {X, S}
  let B := BigEtaleSite.ofSet S₀
  have hX : B.Contains X := BigEtaleSite.contains_ofSet S₀ (by simp [S₀])
  have hS : B.Contains S := BigEtaleSite.contains_ofSet S₀ (by simp [S₀])
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
  have := SmallEtale.isRightAdjoint_smallEtalePushforward_addCommGrpCat.{u, 0} B
  have := SmallEtale.hasWeakSheafify_over_addCommGrpCat.{u, 0} B
  let A := AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ m)))
  have : Finite A := inferInstanceAs (Finite (ULift.{u + 1} (ZMod (ℓ ^ m))))
  let C := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A
  let K := ((etaleAbelianDirectImage.{u, 0} f).rightDerived q).obj C
  have hScomp : ∀ V : S.Opens, IsCompact (V : Set S) →
      (irreducibleComponents V).Finite := fun V _ =>
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hlc : Stacks.ConstantSheaf.IsLocallyConstant X.smallEtaleTopology C := by
    have := isFiniteLocallyConstant_constantSheaf_smallEtale X A
    infer_instance
  have hset := isFiniteLocallyConstant_of_finite_etaleStalk_of_bijective_specializationMap B S
    hS hScomp (forgetSheafTransport B S hS K)
    (fun s => finite_etaleStalk_transport B S hS K s
      (finite_smallEtaleStalkAb_rightDerived_constantSheaf_of_isProper f hdim s A q))
    (fun s σ => by
      rw [geometricSpecialization_eq_ofPoint B S hS σ]
      exact bijective_specializationMapOnStalks_transport B S hS K s σ.point
        (isIso_smallEtaleSpecializationStalkAb_app_rightDerived_of_smooth_of_isProper B S
          hS s σ.point hX f C hlc
          (fun x a => constantSheaf_zmodPow_stalk_torsion ℓ m
            (Stacks.EtaleCohomology.isUnit_natCast_of_hom f hℓ) x a) q))
  let e := SmallEtale.sheafEquiv B S hS AddCommGrpCat.{u + 1}
  have := Stacks.ConstantSheaf.isFiniteLocallyConstant_of_forget _ (e.inverse.obj K) hset
  have h := (SmallEtale.isFiniteLocallyConstant_abelian_sheafEquiv_functor_iff B S hS
    (e.inverse.obj K)).2 inferInstance
  exact Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ (e.counitIso.app K) (hF := h)

include hdim in
/-- **`Rᵠ f_*(ℤ/ℓᵐ)` is locally constant of finite type as a sheaf of `ℤ/ℓᵐ`-modules**, for `f` proper and smooth with
fibres of dimension at most one over a Noetherian base on which the prime `ℓ` is invertible. -/
theorem isFiniteTypeLocallyConstant_rightDerivedConstantUnit_zmodPow (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ m)) S.smallEtaleTopology
      (rightDerivedConstantUnit f q (ZMod (ℓ ^ m))) := by
  have h := isFiniteLocallyConstant_rightDerived_zmodPow f hdim ℓ m q hℓ
  have : ∀ U : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over U) AddCommGrpCat.{u + 1} :=
    fun U => (Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} (S.smallEtaleTopology.over U)).1
  have : ∀ U : S.Etale, (S.smallEtaleTopology.over U).PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ m))) AddCommGrpCat.{u + 1}) := fun U =>
    Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} (ZMod (ℓ ^ m)) _
  have : ∀ U : S.Etale, (S.smallEtaleTopology.over U).HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ m))) AddCommGrpCat.{u + 1}) := fun U =>
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} (ZMod (ℓ ^ m)) _
  have : S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ m))) AddCommGrpCat.{u + 1}) :=
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} (ZMod (ℓ ^ m)) _
  exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_of_isFiniteLocallyConstant_forget₂_zmod
    (ℓ ^ m) _ _ (Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _
      (rightDerivedConstantUnitForgetIso f q (ZMod (ℓ ^ m))).symm (hF := h))

end General

/-! ## The base `U` and the family `E → U` -/

variable (k : Type u) [Field k]

/-- The base `U = Spec k[A, B][1/(4A³ + 27B²)]` of the universal curve, as a scheme. -/
abbrev UBase : Scheme.{u} := Spec (.of (Coord k))

/-- **The fibres of `E → U` have dimension at most one** (the port's
`topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension`, `E → U` being smooth of relative dimension one). -/
theorem fiberDim_toU (h2 : (2 : k) ≠ 0) (t : UBase k) : topologicalKrullDim ((toU k).fiber t) ≤ 1 := by
  have := smoothOfRelativeDimension_toU k h2
  exact_mod_cast topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension 1 (toU k) t

instance isNoetherianRing_coord : IsNoetherianRing (Coord k) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (disc k)) (Coord k) inferInstance

instance isNoetherian_UBase : IsNoetherian (UBase k) := inferInstance

/-- **`ℓ` is invertible on `U`** when it is invertible in `k`. -/
theorem isUnit_ell_U (ℓ : ℕ) (hℓ : (ℓ : k) ≠ 0) : IsUnit ((ℓ : ℕ) : Γ(UBase k, ⊤)) := by
  rw [natCast_ΓSpec]
  refine IsUnit.map _ ?_
  have : ((ℓ : ℕ) : Coord k) = algebraMap k (Coord k) ℓ := (map_natCast _ _).symm
  rw [this]
  exact (isUnit_iff_ne_zero.2 hℓ).map _

/-- **Every `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)` is locally constant of finite type**, for `2 ≠ 0` and `ℓ ≠ 0` in `k`. -/
theorem isFiniteTypeLocallyConstant_R_toU (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (n q : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ (n + 1))) (UBase k).smallEtaleTopology
      (rightDerivedConstantUnit (toU k) q (ZMod (ℓ ^ (n + 1)))) := by
  have := isProper_toU k
  have : Smooth (toU k) := (smooth_isProper_toU k h2).1
  exact isFiniteTypeLocallyConstant_rightDerivedConstantUnit_zmodPow (toU k) (fiberDim_toU k h2) ℓ (n + 1) q
    (isUnit_ell_U k ℓ hℓ)

/-! ## `U` is connected -/

/-- `4A³ + 27B² ≠ 0` in `k[A, B]`, for every field `k`: its values at `(1, 0)` and `(0, 1)` are `4` and `27`, and
`28 − 27 = 1`. -/
theorem disc_ne_zero : disc k ≠ 0 := by
  intro h
  have h4 : (4 : k) = 0 := by
    have := congrArg (MvPolynomial.eval ![1, 0]) h
    simpa [disc] using this
  have h27 : (27 : k) = 0 := by
    have := congrArg (MvPolynomial.eval ![0, 1]) h
    simpa [disc] using this
  have : (1 : k) = 7 * 4 - 27 := by norm_num
  rw [h4, h27] at this
  simp at this

instance isDomain_coord : IsDomain (Coord k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Coord k) (M := Submonoid.powers (disc k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (disc_ne_zero k))

/-- **`U` is connected**: `k[A, B][1/Δ]` is a domain, so `Spec` of it is irreducible. -/
instance connectedSpace_UBase : ConnectedSpace (UBase k) :=
  connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ _).isConnected

/-! ## The `π₁(U, x̄)`-modules `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)` (Tag 0DV5 (3)) -/

/-- The big étale site containing `U`. -/
abbrev siteU : BigEtaleSite.{u} := BigEtaleSite.containing (UBase k)

/-- `U` as an object of `siteU`. -/
abbrev UObj : (siteU k).Scheme := (siteU k).obj (UBase k) (BigEtaleSite.contains_containing _)

instance connectedSpace_UObj : ConnectedSpace (UObj k).obj := connectedSpace_UBase k

theorem neZero_pow_succ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : NeZero (ℓ ^ (n + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

attribute [local instance] neZero_pow_succ

/-- **The monodromy module**: `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)`, a finite type locally constant sheaf of `ℤ/ℓⁿ⁺¹`-modules on `U_ét`
(`isFiniteTypeLocallyConstant_R_toU`), read through Tag 0DV5 (3) on Mathlib's site
(`AlgebraicGeometry.finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite`) as a finite `ℤ/ℓⁿ⁺¹`-module with a
continuous action of `π₁(U, x̄)`. -/
def monodromyModule (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (n q : ℕ)
    (x : GeometricPoint (UBase k)) :
    Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (n + 1)))
      (EtaleFundamentalGroup (UBase k) x) :=
  (finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (siteU k) (UObj k) x
    (ZMod (ℓ ^ (n + 1)))).functor.obj
    ⟨rightDerivedConstantUnit (toU k) q (ZMod (ℓ ^ (n + 1))), isFiniteTypeLocallyConstant_R_toU k h2 ℓ hℓ n q⟩

/-- **The stalk of `Rᵠ toU_*(ℤ/ℓⁿ⁺¹)` at a geometric point `x̄` of `U` is `Hᵠ(E_x̄, ℤ/ℓⁿ⁺¹)`**, `E_x̄ = E ×_U Spec Ω` the
geometric fibre (proper base change, Tag 0DDF (1), the port's `etaleAbelianSheafFiberRightDerivedDirectImageIsoOfIsProper`;
`E → U` is proper by `isProper_toU`). -/
def stalkIsoFibreCohomology (ℓ : ℕ) [Fact ℓ.Prime] (n q : ℕ) (x : GeometricPoint (UBase k)) :
    letI := hasExt_sheaf_smallEtale_succ (pullback (toU k) x.hom)
    (((Scheme.pointSmallEtale x.hom).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (((etaleAbelianDirectImage.{u, 0} (toU k)).rightDerived q).obj
        ((constantSheaf (E k).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1))))))) ≅
    AddCommGrpCat.of (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0} (pullback.fst (toU k) x.hom)).obj
      ((constantSheaf (E k).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1))))))) q) :=
  haveI := isProper_toU k
  haveI : Finite (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1))))) :=
    inferInstanceAs (Finite (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))))
  etaleAbelianSheafFiberRightDerivedDirectImageIsoOfIsProper (toU k) x.hom _
    (Stacks.Torsion.torsionSheafProperty_constantSheaf _ _) q

/-! ## Matrices of a finite continuous module, and open kernels -/

section Levels

variable {Λ : Type} [CommRing Λ] {G : Type (u + 1)} [Group G] [TopologicalSpace G]

/-- **The action of `G` on a finite type continuous `Λ`-module, in a basis**: `g ↦` the matrix of `ρ(g)`. -/
def levelRep (M : Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G) {r : ℕ}
    (b : Module.Basis (Fin r) Λ M.obj.obj.obj.V) : G →* GL (Fin r) Λ :=
  MonoidHom.toHomUnits ((LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp
    ((ModuleCat.endRingEquiv M.obj.obj.obj.V).toMonoidHom.comp M.obj.obj.obj.ρ))

theorem levelRep_apply (M : Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G) {r : ℕ}
    (b : Module.Basis (Fin r) Λ M.obj.obj.obj.V) (g : G) :
    ((levelRep M b g : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) =
      LinearMap.toMatrix b b (M.obj.obj.obj.ρ g).hom := rfl

/-- **The kernel of `levelRep` is open**: it contains the open normal subgroup acting trivially
(`Stacks.GroupCohomology.exists_isOpen_normal_subgroup_ρ_eq_one_finiteType`, the finite type hypothesis). -/
theorem isOpen_ker_levelRep [IsTopologicalGroup G]
    (M : Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G) {r : ℕ}
    (b : Module.Basis (Fin r) Λ M.obj.obj.obj.V) : IsOpen ((levelRep M b).ker : Set G) := by
  obtain ⟨H, -, hH, hρ⟩ := Stacks.GroupCohomology.exists_isOpen_normal_subgroup_ρ_eq_one_finiteType Λ G M
  refine Subgroup.isOpen_mono (fun g hg => ?_) hH
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [levelRep_apply, hρ g hg]
  exact LinearMap.toMatrix_id b

end Levels

/-! ## Compatible levels and the `ℓ`-adic representation -/

section Passage

variable (ℓ : ℕ) [Fact ℓ.Prime] {G : Type (u + 1)} [Group G] [TopologicalSpace G]

/-- Reduction `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹`. -/
abbrev levelCast (n : ℕ) : ZMod (ℓ ^ (n + 1 + 1)) →+* ZMod (ℓ ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))

/-- **A trivialization of a tower of finite continuous modules** (named input). `G`-equivariant additive transitions
`Tₙ : Mₙ₊₁ → Mₙ` and `ℤ/ℓⁿ⁺¹`-linear coordinates `cₙ : Mₙ ≃ (ℤ/ℓⁿ⁺¹)ʳ` under which `Tₙ` is reduction mod `ℓⁿ⁺¹`.
For `Mₙ = R¹toU_*(ℤ/ℓⁿ⁺¹)` this is: the stalk `H¹(E_x̄, ℤ/ℓⁿ⁺¹)` is free of rank `r = 2`, and the maps induced by
`ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹` are the reductions. -/
structure LevelTrivialization
    (M : ∀ n : ℕ, Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (n + 1))) G)
    (r : ℕ) where
  /-- The transitions. -/
  T : ∀ n, (M (n + 1)).obj.obj.obj.V →+ (M n).obj.obj.obj.V
  /-- They commute with `G`. -/
  equivariant : ∀ n (g : G) y,
    T n (((M (n + 1)).obj.obj.obj.ρ g).hom y) = ((M n).obj.obj.obj.ρ g).hom (T n y)
  /-- The coordinates. -/
  c : ∀ n, (M n).obj.obj.obj.V ≃ₗ[ZMod (ℓ ^ (n + 1))] (Fin r → ZMod (ℓ ^ (n + 1)))
  /-- The transitions are reduction in the coordinates. -/
  reduce : ∀ n y i, c n (T n y) i = levelCast ℓ n (c (n + 1) y i)

namespace LevelTrivialization

variable {ℓ}
variable {M : ∀ n : ℕ, Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (n + 1))) G}
  {r : ℕ} (τ : LevelTrivialization ℓ M r)

/-- The basis of `Mₙ` given by the coordinates. -/
def basis (n : ℕ) : Module.Basis (Fin r) (ZMod (ℓ ^ (n + 1))) (M n).obj.obj.obj.V :=
  Module.Basis.ofEquivFun (τ.c n)

omit [Fact ℓ.Prime] in
/-- The transitions carry basis vectors to basis vectors. -/
theorem T_basis (n : ℕ) (j : Fin r) : τ.T n (τ.basis (n + 1) j) = τ.basis n j := by
  apply (τ.c n).injective
  funext i
  rw [τ.reduce]
  simp only [basis, Module.Basis.ofEquivFun, Module.Basis.coe_ofRepr, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    Finsupp.linearEquivFunOnFinite_single, Pi.single_apply]
  split_ifs <;> simp only [map_one, map_zero]

omit [Fact ℓ.Prime] in
/-- **The level matrices are compatible**: `ρₙ₊₁(g)` reduces to `ρₙ(g)`. -/
theorem levelRep_compat (n : ℕ) (g : G) :
    Matrix.GeneralLinearGroup.map (levelCast ℓ n) (levelRep (M (n + 1)) (τ.basis (n + 1)) g) =
      levelRep (M n) (τ.basis n) g := by
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, levelRep_apply, LinearMap.toMatrix_apply]
  have h1 : ∀ y, (τ.basis n).repr y i = τ.c n y i := fun y => by simp [basis]
  have h2 : ∀ y, (τ.basis (n + 1)).repr y i = τ.c (n + 1) y i := fun y => by simp [basis]
  rw [h1, h2, ← τ.reduce, τ.equivariant, T_basis]

include τ in
omit [Fact ℓ.Prime] in
/-- **A trivialization pins the orders**: `#Mₙ = ℓ^{(n+1) r}`. For `R¹toU_*(ℤ/ℓⁿ⁺¹)` in rank 2 this is
`#H¹(E_x̄, ℤ/ℓⁿ⁺¹) = ℓ^{2(n+1)}`, so `R1FreeRankTwo` is a statement about the cohomology of the fibres, not a
formality (it fails for the zero module). -/
theorem natCard_level (n : ℕ) : Nat.card (M n).obj.obj.obj.V = (ℓ ^ (n + 1)) ^ r := by
  rw [Nat.card_congr (τ.c n).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

end LevelTrivialization

/-- **One continuous `ℓ`-adic representation from a trivialized tower**: the level representations `levelRep (M n)`
in the bases of `τ` have open kernels (`isOpen_ker_levelRep`) and are compatible (`levelRep_compat`), so by
`lAdicPassage_of_isTopologicalGroup` they are the reductions of one continuous `σ : G →* GL_r(ℚ_ℓ)` with entries in
`ℤ_ℓ`. -/
theorem exists_lAdic_of_levelTrivialization [IsTopologicalGroup G]
    {M : ∀ n : ℕ, Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (n + 1))) G}
    {r : ℕ} (τ : LevelTrivialization ℓ M r) :
    ∃ σ : G →* GL (Fin r) ℚ_[ℓ], Continuous σ ∧
      ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j‖ ≤ 1,
        ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
          (levelRep (M n) (τ.basis n) g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j :=
  lAdicPassage_of_isTopologicalGroup ℓ G r (fun n => levelRep (M n) (τ.basis n))
    (fun n => isOpen_ker_levelRep (M n) (τ.basis n)) (fun n g => τ.levelRep_compat n g)

end Passage

/-! ## The monodromy representation of `E → U` -/

/-- **`H¹` of the fibres is free of rank two, compatibly in `n`** (named input): a trivialization of the tower of
`π₁(U, x̄)`-modules `R¹toU_*(ℤ/ℓⁿ⁺¹)` in rank 2. -/
def R1FreeRankTwo (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (x : GeometricPoint (UBase k)) :
    Prop :=
  Nonempty (LevelTrivialization ℓ (fun n => monodromyModule k h2 ℓ hℓ n 1 x) 2)

/-- **The `ℓ`-adic monodromy representation of the universal curve**: granted `R1FreeRankTwo`, there is a continuous
`ρ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with entries in `ℤ_ℓ` whose reduction mod `ℓⁿ⁺¹` is the action of `π₁(U, x̄)` on
`R¹toU_*(ℤ/ℓⁿ⁺¹)` (Tag 0DV5 (3)) in the bases of the trivialization, for every `n`. -/
theorem exists_monodromy_rep (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (x : GeometricPoint (UBase k)) (τ : LevelTrivialization ℓ (fun n => monodromyModule k h2 ℓ hℓ n 1 x) 2) :
    ∃ σ : EtaleFundamentalGroup (UBase k) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
        ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
          (levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n) g :
            Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j :=
  exists_lAdic_of_levelTrivialization ℓ τ

/-- **The monodromy representation is unique**: two continuous lifts with `ℤ_ℓ` entries of the same level actions are
equal (`lAdicPassage_unique`). -/
theorem monodromy_rep_unique (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (x : GeometricPoint (UBase k)) (τ : LevelTrivialization ℓ (fun n => monodromyModule k h2 ℓ hℓ n 1 x) 2)
    (σ σ' : EtaleFundamentalGroup (UBase k) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j)
    (hσ' : ∀ g i j, ∃ h : ‖(σ' g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ' g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j) :
    σ = σ' :=
  lAdicPassage_unique (fun n => levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n)) σ σ' hσ hσ'

/-! ## Frobenius traces (named) -/

/-- The structure morphism `U ⟶ Spec k`. -/
abbrev UToSpec : UBase k ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (Coord k)))

instance : LocallyOfFiniteType (UToSpec k) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- Evaluation `k[A, B][1/Δ] → κ(y)` at a point `y` of `U`. -/
def evalAt (y : UBase k) : Coord k →+* (UBase k).residueField y :=
  ((Scheme.ΓSpecIso (.of (Coord k))).inv ≫ (UBase k).evaluation ⊤ y trivial).hom

/-- The fibre of the universal curve at a point `y` of `U`: `y² = x³ + A(y) x + B(y)` over `κ(y)`. -/
def curveAtPoint (y : UBase k) : WeierstrassCurve ((UBase k).residueField y) := (univCurve k).map (evalAt k y)

/-- **Frobenius traces of the monodromy** (named input): for `U` over `𝔽_p` and `σ : π₁(U, x̄) → GL₂(ℚ_ℓ)`, the trace of
`σ` at the geometric Frobenius `F_y` (the port's `geometricFrobeniusFamily`) of every closed point `y` is
`a_{E_y} = #κ(y) + 1 − #E_y(κ(y))`. -/
def MonodromyFrobeniusTrace (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (x : GeometricPoint (UBase (ZMod p)))
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ]) : Prop :=
  ∀ y : closedPoints (UBase (ZMod p)),
    (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).trace =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ℚ_[ℓ])

end RH.WeilFamily
