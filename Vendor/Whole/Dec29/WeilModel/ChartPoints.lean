import Vendor.FLT.Definitions.Def_AlgebraicCurve_CurveModelConstruction

/-!
# Field-valued points of the FLT tree's glued curve, chart by chart

The FLT tree's curve `glued K t` (`Vendor/FLT/Definitions/Def_AlgebraicCurve_CurveModelConstruction`) is the pushout of
`X₀ = Spec A`, `A` the integral closure of `K[t]`, and `X∞ = Spec B`, `B` the integral closure of `K[t⁻¹]`, along
`Spec A[1/t] = Spec B[1/t⁻¹]`. A point of `glued` with values in a field `E` over `K` is a single point with a residue
embedding, so it lies in `X₀` or in `X∞`, and the points of `X∞` outside `X₀` are those where `t⁻¹` vanishes
(FLT's `ιInf_mem_range_ι₀_iff`). Hence

`glued(E) = Hom_K(A, E) ⊔ {ψ ∈ Hom_K(B, E) | ψ(t⁻¹) = 0}`.

* **`chartPoint_bijective`**: the map `Hom_K(A, E) ⊕ {ψ : B →ₐ[K] E // ψ t⁻¹ = 0} → glued(E)`, `φ ↦ Spec φ ≫ ι₀`,
  `ψ ↦ Spec ψ ≫ ι∞`, is a bijection; `gluedPointsEquiv` the equivalence.

No hypothesis on `K`, `L` or `t` beyond `t ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicCurve.CurveModel

namespace RH.WeilModel

universe u

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
variable (E : Type u) [Field E] [Algebra K E]

/-- The `E`-valued points of `glued K t` over `K`. -/
abbrev GluedPoints : Type u :=
  {g : Spec (.of E) ⟶ glued K t // g ≫ gluedToBase K t = Spec.map (CommRingCat.ofHom (algebraMap K E))}

/-- The `E`-points of the chart at infinity where `t⁻¹` vanishes. -/
abbrev InfPoints : Type u :=
  {ψ : chartRing K ({t⁻¹} : Set L) →ₐ[K] E // ψ (tInvChart K t) = 0}

variable {K t E}

/-- A `K`-algebra map from a chart ring gives a point over `K`. -/
theorem specMap_comp_toBase {R : Type u} [CommRing R] [Algebra K R] (φ : R →ₐ[K] E) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K E)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  exact φ.commutes c

variable (K t E) in
/-- The chart map `Hom_K(A, E) ⊕ {ψ : B →ₐ[K] E // ψ t⁻¹ = 0} → glued(E)`. -/
def chartPoint : (chartRing K ({t} : Set L) →ₐ[K] E) ⊕ InfPoints K t E → GluedPoints K t E
  | .inl φ => ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ι₀ K t, by
      rw [Category.assoc, ι₀_gluedToBase, specMap_comp_toBase]⟩
  | .inr ψ => ⟨Spec.map (CommRingCat.ofHom ψ.1.toRingHom) ≫ ιInf K t, by
      rw [Category.assoc, ιInf_gluedToBase, specMap_comp_toBase]⟩

/-- The point of `Spec B` cut out by `ψ : B → E` is the prime `ker ψ`. -/
theorem mem_specMap_point_iff {R : Type u} [CommRing R] (ψ : R →+* E) (r : R) (x : Spec (.of E)) :
    r ∈ ((Spec.map (CommRingCat.ofHom ψ)).base x).asIdeal ↔ ψ r = 0 := by
  change ψ r ∈ x.asIdeal ↔ _
  have := x.isPrime
  rw [Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot]

/-- A morphism `Spec E ⟶ Spec R` is `Spec` of a ring map. -/
theorem exists_specMap {R : Type u} [CommRing R] (h : Spec (.of E) ⟶ Spec (.of R)) :
    ∃ ψ : R →+* E, h = Spec.map (CommRingCat.ofHom ψ) :=
  ⟨(Spec.preimage h).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩

/-- The ring map of a point over `K` is a `K`-algebra map. -/
theorem commutes_of_specMap {R : Type u} [CommRing R] [Algebra K R] (ψ : R →+* E)
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K E))) (c : K) : ψ (algebraMap K R c) = algebraMap K E c := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
  have h' := congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of E => f.hom c) (Spec.map_injective h)
  simpa using h'

/-- **The chart decomposition of the `E`-points of the glued curve.** -/
theorem chartPoint_bijective : Function.Bijective (chartPoint K t E) := by
  have hmono₀ : Mono (ι₀ K t) := inferInstance
  have hmonoInf : Mono (ιInf K t) := inferInstance
  constructor
  · rintro (φ₁ | ⟨ψ₁, hψ₁⟩) (φ₂ | ⟨ψ₂, hψ₂⟩) h <;> simp only [chartPoint, Subtype.mk.injEq] at h
    · rw [cancel_mono] at h
      have h' := Spec.map_injective h
      congr 1
      ext a
      exact congrArg (fun f : CommRingCat.of _ ⟶ CommRingCat.of E => f.hom a) h'
    · exfalso
      have hx := congrArg (fun g : Spec (.of E) ⟶ glued K t => g.base default) h
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hx
      have hmem : (ιInf K t).base ((Spec.map (CommRingCat.ofHom ψ₂.toRingHom)).base default) ∈
          Set.range (ι₀ K t).base := ⟨_, hx⟩
      rw [ιInf_mem_range_ι₀_iff, mem_specMap_point_iff] at hmem
      exact hmem hψ₂
    · exfalso
      have hx := congrArg (fun g : Spec (.of E) ⟶ glued K t => g.base default) h
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hx
      have hmem : (ιInf K t).base ((Spec.map (CommRingCat.ofHom ψ₁.toRingHom)).base default) ∈
          Set.range (ι₀ K t).base := ⟨_, hx.symm⟩
      rw [ιInf_mem_range_ι₀_iff, mem_specMap_point_iff] at hmem
      exact hmem hψ₁
    · rw [cancel_mono] at h
      have h' := Spec.map_injective h
      congr 2
      ext a
      exact congrArg (fun f : CommRingCat.of _ ⟶ CommRingCat.of E => f.hom a) h'
  · rintro ⟨g, hg⟩
    have hsub : ∀ {Y : Scheme.{u}} (f : Y ⟶ glued K t), g.base default ∈ Set.range f.base →
        Set.range g.base ⊆ Set.range f.base := by
      intro Y f hf z hz
      obtain ⟨y, rfl⟩ := hz
      rwa [Subsingleton.elim y default]
    by_cases h₀ : g.base default ∈ Set.range (ι₀ K t).base
    · set h := IsOpenImmersion.lift (ι₀ K t) g (hsub _ h₀) with hh
      have hfac : h ≫ ι₀ K t = g := IsOpenImmersion.lift_fac _ _ _
      obtain ⟨φ, hφ⟩ := exists_specMap h
      have hc : ∀ c : K, φ (algebraMap K _ c) = algebraMap K E c := by
        refine commutes_of_specMap φ ?_
        rw [← hφ, ← ι₀_gluedToBase, ← Category.assoc, hfac, hg]
      refine ⟨.inl { toRingHom := φ, commutes' := hc }, Subtype.ext ?_⟩
      change Spec.map (CommRingCat.ofHom φ) ≫ ι₀ K t = g
      rw [← hφ, hfac]
    · have hInf := (mem_range_ι₀_or_mem_range_ιInf K t (g.base default)).resolve_left h₀
      set h := IsOpenImmersion.lift (ιInf K t) g (hsub _ hInf) with hh
      have hfac : h ≫ ιInf K t = g := IsOpenImmersion.lift_fac _ _ _
      obtain ⟨ψ, hψ⟩ := exists_specMap h
      have hc : ∀ c : K, ψ (algebraMap K _ c) = algebraMap K E c := by
        refine commutes_of_specMap ψ ?_
        rw [← hψ, ← ιInf_gluedToBase, ← Category.assoc, hfac, hg]
      have hz : ψ (tInvChart K t) = 0 := by
        by_contra hne
        apply h₀
        rw [← hfac, Scheme.Hom.comp_base, TopCat.comp_app, ιInf_mem_range_ι₀_iff, hψ, mem_specMap_point_iff]
        exact hne
      refine ⟨.inr ⟨{ toRingHom := ψ, commutes' := hc }, hz⟩, Subtype.ext ?_⟩
      change Spec.map (CommRingCat.ofHom ψ) ≫ ιInf K t = g
      rw [← hψ, hfac]

variable (K t E) in
/-- **`glued(E) ≃ Hom_K(A, E) ⊕ {ψ : B →ₐ[K] E // ψ t⁻¹ = 0}`.** -/
def gluedPointsEquiv : (chartRing K ({t} : Set L) →ₐ[K] E) ⊕ InfPoints K t E ≃ GluedPoints K t E :=
  Equiv.ofBijective _ chartPoint_bijective

end RH.WeilModel
