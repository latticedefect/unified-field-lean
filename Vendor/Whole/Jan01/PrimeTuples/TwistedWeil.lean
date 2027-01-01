import Vendor.Whole.Jan01.PrimeTuples.FamilyCover
import Vendor.Whole.Jan01.PrimeTuples.FrobeniusLift
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension
import Vendor.FLT.Theorems.Thm_Submodule_span_fixedPoints_semilinear_eq_top

/-!
# The twisted Weil bound on the family cover, for every `Q`

Step 2e of `dag/plans/2027-01-01_prime_tuples_every_degree.md`. Let `k` be a finite field with `Q` elements, `K = k̄`,
`M = familyCover k g` the splitting field of `∏ᵢ (gᵢ(X) + t)` over `K(t)`, `ψ` a Frobenius lift of `t ↦ t^Q` with `ψ(ρ) = ρ^Q`
on the roots, and `τ` in the Galois group. The twisted count `N_τ = #{W : ψ^* W = τ W}` is `Q + 1` up to `2 g_M √Q`
(`twisted_weil`), for every `Q`, not only `Q = q²` (`chebotarev_twisted`).

* `N_τ = #Fix((ψ ∘ τ)^*)` and `φ = ψ ∘ τ` is again a Frobenius endomorphism (`ChebotarevTwisted`).
* **A model of `(M, φ)` over `k`** (`descent`). `μ = φ⁻¹ ∘ (·)^Q` is additive and `c ↦ c^Q`-semilinear, and on a root
  `μ(ρ) = τ⁻¹ρ`, since `φ(τ⁻¹ρ) = ψ(ρ) = ρ^Q`. So `μ` preserves the span `W` of the roots over the field `k_d ⊆ K` with
  `Q^d` elements, `d` the order of `τ`, and `μ^d = 1` there; `Gal(k_d / k) = ⟨Frob⟩` acts on `W` by `Frob^i ↦ μ^i`, and
  Galois descent (FLT's `Submodule.span_fixedPoints_semilinear_eq_top`) writes every root as a `k_d`-combination of finitely
  many `μ`-fixed `s ∈ W`, i.e. `φ s = s^Q`. No commutation of `ψ` with the Galois group is needed.
* **Weil on the model** (`weil_of_model`). `F₀ = k(t)(S)` is finite over `k(t)` (every element of `W` is integral over
  `k⟮t⟯`: the roots are roots of `gᵢ + t`), so it is a curve over `k` (P2M `isCurveOver_of_transcendental_of_perfectField`),
  finitely generated, with `K · F₀ = M` and `φ = (·)^Q` on `F₀`. The record's zeta rationality
  (`AlgebraicCurve.exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension`) and Riemann hypothesis
  (`AlgebraicCurve.norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq`), both in the geometric genus `g_M`, give
  `#Fix(φ^*) = Q + 1 − Σ z` over at most `2 g_M` roots `z` with `‖z‖ = √Q`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace TwistedWeil

section Descent

variable {F K M : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [Field M] [Algebra K M]
  [Algebra F M] [IsScalarTower F K M]

omit [Algebra F K] [IsScalarTower F K M] in
/-- `(x + y)^Q = x^Q + y^Q` in `M`, `Q = #F`. -/
theorem add_pow_card (x y : M) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F :=
  map_add (FiniteField.frobeniusAlgHom F M) x y

omit [Fintype F] in
/-- The `K`-span of elements integral over an intermediate field `E` of `M / F` is integral over `E`, when `K / F` is
integral. -/
theorem isIntegral_of_mem_span [Algebra.IsIntegral F K] (E : IntermediateField F M) (R : Set M)
    (hR : ∀ r ∈ R, IsIntegral E r) {x : M} (hx : x ∈ Submodule.span K R) : IsIntegral E x := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact hR z hz
  | zero => exact isIntegral_zero
  | add z w _ _ hz hw => exact hz.add hw
  | smul c z _ hz =>
    rw [Algebra.smul_def]
    refine IsIntegral.mul ?_ hz
    have hc : IsIntegral F (algebraMap K M c) := by
      have := (Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F K M)
      simpa using this
    exact hc.tower_top

/-- **Frobenius descent for a finite set permuted up to Frobenius.** Let `φ` be a `Q`-Frobenius endomorphism of `M / K`,
`K` algebraically closed, and `R` a finite set of elements with `φ (π r) = r^Q` for a map `π` of `R` into itself with
`π^d = 1` on `R`. Then every `r ∈ R` is a `K`-linear combination of finitely many elements `s` of the `K`-span of `R` with
`φ s = s^Q`.

The map `μ = φ⁻¹ ∘ (·)^Q` is additive and `c ↦ c^Q`-semilinear, and `μ = π` on `R`; on the span `W` of `R` over the field
`k_d ⊆ K` with `Q^d` elements it has order dividing `d`, so `Gal(k_d / F) = ⟨Frob⟩` acts on `W` by `Frob^i ↦ μ^i`, and
Galois descent (`Submodule.span_fixedPoints_semilinear_eq_top`) spans `W` over `k_d` by its `μ`-fixed vectors. -/
theorem descent [IsAlgClosed K] (φ : M →ₐ[K] M)
    (hφ : AlgebraicCurve.IsFrobeniusEndo (Fintype.card F) φ)
    (R : Finset M) (π : M → M) (hπR : ∀ r ∈ R, π r ∈ R) (d : ℕ) (hd : 0 < d)
    (hπd : ∀ r ∈ R, π^[d] r = r) (hφπ : ∀ r ∈ R, φ (π r) = r ^ Fintype.card F) :
    ∃ S : Finset M, (∀ s ∈ S, φ s = s ^ Fintype.card F) ∧
      (∀ s ∈ S, s ∈ Submodule.span K (R : Set M)) ∧
      ∀ r ∈ R, r ∈ Submodule.span K (S : Set M) := by
  classical
  set Q := Fintype.card F with hQ
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : NeZero d := ⟨hd.ne'⟩
  let L := FiniteField.Extension F (ringChar F) d
  let ι : L →ₐ[F] K := IsAlgClosed.lift
  letI : Algebra L M := ((algebraMap K M).comp ι.toRingHom).toAlgebra
  have hsmulL : ∀ (l : L) (x : M), l • x = algebraMap K M (ι l) * x := fun l x => Algebra.smul_def l x
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap F M c = algebraMap K M (ι (algebraMap F L c))
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  -- `μ = φ⁻¹ ∘ (·)^Q`
  let μ : M → M := hφ.frobNorm
  have hμ : ∀ x, φ (μ x) = x ^ Q := hφ.map_frobNorm
  have hμ_eq : ∀ x y, φ y = x ^ Q → μ x = y := fun x y h =>
    φ.toRingHom.injective (by
      show φ (μ x) = φ y
      rw [hμ, h])
  have hμadd : ∀ x y, μ (x + y) = μ x + μ y := fun x y =>
    hμ_eq _ _ (by rw [map_add, hμ, hμ, add_pow_card])
  let μA : AddMonoid.End M := AddMonoidHom.mk' μ hμadd
  have hμA : ∀ j x, (μA ^ j) x = μ^[j] x := fun j x => by rw [AddMonoid.End.coe_pow]; rfl
  have hμsmul : ∀ (l : L) (x : M), μ (l • x) = (l ^ Q) • μ x := fun l x => hμ_eq _ _ (by
    rw [hsmulL, hsmulL, map_mul, φ.commutes, hμ, map_pow, map_pow, mul_pow])
  have hiter_smul : ∀ j (l : L) (x : M), μ^[j] (l • x) = (l ^ (Q ^ j)) • μ^[j] x := by
    intro j
    induction j with
    | zero => intro l x; simp
    | succ j ih =>
      intro l x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hμsmul, ih, ← pow_mul, pow_succ']
  have hμR : ∀ r ∈ R, μ r = π r := fun r hr => hμ_eq _ _ (hφπ r hr)
  have hiterR : ∀ j, ∀ r ∈ R, μ^[j] r = π^[j] r ∧ π^[j] r ∈ R := by
    intro j
    induction j with
    | zero => intro r hr; exact ⟨rfl, hr⟩
    | succ j ih =>
      intro r hr
      obtain ⟨h1, h2⟩ := ih (π r) (hπR r hr)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hμR r hr]
      exact ⟨h1, h2⟩
  -- `W = span_{k_d} R`, preserved by `μ`
  let W : Submodule L M := Submodule.span L (R : Set M)
  have hμW : ∀ x ∈ W, μ x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz => rw [hμR z hz]; exact Submodule.subset_span (hπR z hz)
    | zero => rw [show μ 0 = 0 from map_zero μA]; exact zero_mem _
    | add z w _ _ hz hw => rw [hμadd]; exact add_mem hz hw
    | smul l z _ hz => rw [hμsmul]; exact Submodule.smul_mem _ _ hz
  let μW : AddMonoid.End W :=
    { toFun := fun w => ⟨μ w, hμW w w.2⟩
      map_zero' := Subtype.ext (map_zero μA)
      map_add' := fun a b => Subtype.ext (hμadd a b) }
  have hμW_apply : ∀ j (w : W), ((μW ^ j) w : M) = μ^[j] w := by
    intro j
    rw [AddMonoid.End.coe_pow]
    induction j with
    | zero => intro w; rfl
    | succ j ih => intro w; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  -- `μ^d = 1` on `W`
  have hfinrank : Module.finrank F L = d := FiniteField.finrank_extension F (ringChar F) d
  have hLpow : ∀ l : L, l ^ (Q ^ d) = l := by
    intro l
    letI := Fintype.ofFinite L
    have hc : Fintype.card L = Q ^ d := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
    rw [← hc]
    exact FiniteField.pow_card l
  have hfixd : ∀ x ∈ W, μ^[d] x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz => rw [(hiterR d z hz).1, hπd z hz]
    | zero => rw [← hμA]; exact map_zero _
    | add z w _ _ hz hw => rw [← hμA, map_add, hμA, hμA, hz, hw]
    | smul l z _ hz => rw [hiter_smul, hz, hLpow]
  have hμd : μW ^ d = 1 := by
    refine AddMonoidHom.ext fun w => Subtype.ext ?_
    show ((μW ^ d) w : M) = (w : M)
    rw [hμW_apply]
    exact hfixd w w.2
  -- `Gal(k_d / F)` acts on `W` through `Frob^i ↦ μ^i`
  let fr : L ≃ₐ[F] L := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hfr : ∀ j (l : L), (fr ^ j) l = l ^ (Q ^ j) := fun j l => by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L
  let nn : (L ≃ₐ[F] L) → ℕ := fun σ => (Function.surjInv hbij.2 σ).1
  have hnn : ∀ σ, fr ^ nn σ = σ := fun σ => Function.surjInv_eq hbij.2 σ
  have hord : orderOf fr = d := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F L).trans hfinrank
  have hfo : IsOfFinOrder fr := isOfFinOrder_of_finite fr
  have hmod : ∀ i, μW ^ i = μW ^ (i % d) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod i d]
    rw [pow_add, pow_mul, hμd, one_pow, one_mul]
  have key : ∀ i j, fr ^ i = fr ^ j → μW ^ i = μW ^ j := fun i j h => by
    have h' := hfo.pow_eq_pow_iff_modEq.mp h
    rw [hord] at h'
    rw [hmod i, hmod j]
    exact congrArg (fun e => μW ^ e) h'
  let ρa : (L ≃ₐ[F] L) → W →+ W := fun σ => μW ^ nn σ
  have hρ_smul : ∀ (σ : L ≃ₐ[F] L) (a : L) (v : W), ρa σ (a • v) = σ a • ρa σ v := by
    intro σ a v
    apply Subtype.ext
    show ((μW ^ nn σ) (a • v) : M) = σ a • ((μW ^ nn σ) v : M)
    rw [hμW_apply, hμW_apply, Submodule.coe_smul, hiter_smul, ← hfr, hnn]
  have hρ_one : ∀ v : W, ρa 1 v = v := by
    intro v
    show (μW ^ nn 1) v = v
    rw [key (nn 1) 0 (by rw [hnn, pow_zero]), pow_zero]
    rfl
  have hρ_mul : ∀ (σ τ : L ≃ₐ[F] L) (v : W), ρa (σ * τ) v = ρa σ (ρa τ v) := by
    intro σ τ v
    show (μW ^ nn (σ * τ)) v = (μW ^ nn σ) ((μW ^ nn τ) v)
    rw [key (nn (σ * τ)) (nn σ + nn τ) (by rw [pow_add, hnn, hnn, hnn]), pow_add]
    rfl
  have hspan := Submodule.span_fixedPoints_semilinear_eq_top F L W ρa hρ_smul hρ_one hρ_mul
  -- the fixed vectors satisfy `φ s = s^Q`
  have hfixB : ∀ v : W, (∀ σ, ρa σ v = v) → φ (v : M) = (v : M) ^ Q := by
    intro v hv
    have h1 : (μW ^ nn fr) v = v := hv fr
    rw [key (nn fr) 1 (by rw [hnn, pow_one]), pow_one] at h1
    have h2 : μ v = v := congrArg Subtype.val h1
    have := hμ (v : M)
    rwa [h2] at this
  -- `k_d`-spans are `K`-spans
  have hLK : ∀ (s : Set M) (x : M), x ∈ Submodule.span L s → x ∈ Submodule.span K s := by
    intro s x hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact zero_mem _
    | add z w _ _ hz hw => exact add_mem hz hw
    | smul l z _ hz =>
      rw [hsmulL, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hz
  have hR' : ∀ r ∈ R, ∃ T : Finset M, (T : Set M) ⊆ W.subtype '' {v | ∀ σ, ρa σ v = v} ∧
      r ∈ Submodule.span L (T : Set M) := by
    intro r hr
    have h1 : (⟨r, Submodule.subset_span hr⟩ : W) ∈ Submodule.span L {v | ∀ σ, ρa σ v = v} := by
      rw [hspan]; exact Submodule.mem_top
    have h2 : r ∈ Submodule.span L (W.subtype '' {v | ∀ σ, ρa σ v = v}) := by
      rw [Submodule.span_image]; exact ⟨_, h1, rfl⟩
    exact Submodule.mem_span_finite_of_mem_span h2
  choose T hTsub hTmem using hR'
  refine ⟨R.attach.biUnion (fun r => T r.1 r.2), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨r, -, hsr⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨v, hv, rfl⟩ := hTsub r.1 r.2 hsr
    exact hfixB v hv
  · intro s hs
    obtain ⟨r, -, hsr⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨v, -, rfl⟩ := hTsub r.1 r.2 hsr
    exact hLK _ _ v.2
  · intro r hr
    refine Submodule.span_mono ?_ (hLK _ _ (hTmem r hr))
    intro s hs
    exact Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hs⟩

end Descent

section Model

variable {F K M : Type*} [Field F] [Fintype F] [Field K] [IsAlgClosed K] [Algebra F K] [Field M]
  [Algebra K M] [Algebra F M] [IsScalarTower F K M]

/-- **Weil for a Frobenius endomorphism with a model generated by `t` and `S`.** If `φ` is a `K`-endomorphism of the curve
`M / K` with `φ x = x^Q` on `t` and on a finite set `S` of elements integral over `F⟮t⟯`, `t` transcendental, and `t, S`
generate `M` over `K`, then `F₀ = F(t)(S)` is a curve over `F` with `K·F₀ = M` and `φ = (·)^Q` on it, and
`|#Fix(φ^*) − (Q + 1)| ≤ 2 g_M √Q` (the record's zeta rationality and Riemann hypothesis in the geometric genus). -/
theorem weil_of_model [AlgebraicCurve.IsCurveOver K M] (φ : M →ₐ[K] M) (hφi : φ.toRingHom.IsIntegral)
    (t : M) (htr : Transcendental K t) (hφt : φ t = t ^ Fintype.card F) (S : Finset M)
    (hS : ∀ s ∈ S, φ s = s ^ Fintype.card F)
    (hSint : ∀ s ∈ S, IsIntegral (IntermediateField.adjoin F ({t} : Set M)) s)
    (hgen : IntermediateField.adjoin K (insert t (S : Set M)) = ⊤) :
    |(Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)) : ℝ) -
        (Fintype.card F + 1)| ≤
      2 * AlgebraicCurve.genusFF K M * Real.sqrt (Fintype.card F) := by
  classical
  set Q := Fintype.card F with hQ
  let T : IntermediateField F M := IntermediateField.adjoin F {t}
  have htT : t ∈ T := IntermediateField.mem_adjoin_simple_self F t
  let E : IntermediateField T M := IntermediateField.adjoin T (S : Set M)
  have : FiniteDimensional T E := IntermediateField.finiteDimensional_adjoin (fun s hs => hSint s hs)
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  -- the twisted field `{x : φ x = x^Q}` contains `F(t)(S)`
  let B : Subfield M := RingHom.eqLocusField φ.toRingHom (FiniteField.frobeniusAlgHom F M).toRingHom
  have hB : ∀ x, x ∈ B ↔ φ x = x ^ Q := fun x => Iff.rfl
  have hBF : ∀ c : F, algebraMap F M c ∈ B := fun c => by
    rw [hB, IsScalarTower.algebraMap_apply F K M, φ.commutes, ← map_pow, ← map_pow, FiniteField.pow_card]
  have hTB : ∀ x ∈ T, x ∈ B := by
    intro x hx
    have hle : T ≤ B.toIntermediateField hBF :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hφt)
    exact hle hx
  have hEB : ∀ x ∈ E, φ x = x ^ Q := by
    intro x hx
    have hle : E ≤ B.toIntermediateField (K := T) (fun c => hTB c c.2) :=
      IntermediateField.adjoin_le_iff.mpr (fun s hs => hS s hs)
    exact hle hx
  -- the model `E = F(t)(S)`, a curve over `F`
  let x : E := ⟨t, E.algebraMap_mem ⟨t, htT⟩⟩
  have htrF : Transcendental F t := fun h => htr (h.extendScalars (algebraMap F K).injective)
  have hxtr : Transcendental F x := by
    rw [← transcendental_algebraMap_iff (algebraMap E M).injective]
    exact htrF
  let E₀ : IntermediateField F E := IntermediateField.adjoin F {x}
  let v : E →ₐ[F] M := IsScalarTower.toAlgHom F E M
  have hE₀ : ∀ c : T, algebraMap T E c ∈ E₀ := by
    intro c
    have hmap : E₀.map v = T := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    have hc : (c : M) ∈ E₀.map v := by rw [hmap]; exact c.2
    obtain ⟨e, he, hev⟩ := hc
    have : e = algebraMap T E c := Subtype.ext hev
    rw [← this]
    exact he
  letI : Algebra T E₀ := ((algebraMap T E).codRestrict E₀ hE₀).toAlgebra
  have : IsScalarTower T E₀ E := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have : Module.Finite E₀ E := Module.Finite.of_restrictScalars_finite T E₀ E
  have : AlgebraicCurve.IsCurveOver F E :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hxtr inferInstance
  have hfg := FrobeniusLift.exists_finset_adjoin_eq_top (K := F) (M := E) x
  have hgen' : IntermediateField.adjoin K (Set.range (algebraMap E M)) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro y hy
    apply IntermediateField.subset_adjoin
    rcases hy with rfl | hy
    · exact ⟨x, rfl⟩
    · exact ⟨⟨y, IntermediateField.subset_adjoin T _ hy⟩, rfl⟩
  have hφE : ∀ y : E, φ (algebraMap E M y) = algebraMap E M (y ^ Nat.card F) := by
    intro y
    rw [map_pow, Nat.card_eq_fintype_card]
    exact hEB y y.2
  -- the record's Weil: `#Fix(φ^*) = Q + 1 − Σ z`, `‖z‖ = √Q`, `2g` roots
  obtain ⟨P, hPm, hPdeg, hP0, hPfix⟩ :=
    AlgebraicCurve.exists_monic_natCard_fixedPoints_restrictAlong_eq_of_constantFieldExtension
      F K E M hfg hgen' φ hφi hφE
  have hnorm := AlgebraicCurve.norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq
    F K E M hfg hgen' φ hφi hφE P hPm hPdeg hP0 (fun n hn => (hPfix n hn).2)
  have h1 := (hPfix 1 one_pos).2
  simp only [Function.iterate_one, pow_one, Multiset.map_id'] at h1
  set rts := (P.map (Int.castRingHom ℂ)).roots with hrts
  set N := Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)) with hN
  have hsum : (((N : ℝ) - (Q + 1) : ℝ) : ℂ) = -rts.sum := by
    push_cast
    rw [h1, Nat.card_eq_fintype_card]
    ring
  have hcard : (Multiset.card rts : ℝ) ≤ 2 * AlgebraicCurve.genusFF K M := by
    have h := Polynomial.card_roots' (P.map (Int.castRingHom ℂ))
    rw [hPm.natDegree_map, hPdeg] at h
    exact_mod_cast h
  have hnormsum : ‖rts.sum‖ ≤ Multiset.card rts * Real.sqrt Q := by
    refine (norm_multiset_sum_le rts).trans (le_of_eq ?_)
    rw [Multiset.map_congr rfl (fun z hz => hnorm z hz), Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
  calc |(N : ℝ) - (Q + 1)| = ‖(((N : ℝ) - (Q + 1) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖rts.sum‖ := by rw [hsum, norm_neg]
    _ ≤ Multiset.card rts * Real.sqrt Q := hnormsum
    _ ≤ 2 * AlgebraicCurve.genusFF K M * Real.sqrt Q :=
        mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)

end Model

end TwistedWeil

open TwistedWeil

/-- **The twisted Weil bound on the family cover, for every `Q = #k`.** For `τ` in the Galois group of `M / K(t)` and `ψ` a
Frobenius lift of `t ↦ t^Q` with `ψ(ρ) = ρ^Q` on the roots, the twisted count `N_τ = #{W : ψ^* W = τ W}` is `Q + 1` up to
`2 g_M √Q`. -/
theorem twisted_weil {m n : ℕ} (g : Fin m → k[X])
    [IsGalois (RatFunc (Kbar k)) (familyCover k g)] [AlgebraicCurve.IsCurveOver (Kbar k) (familyCover k g)]
    (hfg : ∃ s : Finset (familyCover k g), IntermediateField.adjoin (Kbar k) (s : Set (familyCover k g)) = ⊤)
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (hψF : AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) ψ)
    (hψ : ∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (familyCover k g) x) =
        algebraMap (RatFunc (Kbar k)) (familyCover k g) (frobRat k x))
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k)
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) :
    |(twistedCount ψ hψi τ : ℝ) - (Fintype.card k + 1)| ≤
      2 * AlgebraicCurve.genusFF (Kbar k) (familyCover k g) * Real.sqrt (Fintype.card k) := by
  classical
  have hkKM : ∀ c : k, algebraMap k (familyCover k g) c =
      algebraMap (Kbar k) (familyCover k g) (algebraMap k (Kbar k) c) := fun c => rfl
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Kbar k) (A := familyCover k g) hkKM
  -- the twist `φ = ψ ∘ τ`: `N_τ = #Fix(φ^*)`
  let τK : familyCover k g ≃ₐ[Kbar k] familyCover k g := τ.restrictScalars (Kbar k)
  let φ : familyCover k g →ₐ[Kbar k] familyCover k g :=
    ψ.comp (τK : familyCover k g →ₐ[Kbar k] familyCover k g)
  have hφi : φ.toRingHom.IsIntegral := comp_algEquiv_isIntegral ψ hψi τK
  have hφF : AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) φ := isFrobeniusEndo_comp_algEquiv hψF τK
  have hcount : twistedCount ψ hψi τ =
      Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)) := by
    unfold twistedCount
    rw [fixedPoints_restrictAlong_comp_algEquiv ψ hψi τK hφi]
  -- `t`, transcendental, with `φ t = t^Q`
  set t : familyCover k g := algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X with ht
  have htr : Transcendental (Kbar k) t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Kbar k)) (familyCover k g)).injective).mpr
      RatFunc.transcendental_X
  have htrk : Transcendental k t := fun h => htr (h.extendScalars (algebraMap k (Kbar k)).injective)
  have hφt : φ t = t ^ Fintype.card k := by
    show ψ (τ (algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X)) = _
    rw [τ.commutes, hψ, frobRat_X, map_pow]
  -- the roots, permuted by the Galois group
  have hroot : ∀ i a,
      ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).eval (ρ i a) = 0 := by
    intro i a
    rw [hρ i]
    exact FrobeniusLift.eval_prod_X_sub_C_self _ a
  have hperm : ∀ (σ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) i a, ∃ b, σ (ρ i a) = ρ i b := by
    intro σ i a
    have h0 : ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).eval
        (σ (ρ i a)) = 0 := by
      rw [eval_map_algebraMap]
      have := Polynomial.aeval_algHom_apply
        (σ : familyCover k g →ₐ[RatFunc (Kbar k)] familyCover k g) (ρ i a) (familyFactor k g i)
      rw [show σ (ρ i a) = (σ : familyCover k g →ₐ[RatFunc (Kbar k)] familyCover k g) (ρ i a) from rfl,
        this, ← eval_map_algebraMap, hroot, map_zero]
    rw [hρ i, eval_prod] at h0
    obtain ⟨b, -, hb⟩ := Finset.prod_eq_zero_iff.mp h0
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hb
    exact ⟨b, hb⟩
  let R : Finset (familyCover k g) := Finset.univ.image (fun p : Fin m × Fin n => ρ p.1 p.2)
  have hmemR : ∀ r, r ∈ R ↔ ∃ i a, ρ i a = r := by
    intro r
    simp [R]
  have hπR : ∀ r ∈ R, τ.symm r ∈ R := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    obtain ⟨b, hb⟩ := hperm τ.symm i a
    exact (hmemR _).mpr ⟨i, b, hb.symm⟩
  have hd : 0 < orderOf τ := orderOf_pos τ
  have hπd : ∀ r ∈ R, (⇑τ.symm)^[orderOf τ] r = r := by
    intro r _
    rw [← AlgEquiv.coe_pow, ← AlgEquiv.aut_inv, inv_pow, pow_orderOf_eq_one, inv_one, AlgEquiv.one_apply]
  have hφπ : ∀ r ∈ R, φ (τ.symm r) = r ^ Fintype.card k := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    show ψ (τ (τ.symm (ρ i a))) = _
    rw [AlgEquiv.apply_symm_apply, hψρ]
  -- descent: finitely many `s` with `φ s = s^Q` span the roots
  obtain ⟨S, hSφ, hSspan, hRS⟩ := descent (F := k) (K := Kbar k) (M := familyCover k g) φ hφF R
    (⇑τ.symm) hπR (orderOf τ) hd hπd hφπ
  -- the roots, hence `S`, are integral over `k⟮t⟯`
  have hcomp : (algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k) =
      algebraMap k (familyCover k g) := by
    ext c
    simp only [RingHom.comp_apply, constMap]
    rw [← IsScalarTower.algebraMap_apply, hkKM]
  have hRint : ∀ r ∈ (R : Set (familyCover k g)),
      IsIntegral (IntermediateField.adjoin k ({t} : Set (familyCover k g))) r := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    let T := IntermediateField.adjoin k ({t} : Set (familyCover k g))
    let P : T[X] := (g i).map (algebraMap k T) + C ⟨t, IntermediateField.mem_adjoin_simple_self k t⟩
    refine IsAlgebraic.isIntegral ⟨P, ?_, ?_⟩
    · intro hP
      have h0 := congrArg (fun p => (p.coeff 0 : familyCover k g)) hP
      simp only [P, coeff_add, coeff_map, coeff_C_zero, coeff_zero] at h0
      rw [IntermediateField.coe_add, IntermediateField.coe_algebraMap_apply,
        IntermediateField.coe_zero] at h0
      have h0' : algebraMap k (familyCover k g) ((g i).coeff 0) + t = 0 := h0
      have h1 : t = algebraMap k (familyCover k g) (-(g i).coeff 0) := by
        rw [map_neg]
        linear_combination h0'
      exact htrk (h1 ▸ isAlgebraic_algebraMap _)
    · have h2 := hroot i a
      rw [familyFactor, Polynomial.map_add, Polynomial.map_map, Polynomial.map_C, eval_add, eval_C,
        hcomp, eval_map] at h2
      rw [map_add, Polynomial.aeval_map_algebraMap, aeval_C, aeval_def]
      exact h2
  have hSint : ∀ s ∈ S, IsIntegral (IntermediateField.adjoin k ({t} : Set (familyCover k g))) s :=
    fun s hs => isIntegral_of_mem_span (K := Kbar k) _ _ hRint (hSspan s hs)
  -- `t` and `S` generate `M` over `K`
  have hgen : IntermediateField.adjoin (Kbar k) (insert t (S : Set (familyCover k g))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine FrobeniusLift.familyCover_induction g ρ hρ
      (fun y => y ∈ IntermediateField.adjoin (Kbar k) (insert t (S : Set (familyCover k g)))) ?_ ?_ ?_ ?_ y
    · intro x
      exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)))) (FrobeniusLift.algebraMap_mem_adjoin_X g x)
    · intro i a
      have hle : Submodule.span (Kbar k) (S : Set (familyCover k g)) ≤
          (IntermediateField.adjoin (Kbar k) (insert t (S : Set (familyCover k g)))).toSubalgebra.toSubmodule :=
        Submodule.span_le.mpr (fun s hs => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hs))
      exact hle (hRS _ ((hmemR _).mpr ⟨i, a, rfl⟩))
    · intro x y hx hy
      exact add_mem hx hy
    · intro x y hx hy
      exact mul_mem hx hy
  rw [hcount]
  exact weil_of_model φ hφi t htr hφt S hSφ hSint hgen

end RH.PrimeTuples

#print axioms RH.PrimeTuples.twisted_weil
