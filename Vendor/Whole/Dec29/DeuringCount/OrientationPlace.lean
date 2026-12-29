import Vendor.Whole.Dec29.DeuringCount.MultiplierProps

/-!
# The one place is the only place

Tom, 2026-12-29: "close Deuring's count".

`W(𝔽̄_p)` is a complete discrete valuation ring, so the integral closure `S` of `W(𝔽̄_p)` in a finite extension
`L ⊂ Ω` of `K₀ = Frac W(𝔽̄_p)` is local (Alpöge's `isLocalRing_finite_domain`, from
`Ports/AlpogeRow0b/.../HeightTheory/FiniteAlgebraLocalCompletion.lean`, restated below: two maximal ideals would give an
idempotent of `S/𝔪S`, which lifts by Hensel to a nontrivial idempotent of the domain `S`). `S` is a local Dedekind domain,
hence a valuation ring of `L`. A valuation subring `V ⊂ Ω` over `W(𝔽̄_p)` dominating it contains `S`, and its maximal ideal
meets `S` in the maximal ideal of `S`; so `V ∩ L = S`.

* **`valuationSubring_eq_of_dominates`**: two valuation subrings of `Ω` containing `W(𝔽̄_p)` and dominating it are equal;
* **`mem_place_iff_of_algEquiv`**: every `ψ ∈ Aut(Ω/K₀)` maps the valuation ring of `place p` onto itself.
-/

set_option autoImplicit false

noncomputable section

open IsLocalRing Polynomial

namespace RH.DeuringCount

namespace OrientPlace

/-! ## Alpöge: a domain finite over a complete local Noetherian ring is local -/

theorem pi_precomplete {R : Type*} [CommRing R] (I : Ideal R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, IsPrecomplete I (N i)] : IsPrecomplete I (∀ i, N i) := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  choose r hr using fun j : ι =>
    AdicCompletion.of_surjective I (N j) (AdicCompletion.pi I N y j)
  refine ⟨r, (AdicCompletion.piEquivOfFintype I N).injective ?_⟩
  rw [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.piEquivOfFintype_apply]
  funext j
  rw [← hr j]
  exact AdicCompletion.map_of I (LinearMap.proj (R := R) (φ := N) j) r

theorem isPrecomplete_finite_module {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] : IsPrecomplete I M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have := pi_precomplete I (fun _ : Fin n => R)
  rw [← AdicCompletion.of_surjective_iff]
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective I hf x
  obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I (Fin n → R) y
  exact ⟨f r, (AdicCompletion.map_of I f r).symm⟩

theorem isAdicComplete_finite_algebra {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsAdicComplete ((maximalIdeal R).map (algebraMap R S)) S := by
  rw [IsAdicComplete.map_algebraMap_iff]
  have := isPrecomplete_finite_module (maximalIdeal R) S
  exact ⟨⟩

theorem map_maximalIdeal_le_maximal {R : Type*} [CommRing R] [IsLocalRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.Finite R S] (n : Ideal S) (hn : n.IsMaximal) :
    (maximalIdeal R).map (algebraMap R S) ≤ n := by
  rw [Ideal.map_le_iff_le_comap]
  have : (n.comap (algebraMap R S)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal n
  exact (IsLocalRing.eq_maximalIdeal this).ge

theorem finite_maximal_ideals_of_finite {R : Type*} [CommRing R] [IsLocalRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.Finite R S] : {n : Ideal S | n.IsMaximal}.Finite := by
  let J := (maximalIdeal R).map (algebraMap R S)
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ J) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing (S ⧸ J) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (S ⧸ J)
  refine ((IsArtinianRing.setOfPred_isMaximal_finite (S ⧸ J)).image
    (Ideal.comap (Ideal.Quotient.mk J))).subset ?_
  intro n hn
  refine ⟨n.map (Ideal.Quotient.mk J), ?_, ?_⟩
  · have hJ : J ≤ n := map_maximalIdeal_le_maximal S n hn
    have : n.IsMaximal := hn
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa using hJ)
  · have hJ : J ≤ n := map_maximalIdeal_le_maximal S n hn
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hJ

theorem exists_pow_mem_map_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.Finite R S] (b : S) (hb : ∀ n : Ideal S, n.IsMaximal → b ∈ n) :
    ∃ N : ℕ, 0 < N ∧ b ^ N ∈ (maximalIdeal R).map (algebraMap R S) := by
  let J := (maximalIdeal R).map (algebraMap R S)
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ J) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing (S ⧸ J) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (S ⧸ J)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S ⧸ J)
  have hmem : Ideal.Quotient.mk J b ∈ (⊥ : Ideal (S ⧸ J)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro q ⟨-, hq⟩
    have := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (K := q)
    exact hb _ this
  have h1 : Ideal.Quotient.mk J (b ^ (k + 1)) = 0 := by
    have := Ideal.pow_mem_pow hmem k
    rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    rw [pow_succ, map_mul, map_pow, this, zero_mul]
  exact ⟨k + 1, k.succ_pos, Ideal.Quotient.eq_zero_iff_mem.mp h1⟩

theorem exists_idempotent_henselian {S : Type*} [CommRing S] (J : Ideal S) [HenselianRing S J] (x : S) (N : ℕ)
    (hN : (x * x - x) ^ (N + 1) ∈ J) : ∃ e s : S, e * e = e ∧ e - x = s * (x * x - x) := by
  have hnil : (Ideal.Quotient.mk J x - Ideal.Quotient.mk J x ^ 2) ^ (N + 1) = 0 := by
    have : Ideal.Quotient.mk J x - Ideal.Quotient.mk J x ^ 2 = -(Ideal.Quotient.mk J (x * x - x)) := by
      simp only [map_sub, map_mul, pow_two, neg_sub]
    rw [this, neg_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hN, mul_zero]
  have hid := isIdempotentElem_one_sub_one_sub_pow_pow _ (N + 1) hnil
  have hq : Ideal.Quotient.mk J (1 - (1 - x ^ (N + 1)) ^ (N + 1)) =
      1 - (1 - Ideal.Quotient.mk J x ^ (N + 1)) ^ (N + 1) := by simp
  have hid' : Ideal.Quotient.mk J (1 - (1 - x ^ (N + 1)) ^ (N + 1)) *
      Ideal.Quotient.mk J (1 - (1 - x ^ (N + 1)) ^ (N + 1)) =
      Ideal.Quotient.mk J (1 - (1 - x ^ (N + 1)) ^ (N + 1)) := by rw [hq]; exact hid.eq
  have hxW : IsIdempotentElem (Ideal.Quotient.mk (Ideal.span {x * x - x}) x) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have hqW : Ideal.Quotient.mk (Ideal.span {x * x - x}) (1 - (1 - x ^ (N + 1)) ^ (N + 1)) =
      Ideal.Quotient.mk (Ideal.span {x * x - x}) x := by
    simp only [map_sub, map_one, map_pow, hxW.pow_succ_eq, hxW.one_sub.pow_succ_eq, sub_sub_cancel]
  generalize 1 - (1 - x ^ (N + 1)) ^ (N + 1) = e0 at hid' hqW
  have h3 : e0 - x ∈ Ideal.span {x * x - x} := Ideal.Quotient.eq.1 hqW
  have h4 : e0 * e0 - e0 ∈ Ideal.span {x * x - x} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hqW, hxW.eq, sub_self]
  have h1 : (X ^ 2 - X : S[X]).eval e0 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [eval_sub, eval_pow, eval_X, map_sub, map_pow, pow_two, hid', sub_self]
  have hd : (X ^ 2 - X : S[X]).derivative.eval e0 = 2 * e0 - 1 := by
    simp; ring
  have h2 : IsUnit (Ideal.Quotient.mk J ((X ^ 2 - X : S[X]).derivative.eval e0)) := by
    rw [hd]
    refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk J (2 * e0 - 1), ?_⟩
    simp only [map_sub, map_mul, map_ofNat, map_one]
    linear_combination 4 * hid'
  have hmon : (X ^ 2 - X : S[X]).Monic :=
    monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by norm_num))
  obtain ⟨e, he, hee⟩ := HenselianRing.is_henselian _ hmon e0 h1 h2
  have hee' : e * e = e := by
    have := he.eq_zero
    simp only [eval_sub, eval_pow, eval_X] at this
    linear_combination this
  have hu2 : (2 * e - 1) * (2 * e - 1) = 1 := by linear_combination 4 * hee'
  have hdu : IsUnit (e - e0 - (2 * e - 1)) := by
    have : e - e0 - (2 * e - 1) = (-(2 * e - 1)) * ((e - e0) * (-(2 * e - 1)) + 1) := by
      linear_combination (-(e - e0)) * hu2
    rw [this]
    exact (isUnit_iff_exists_inv.2 ⟨-(2 * e - 1), by linear_combination hu2⟩).mul
      (Ideal.mem_jacobson_bot.1 (HenselianRing.jac hee) _)
  have hdW : e - e0 ∈ Ideal.span {x * x - x} := by
    obtain ⟨v, hv⟩ := hdu.exists_left_inv
    have hdd : (e - e0) * (e - e0 - (2 * e - 1)) = e0 * e0 - e0 := by
      linear_combination (-1 : S) * hee'
    have : e - e0 = v * (e0 * e0 - e0) := by
      linear_combination (-(e - e0)) * hv + v * hdd
    rw [this]; exact Ideal.mul_mem_left _ _ h4
  have h5 : e - x ∈ Ideal.span {x * x - x} := by
    have : e - x = (e - e0) + (e0 - x) := by ring
    rw [this]; exact Ideal.add_mem _ hdW h3
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h5
  exact ⟨e, s, hee', hs.symm⟩

/-- **Alpöge**: a domain finite over a complete local Noetherian ring is local. -/
theorem isLocalRing_finite_domain {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (S : Type*) [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Finite R S] : IsLocalRing S := by
  classical
  by_contra hloc
  obtain ⟨M1, hM1⟩ := Ideal.exists_maximal S
  have hex : ∃ M2 : Ideal S, M2.IsMaximal ∧ M2 ≠ M1 := by
    by_contra h
    push Not at h
    exact hloc (IsLocalRing.of_unique_max_ideal ⟨M1, hM1, fun M hM => h M hM⟩)
  obtain ⟨M2, hM2, h12⟩ := hex
  set F := (finite_maximal_ideals_of_finite (R := R) S).toFinset.filter (· ≠ M1) with hF
  have hmemF : ∀ N : Ideal S, N.IsMaximal → N ≠ M1 → N ∈ F := by
    intro N hN hN1
    rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hN, hN1⟩
  have hcop : M1 ⊔ F.inf id = ⊤ := by
    by_contra hne
    have hle : F.inf id ≤ M1 := by
      rw [hM1.eq_of_le hne le_sup_left]; exact le_sup_right
    obtain ⟨N, hN, hNle⟩ := (hM1.isPrime.inf_le').1 hle
    rw [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hN
    exact hN.2 ((hN.1 : N.IsMaximal).eq_of_le hM1.ne_top hNle)
  have h1 : (1 : S) ∈ M1 ⊔ F.inf id := by rw [hcop]; exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
  have hx1 : ∀ N : Ideal S, N.IsMaximal → N ≠ M1 → x - 1 ∈ N := by
    intro N hN hN1
    have : y ∈ N := Finset.inf_le (f := id) (hmemF N hN hN1) hy
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]; exact N.neg_mem (by assumption)
  have hall : ∀ N : Ideal S, N.IsMaximal → x * x - x ∈ N := by
    intro N hN
    by_cases hN1 : N = M1
    · subst hN1; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx) hx
    · have := hx1 N hN hN1
      have e : x * x - x = x * (x - 1) := by ring
      rw [e]; exact Ideal.mul_mem_left _ _ this
  obtain ⟨k, hk, hkJ⟩ := exists_pow_mem_map_maximalIdeal (R := R) S _ hall
  have : IsAdicComplete ((maximalIdeal R).map (algebraMap R S)) S := isAdicComplete_finite_algebra S
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨e, s, hee, hes⟩ := exists_idempotent_henselian ((maximalIdeal R).map (algebraMap R S)) x k' hkJ
  have hxx1 : x * x - x ∈ M1 := hall M1 hM1
  have hxx2 : x * x - x ∈ M2 := hall M2 hM2
  rcases (IsIdempotentElem.iff_eq_zero_or_one.1 hee) with h0 | h0
  · apply hM2.ne_top
    rw [Ideal.eq_top_iff_one]
    have ha : -x ∈ M2 := by
      have : -x = s * (x * x - x) := by rw [← hes, h0]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hxx2
    have hb := hx1 M2 hM2 h12
    have : (1 : S) = -(x - 1) + -(-x) := by ring
    rw [this]; exact M2.add_mem (M2.neg_mem hb) (M2.neg_mem ha)
  · apply hM1.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : S) = s * (x * x - x) + x := by rw [← hes, h0]; ring
    rw [this]; exact M1.add_mem (Ideal.mul_mem_left _ _ hxx1) hx

end OrientPlace

open OrientPlace

variable (p : ℕ) [hp : Fact p.Prime]

/-- `𝔪_{W(𝔽̄_p)} = (p)`. -/
theorem maximalIdeal_witt :
    maximalIdeal (WittVector p (kbar p)) = Ideal.span {(p : WittVector p (kbar p))} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible (p := p))

instance isAdicComplete_witt :
    IsAdicComplete (maximalIdeal (WittVector p (kbar p))) (WittVector p (kbar p)) := by
  rw [maximalIdeal_witt]; infer_instance

theorem wittToΩ_eq_algebraMap (a : WittVector p (kbar p)) :
    wittToΩ p (kbar p) (Omega p) a = algebraMap (WittVector p (kbar p)) (Omega p) a := by
  rw [IsScalarTower.algebraMap_apply (WittVector p (kbar p)) (K0 p) (Omega p)]; rfl

variable {p}

/-- An element of `Ω` integral over `W(𝔽̄_p)` lies in every valuation subring containing `W(𝔽̄_p)`. -/
theorem mem_of_isIntegral_witt (V : ValuationSubring (Omega p))
    (hV : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V) {y : Omega p}
    (hy : IsIntegral (WittVector p (kbar p)) y) : y ∈ V := by
  obtain ⟨f, hf, hfy⟩ := hy
  set g : WittVector p (kbar p) →+* V :=
    (algebraMap (WittVector p (kbar p)) (Omega p)).codRestrict V.toSubring
      (fun a => by rw [← wittToΩ_eq_algebraMap]; exact hV a)
  have hint : IsIntegral V y := by
    refine ⟨f.map g, hf.map g, ?_⟩
    rw [eval₂_map]
    convert hfy using 2
    exact RingHom.ext fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

/-- **One place**: two valuation subrings of `Ω` containing `W(𝔽̄_p)` and dominating it are equal. -/
theorem valuationSubring_le_of_dominates {V₁ V₂ : ValuationSubring (Omega p)}
    (h₁ : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V₁)
    (h₁' : ∀ a ∈ maximalIdeal (WittVector p (kbar p)), wittToΩ p (kbar p) (Omega p) a ∈ V₁.nonunits)
    (h₂ : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V₂) : V₁ ≤ V₂ := by
  intro x hx
  set A := WittVector p (kbar p)
  set F : IntermediateField (K0 p) (Omega p) := IntermediateField.adjoin (K0 p) {x}
  have : FiniteDimensional (K0 p) F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : IsScalarTower A F (Omega p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set S := integralClosure A F
  have hinjΩ : Function.Injective (algebraMap A (Omega p)) := by
    rw [IsScalarTower.algebraMap_eq A (K0 p) (Omega p)]
    exact (algebraMap (K0 p) (Omega p)).injective.comp (IsFractionRing.injective A (K0 p))
  have hcoeS : ∀ a : A, (((algebraMap A S a : S) : F) : Omega p) = algebraMap A (Omega p) a := fun _ => rfl
  have hinjS : Function.Injective (algebraMap A S) := fun a b h => hinjΩ (by
    rw [← hcoeS, ← hcoeS, h])
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hinjS
  have : Module.Finite A S := IsIntegralClosure.finite A (K0 p) F S
  have : IsNoetherianRing S := IsIntegralClosure.isNoetherianRing A (K0 p) F S
  have : IsLocalRing S := isLocalRing_finite_domain (R := A) S
  have : IsFractionRing S F := IsIntegralClosure.isFractionRing_of_finite_extension A (K0 p) F S
  have hnf : ¬ IsField S := fun h =>
    (isField_iff_maximalIdeal_eq.not.mpr IsDiscreteValuationRing.not_a_field')
      (isField_of_isIntegral_of_isField hinjS h)
  have hD : IsDedekindDomain S := integralClosure.isDedekindDomain A (K0 p) F
  have : ValuationRing S := ((IsDiscreteValuationRing.TFAE S hnf).out 1 2).mpr hD
  -- elements of `S` lie in every valuation subring containing `W(𝔽̄_p)`
  have hSV : ∀ (V : ValuationSubring (Omega p)), (∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V) →
      ∀ s : S, ((s : F) : Omega p) ∈ V := by
    intro V hV s
    apply mem_of_isIntegral_witt V hV
    exact (s.2.map (IsScalarTower.toAlgHom A F (Omega p)))
  set x' : F := IntermediateField.AdjoinSimple.gen (K0 p) x
  have hx' : (x' : Omega p) = x := rfl
  rcases ValuationRing.isInteger_or_isInteger S x' with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hx', ← hs]; exact hSV V₂ h₂ s
  · by_cases hx0 : x = 0
    · rw [hx0]; exact V₂.zero_mem
    have hx'0 : x' ≠ 0 := fun h => hx0 (by rw [← hx', h]; rfl)
    by_cases hsu : IsUnit s
    · obtain ⟨u, rfl⟩ := hsu
      have : algebraMap S F (↑u⁻¹ : S) = x' := by
        have h1 : algebraMap S F (↑u⁻¹ : S) * algebraMap S F (↑u : S) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        rw [hs] at h1
        exact (mul_inv_eq_one₀ hx'0).mp h1
      rw [← hx', ← this]; exact hSV V₂ h₂ _
    · exfalso
      have hsm : s ∈ maximalIdeal S := hsu
      set ι : S →+* V₁ :=
        { toFun := fun t => ⟨((t : F) : Omega p), hSV V₁ h₁ t⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      set P := (maximalIdeal V₁).comap ι
      have : P.IsPrime := Ideal.comap_isPrime ι (maximalIdeal V₁)
      have hcomap : P.comap (algebraMap A S) = maximalIdeal A := by
        refine ((maximalIdeal.isMaximal A).eq_of_le ?_ ?_).symm
        · intro h1
          rw [Ideal.eq_top_iff_one, Ideal.mem_comap, Ideal.mem_comap, map_one, map_one] at h1
          exact (maximalIdeal.isMaximal V₁).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        · intro a ha
          rw [Ideal.mem_comap, Ideal.mem_comap]
          have h3 := h₁' a ha
          rw [wittToΩ_eq_algebraMap] at h3
          exact (V₁.coe_mem_nonunits_iff (a := ι (algebraMap A S a))).mp h3
      have hPmax : P.IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (hcomap ▸ maximalIdeal.isMaximal A)
      have hP : P = maximalIdeal S := IsLocalRing.eq_maximalIdeal hPmax
      have hιs : ι s ∈ maximalIdeal V₁ := by
        have : s ∈ P := hP ▸ hsm
        exact this
      have hmul : ι s * ⟨x, hx⟩ = 1 := by
        apply Subtype.ext
        change ((s : F) : Omega p) * x = 1
        have h2 : ((s : F) : Omega p) = (x' : Omega p)⁻¹ := by
          rw [show (s : F) = algebraMap S F s from rfl, hs]; rfl
        rw [h2, hx', inv_mul_cancel₀ hx0]
      exact ((mem_maximalIdeal _).mp hιs) (isUnit_iff_exists_inv.mpr ⟨_, hmul⟩)

theorem valuationSubring_eq_of_dominates {V₁ V₂ : ValuationSubring (Omega p)}
    (h₁ : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V₁)
    (h₁' : ∀ a ∈ maximalIdeal (WittVector p (kbar p)), wittToΩ p (kbar p) (Omega p) a ∈ V₁.nonunits)
    (h₂ : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V₂)
    (h₂' : ∀ a ∈ maximalIdeal (WittVector p (kbar p)), wittToΩ p (kbar p) (Omega p) a ∈ V₂.nonunits) :
    V₁ = V₂ :=
  le_antisymm (valuationSubring_le_of_dominates h₁ h₁' h₂) (valuationSubring_le_of_dominates h₂ h₂' h₁)

theorem mem_nonunits_comap_iff (V : ValuationSubring (Omega p)) (ψ : Omega p ≃+* Omega p) (y : Omega p) :
    y ∈ (V.comap (ψ : Omega p →+* Omega p)).nonunits ↔ ψ y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]
  simp only [RingHom.coe_coe, map_inv₀, map_eq_zero_iff _ ψ.injective]

/-- **Every `ψ ∈ Aut(Ω/K₀)` preserves the one place.** -/
theorem comap_place_of_algEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) :
    (place p).V.comap ((ψ : Omega p ≃+* Omega p) : Omega p →+* Omega p) = (place p).V := by
  have hfix : ∀ a, ψ (wittToΩ p (kbar p) (Omega p) a) = wittToΩ p (kbar p) (Omega p) a := fun a =>
    ψ.commutes _
  refine valuationSubring_eq_of_dominates ?_ ?_ (place p).hV (place p).hdom
  · intro a
    rw [ValuationSubring.mem_comap]
    change ψ (wittToΩ p (kbar p) (Omega p) a) ∈ (place p).V
    rw [hfix]; exact (place p).hV a
  · intro a ha
    rw [mem_nonunits_comap_iff]
    change ψ (wittToΩ p (kbar p) (Omega p) a) ∈ (place p).V.nonunits
    rw [hfix]; exact (place p).hdom a ha

theorem mem_place_iff_of_algEquiv (ψ : Omega p ≃ₐ[K0 p] Omega p) (y : Omega p) :
    ψ y ∈ (place p).V ↔ y ∈ (place p).V := by
  conv_rhs => rw [← comap_place_of_algEquiv ψ]
  rfl

end RH.DeuringCount
