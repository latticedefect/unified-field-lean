import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The finite places of `ℚ ⊂ K`: `ℓ'`-adic coefficients for the companions

Tom, 2026-12-29: "Go after Sym¹⁰".

Conclusion (3) of `Stacks.EtaleCohomology.HasDeligneConclusions` asks, for a number field `E ⊆ K` (`K = ℚ_ℓ`, the coefficient
field) and every finite place `v` of `E` not over `p`, for a continuous representation with coefficients in
`v.adicCompletion E`. For a representation with rational Frobenius characteristic polynomials the field is
`E = ⊥ : IntermediateField ℚ K`, a copy of `ℚ`, and the companion is an `ℓ'`-adic representation moved along a continuous
ring map `ℚ_[ℓ'] → v.adicCompletion E`. This file builds that map.

* `continuous_withValCongr`: a ring isomorphism carrying one valuation to another is continuous on the `WithVal` types
  (neighbourhood bases of `0` by the value groups, matched by `Valuation.exists_div_eq_of_unit`);
* `numberField_bot`, `isFractionRing_bot`, `isIntegralClosure_bot`: `𝓞 ⊥` (with Mathlib's algebra `𝓞 ⊥ → ⊥ → ℚ`,
  `IntermediateField.algebraOverBot`) has fraction field `ℚ` and is the integral closure of `ℤ` in `ℚ`, so Mathlib's
  `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` applies to it;
* `valuation_bot`: the `v`-adic valuations of `⊥` and of `ℚ` agree along `⊥ ≃ ℚ` (both are `v(r)/v(s)` on `r/s`);
* `placePrime v`, `placePrime_ne`: the prime of `v`, different from `p` when `p ∉ v`;
* **`toAdic v : ℚ_[placePrime v] →+* v.adicCompletion ⊥`**, `continuous_toAdic`: `padicEquiv⁻¹`, then the completion of
  `WithVal (v.valuation ℚ) ≃ WithVal (v.valuation ⊥)`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain NumberField

namespace RH.Sym10Weil

/-! ## Continuity of a valuation-preserving ring isomorphism -/

section Valued

variable {A B Γ : Type*} [Field A] [Field B] [LinearOrderedCommGroupWithZero Γ]

/-- **A ring isomorphism carrying one valuation to another is continuous** on the `WithVal` types. -/
theorem continuous_withValCongr (vA : Valuation A Γ) (vB : Valuation B Γ) (f : A ≃+* B)
    (hf : ∀ x, vB (f x) = vA x) : Continuous (WithVal.congr vA vB f) := by
  refine continuous_of_continuousAt_zero (WithVal.congr vA vB f) ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero (WithVal vA) Γ).tendsto_iff
    (Valued.hasBasis_nhds_zero (WithVal vB) Γ)]
  intro γ _
  have key : ∀ y : WithVal vA, (Valued.v (WithVal.congr vA vB f y) : Γ) = Valued.v y := fun y => hf _
  obtain ⟨r, s, hr, hs, hrs⟩ := Valuation.exists_div_eq_of_unit (Valued.v : Valuation (WithVal vB) Γ) γ
  set r' := (WithVal.congr vA vB f).symm r
  set s' := (WithVal.congr vA vB f).symm s
  have hr' : Valued.v r = Valued.v r' := by rw [← key r', RingEquiv.apply_symm_apply]
  have hs' : Valued.v s = Valued.v s' := by rw [← key s', RingEquiv.apply_symm_apply]
  have hs0 : 0 < (Valued.v : Valuation (WithVal vA) Γ).restrict s' := by
    rw [Valuation.restrict_pos_iff, ← hs']; exact hs
  refine ⟨Units.mk0 ((Valued.v : Valuation (WithVal vA) Γ).restrict r' /
      (Valued.v : Valuation (WithVal vA) Γ).restrict s') ?_, trivial, fun x hx => ?_⟩
  · refine div_ne_zero ?_ hs0.ne'
    rw [ne_eq, Valuation.restrict_eq_zero_iff, ← hr']
    exact hr.ne'
  · have hsB : 0 < (Valued.v : Valuation (WithVal vB) Γ).restrict s := by
      rw [Valuation.restrict_pos_iff]; exact hs
    simp only [Set.mem_ofPred_eq, Units.val_mk0, lt_div_iff₀ hs0, ← map_mul,
      Valuation.restrict_lt_iff] at hx
    simp only [Set.mem_ofPred_eq, ← hrs, lt_div_iff₀ hsB, ← map_mul,
      Valuation.restrict_lt_iff]
    rw [map_mul, key, hr', hs']
    rwa [map_mul] at hx

end Valued

/-! ## `⊥ ⊂ K` as a number field with ring of integers `ℤ` -/

section Bot

variable (K : Type*) [Field K] [CharZero K]

instance numberField_bot : NumberField (⊥ : IntermediateField ℚ K) where
  to_charZero := inferInstance
  to_finiteDimensional := (IntermediateField.botEquiv ℚ K).symm.toLinearEquiv.finiteDimensional

/-- `⊥ ≃ ℚ` as an `𝓞 ⊥`-algebra isomorphism (Mathlib's algebra `𝓞 ⊥ → ⊥ → ℚ`). -/
def botAlgEquiv : (⊥ : IntermediateField ℚ K) ≃ₐ[𝓞 (⊥ : IntermediateField ℚ K)] ℚ :=
  AlgEquiv.ofRingEquiv (f := (IntermediateField.botEquiv ℚ K).toRingEquiv) fun _ => rfl

instance isFractionRing_bot : IsFractionRing (𝓞 (⊥ : IntermediateField ℚ K)) ℚ :=
  IsLocalization.isLocalization_of_algEquiv _ (botAlgEquiv K)

instance isIntegralClosure_bot : IsIntegralClosure (𝓞 (⊥ : IntermediateField ℚ K)) ℤ ℚ :=
  IsIntegralClosure.of_algEquiv (A := 𝓞 (⊥ : IntermediateField ℚ K)) (R := ℤ) (B := (⊥ : IntermediateField ℚ K))
    (f := (IntermediateField.botEquiv ℚ K).toRingEquiv.toIntAlgEquiv) (h := fun _ => rfl)

variable {K}

/-- **The `v`-adic valuations of `⊥` and of `ℚ` agree along `⊥ ≃ ℚ`.** -/
theorem valuation_bot (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) (x : ℚ) :
    v.valuation (⊥ : IntermediateField ℚ K) ((botAlgEquiv K).symm x) = v.valuation ℚ x := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 (⊥ : IntermediateField ℚ K))) x
  have hmk : (botAlgEquiv K).symm (IsLocalization.mk' ℚ r s) =
      IsLocalization.mk' (⊥ : IntermediateField ℚ K) r s := by
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← AlgEquiv.commutes (botAlgEquiv K).symm,
      ← AlgEquiv.commutes (botAlgEquiv K).symm, ← map_mul, IsLocalization.mk'_spec]
  rw [hmk, HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.valuation_of_mk']

instance factPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The prime number of a finite place `v` of `⊥ ≅ ℚ`. -/
abbrev placePrime (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv v

/-- **A place not over `p` has prime `≠ p`.** -/
theorem placePrime_ne (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) (p : ℕ)
    (hp : (p : 𝓞 (⊥ : IntermediateField ℚ K)) ∉ v.asIdeal) : (placePrime v : ℕ) ≠ p := by
  intro h
  apply hp
  have h1 : Rat.HeightOneSpectrum.natGenerator v ∣ p := by
    rw [← h]
    exact dvd_refl _
  rwa [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
    ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 (⊥ : IntermediateField ℚ K))) p,
    Ideal.apply_mem_of_equiv_iff] at h1

/-- The valuation-preserving ring isomorphism `WithVal (v.valuation ℚ) ≃ WithVal (v.valuation ⊥)`. -/
def withValBot (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) :
    WithVal (v.valuation ℚ) ≃+* WithVal (v.valuation (⊥ : IntermediateField ℚ K)) :=
  WithVal.congr _ _ (botAlgEquiv K).symm.toRingEquiv

theorem continuous_withValBot (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) :
    Continuous (withValBot v) :=
  continuous_withValCongr _ _ _ (valuation_bot v)

/-- **The `ℓ'`-adic numbers inside the completion of `⊥` at `v`**, `ℓ' = placePrime v`: Mathlib's
`padicEquiv⁻¹ : ℚ_[ℓ'] ≃ v.adicCompletion ℚ`, then the completion of `withValBot v`. -/
def toAdic (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) :
    ℚ_[(placePrime v : ℕ)] →+* v.adicCompletion (⊥ : IntermediateField ℚ K) :=
  (HeightOneSpectrum.adicCompletion.equiv (⊥ : IntermediateField ℚ K) v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (withValBot v).toRingHom (continuous_withValBot v)).comp
      ((HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom.comp
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingEquiv.toRingHom))

/-- `toAdic v` is continuous. -/
theorem continuous_toAdic (v : HeightOneSpectrum (𝓞 (⊥ : IntermediateField ℚ K))) :
    Continuous (toAdic v) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion _ v).comp
    (UniformSpace.Completion.continuous_map.comp
      ((HeightOneSpectrum.adicCompletion.continuous_toCompletion ℚ v).comp
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.continuous))

end Bot

end RH.Sym10Weil
