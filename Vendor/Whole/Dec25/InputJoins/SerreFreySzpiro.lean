import Vendor.Whole.Dec14.FreyStitch.FreyStitch
import Vendor.Whole.Dec13.AlpogeStatements.SzpiroConjecture

/-!
# E1. Szpiro for every Frey curve, from Alpöge's `SzpiroConjecture.OverRationals`

**Used by name.**
* Alpöge's `Alpoge.SzpiroConjecture.OverRationals`, the tree's restated copy in
  `Vendor/Whole/Dec13/AlpogeStatements/SzpiroConjecture.lean`, with its `IsGloballyMinimal`, `ConductorCount.IsModelOf`,
  `oggValues`, `conductorExponent`, `conductor`, `sizeRoot`, `integerConstant`. His project 10 proves it
  (`w266767.w765667`, `intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md` row 33). That cone (about 4,074 modules) is not
  ported at our pin: only 55 of its source files are in the tree (`intake/raw/plans_2026-12-19/mordell_weil/upstream/
  sutherland/projects/10-szpiro-over-rationals`, partly ported as `Vendor/Whole/Dec19/MordellWeil/`, none of them the
  theorem), the rest is in `.lake/alpoge_dl/tar/Arithmetic_part*of14.tar.gz`, and no `.olean` of it exists. So here
  `OverRationals` is a hypothesis, by its own name (it is also a field of `RH.AlpogeVerified.Verified`).
* The tree's Frey curve `RH.FreyStitch.freyAB` (`Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean`).

**Why a new statement.** The tree's `RH.FreyStitch.szpiro_frey_of_overRationals` is about `P.freyCurveInt` for
`P : FreyPackage`, a Fermat counterexample `aᵖ + bᵖ = cᵖ`; that type is empty (`RH.BealBridge.isEmpty_freyPackage`), so
that theorem holds vacuously. Here the statement is for the Frey curve `E_{A,B}` of every `A + B = C` with `A, B, C ≠ 0`,
which exists for every abc triple.

**New here.**
* `conductor_smul`: Alpöge's conductor does not change under a change of variables (his `IsModelOf` is an orbit condition).
* `exists_isGloballyMinimal`: every curve over `ℚ` with an integral model has a globally minimal one in Alpöge's sense
  (least `|Δ|` in the orbit).
* `szpiro_freyAB`: for every Frey curve and every `n`, a globally minimal integral model `W` of `E_{A,B}` has
  `max(|c₄|³, c₆², 1728|Δ|) ≤ sizeRoot(1/(n+6), tower 3 (12(n+5)+90), N(E_{A,B}))¹²`, `N` Alpöge's conductor of `E_{A,B}`.
  Conditional on `OverRationals` only.

What is not done: the minimal model's discriminant against `Δ(E_{A,B}) = 16(ABC)²` (the scaling `u` at `2`) and the
conductor of `E_{A,B}` at `2`; the radical form of Szpiro for Frey curves is already unconditional in the tree from OpenAI's
abc (`RH.FreyStitch.freyDiscSzpiro`, `freySzpiro`).
-/

set_option autoImplicit false

open WeierstrassCurve RH.FreyStitch Alpoge.SzpiroConjecture Alpoge.SzpiroConjecture.Corollaries
  Alpoge.SzpiroConjecture.Corollaries.ConductorCount

namespace RH.InputJoins.SerreFrey

/-- The Frey curve commutes with maps of rings. -/
theorem freyAB_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) :
    (freyAB A B).map φ = freyAB (φ A) (φ B) := by
  ext <;> simp [freyAB, map_sub, map_neg, map_mul]

/-- `W` over `ℤ` is an integral model of `E` over `ℚ`: `W ⊗ ℚ` is `E` after a change of variables. -/
def IsIntegralModel (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ C : VariableChange ℚ, W.baseChange ℚ = C • E

/-- Alpöge's `IsModelOf` is a condition on the orbit. -/
theorem isModelOf_smul_iff {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C' : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOf W (C' • E) ↔ IsModelOf W E := by
  constructor
  · rintro ⟨C, hC⟩; exact ⟨C * C', by rw [mul_smul]; exact hC⟩
  · rintro ⟨C, hC⟩; exact ⟨C * C'⁻¹, by rw [mul_smul, inv_smul_smul]; exact hC⟩

theorem conductorExponent_smul {p : ℕ} [Fact p.Prime] (C' : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    conductorExponent (C' • E) = conductorExponent E := by
  have h : oggValues (C' • E) = oggValues E := by
    ext f; simp only [oggValues, Set.mem_ofPred_eq, isModelOf_smul_iff]
  unfold conductorExponent; rw [h]

/-- **Alpöge's conductor is invariant under a change of variables.** -/
theorem conductor_smul (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) : ConductorCount.conductor (C • E) = ConductorCount.conductor E := by
  unfold ConductorCount.conductor
  refine finprod_congr fun ℓ => ?_
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hb : (C • E).baseChange ℚ_[(ℓ : ℕ)] = C.baseChange ℚ_[(ℓ : ℕ)] • E.baseChange ℚ_[(ℓ : ℕ)] :=
    (map_variableChange (W := E) (C := C) (φ := algebraMap ℚ ℚ_[(ℓ : ℕ)])).symm
  simp only [hb, conductorExponent_smul]

/-- **A globally minimal model exists** (Alpöge's `IsGloballyMinimal`): the least `|Δ|` among the integral models. -/
theorem exists_isGloballyMinimal {E : WeierstrassCurve ℚ} {W₀ : WeierstrassCurve ℤ} (h₀ : IsIntegralModel W₀ E) :
    ∃ W : WeierstrassCurve ℤ, IsIntegralModel W E ∧ IsGloballyMinimal W := by
  classical
  have hex : ∃ n : ℕ, ∃ W : WeierstrassCurve ℤ, IsIntegralModel W E ∧ W.Δ.natAbs = n := ⟨_, W₀, h₀, rfl⟩
  obtain ⟨W, hW, hWn⟩ := Nat.find_spec hex
  refine ⟨W, hW, fun C W' hW' => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hW
  have hm : IsIntegralModel W' E := ⟨C * C₀, by rw [hW', hC₀, mul_smul]⟩
  have h1 : W.Δ.natAbs ≤ W'.Δ.natAbs := hWn ▸ Nat.find_min' hex ⟨W', hm, rfl⟩
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h1

/-- The Frey curve over `ℤ` is an integral model of the Frey curve over `ℚ`. -/
theorem freyAB_isIntegralModel (A B : ℤ) : IsIntegralModel (freyAB A B) (freyAB (A : ℚ) (B : ℚ)) :=
  ⟨1, by rw [one_smul, WeierstrassCurve.baseChange, freyAB_map]; rfl⟩

/-- **Szpiro for every Frey curve, with Alpöge's constant and conductor.** For `A, B, A + B ≠ 0` and every `n`, the Frey
curve `E_{A,B}` has a globally minimal integral model `W` with
`max(|c₄|³, c₆², 1728|Δ|) ≤ sizeRoot(1/(n+6), integerConstant (n+5), conductor E_{A,B})¹²`. Conditional on
`OverRationals`, by name. -/
theorem szpiro_freyAB (h : OverRationals) (n : ℕ) {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    ∃ W : WeierstrassCurve ℤ, IsIntegralModel W (freyAB (A : ℚ) (B : ℚ)) ∧ IsGloballyMinimal W ∧
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
        (sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
          (ConductorCount.conductor (freyAB (A : ℚ) (B : ℚ)))) ^ 12 := by
  obtain ⟨W, ⟨C, hC'⟩, hmin⟩ := exists_isGloballyMinimal (freyAB_isIntegralModel A B)
  have hΔ : W.Δ ≠ 0 := by
    intro h0
    have := congrArg WeierstrassCurve.Δ hC'
    rw [WeierstrassCurve.baseChange, map_Δ, variableChange_Δ, h0, map_zero] at this
    have hf : (freyAB (A : ℚ) (B : ℚ)).Δ ≠ 0 := by
      rw [freyAB_Δ]
      have hC'' : (A : ℚ) + B ≠ 0 := by exact_mod_cast hC
      exact mul_ne_zero (by norm_num)
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by exact_mod_cast hA) (by exact_mod_cast hB)) hC''))
    exact hf ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  refine ⟨W, ⟨C, hC'⟩, hmin, h n W hΔ hmin _ ?_⟩
  rw [hC', conductor_smul]

end RH.InputJoins.SerreFrey

#print axioms RH.InputJoins.SerreFrey.conductor_smul
#print axioms RH.InputJoins.SerreFrey.exists_isGloballyMinimal
#print axioms RH.InputJoins.SerreFrey.freyAB_isIntegralModel
#print axioms RH.InputJoins.SerreFrey.szpiro_freyAB
#print axioms RH.FreyStitch.freyAB_Δ
