import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import Vendor.FLT.Theorems.Thm_ModularCurve_isSeparable_jqNModC_of_natCast_ne_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_transcendental_jqModC
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_hasPrincipalDivisors_of_transcendental_of_isSeparable
import Mathlib.FieldTheory.SeparableClosure

universe u

open ModularCurve AlgebraicCurve

namespace RH.FltInputs

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The degeneracy curve `R = k(j, j(q^N), j(q^q), j(q^{Nq}))` has principal divisors when `N` and `q` are nonzero
in `k`: with `x = j` transcendental over `k`, every element of `R` is separable over `k(x)` (each `j(q^m)`, `m ≠ 0`
in `k`, is separable over `k(j)`, carried from `k(j) ⊆ k((q))` to `k(x) ⊆ R`), and `R` is `k(x)` with four such
elements adjoined, so finite over it. On the proof path: it is the instance under which the correspondence statements
of the width balance and `ssHeckeMatrixC` are stated. -/
theorem hasPrincipalDivisors_charLDegeneracyRoof (k : Type*) [Field k] (N q : ℕ) [NeZero N] [NeZero q]
    (hN : (N : k) ≠ 0) (hq : (q : k) ≠ 0) : HasPrincipalDivisors k (charLDegeneracyRoof k N q) := by
  set R := charLDegeneracyRoof k N q with hR
  have hmem : ∀ s ∈ ({jqModC k, jqNModC k N, jqNModC k q, jqNModC k (N * q)} : Set (LaurentSeries k)),
      s ∈ R := fun s hs => IntermediateField.subset_adjoin k _ hs
  let x : R := ⟨jqModC k, hmem _ (by simp)⟩
  set F₀ : IntermediateField k R := IntermediateField.adjoin k {x} with hF₀
  set E : IntermediateField k (LaurentSeries k) := IntermediateField.adjoin k {jqModC k} with hE
  have hEG : E ≤ F₀.map R.val := by
    rw [hE, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨x, IntermediateField.mem_adjoin_simple_self k x, rfl⟩
  let ψ : E →ₐ[k] F₀ :=
    ((IntermediateField.equivMap F₀ R.val).symm : (F₀.map R.val) →ₐ[k] F₀).comp
      (IntermediateField.inclusion hEG)
  have hψ : ∀ e : E, (((ψ e : F₀) : R) : LaurentSeries k) = (e : LaurentSeries k) := by
    intro e
    have h1 := IntermediateField.coe_equivMap_apply F₀ R.val
      ((IntermediateField.equivMap F₀ R.val).symm (IntermediateField.inclusion hEG e))
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1.symm
  letI : Algebra F₀ (LaurentSeries k) := (R.val.toRingHom.comp (algebraMap F₀ R)).toAlgebra
  letI : Algebra E F₀ := ψ.toRingHom.toAlgebra
  have hT : IsScalarTower E F₀ (LaurentSeries k) := IsScalarTower.of_algebraMap_eq fun e => (hψ e).symm
  let f : R →ₐ[F₀] LaurentSeries k := { R.val.toRingHom with commutes' := fun _ => rfl }
  have hf : ∀ y : R, f y = (y : LaurentSeries k) := fun _ => rfl
  have hsepE : ∀ y : R, IsSeparable E (y : LaurentSeries k) := by
    have hle : R ≤ (separableClosure E (LaurentSeries k)).restrictScalars k := by
      rw [hR]; unfold charLDegeneracyRoof
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact mem_separableClosure_iff.2 (isSeparable_algebraMap (K := LaurentSeries k)
          (⟨jqModC k, IntermediateField.mem_adjoin_simple_self k _⟩ : E))
      · exact mem_separableClosure_iff.2 (isSeparable_jqNModC_of_natCast_ne_zero k N hN)
      · exact mem_separableClosure_iff.2 (isSeparable_jqNModC_of_natCast_ne_zero k q hq)
      · exact mem_separableClosure_iff.2 (isSeparable_jqNModC_of_natCast_ne_zero k (N * q)
          (by push_cast; exact mul_ne_zero hN hq))
    intro y; exact mem_separableClosure_iff.1 (hle y.2)
  have hsep : ∀ y : R, IsSeparable F₀ y := fun y => by
    refine IsSeparable.of_algHom f ?_
    rw [hf]
    exact @IsSeparable.tower_top E F₀ _ (LaurentSeries k) _ _ _ _ _ hT _ (hsepE y)
  let T : Set R := (fun y : R => (y : LaurentSeries k)) ⁻¹'
    ({jqModC k, jqNModC k N, jqNModC k q, jqNModC k (N * q)} : Set (LaurentSeries k))
  have hTfin : T.Finite := Set.Finite.preimage (Subtype.val_injective.injOn) (by simp)
  have : Finite T := hTfin.to_subtype
  have htop : IntermediateField.adjoin F₀ T = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hle : IntermediateField.adjoin k
        ({jqModC k, jqNModC k N, jqNModC k q, jqNModC k (N * q)} : Set (LaurentSeries k)) ≤
        ((IntermediateField.adjoin F₀ T).restrictScalars k).map R.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      exact ⟨⟨s, hmem s hs⟩, IntermediateField.subset_adjoin F₀ T hs, rfl⟩
    obtain ⟨g, hg, hgy⟩ := hle y.2
    have : g = y := Subtype.val_injective hgy
    rw [← this]; exact hg
  have hfd : FiniteDimensional F₀ R := by
    have h1 : FiniteDimensional F₀ (IntermediateField.adjoin F₀ T) :=
      IntermediateField.finiteDimensional_adjoin fun t _ => (hsep t).isIntegral
    rw [htop] at h1
    exact (IntermediateField.topEquiv (F := F₀) (E := R)).toLinearEquiv.finiteDimensional
  have htr : Transcendental k x := fun h =>
    transcendental_jqModC k ((isAlgebraic_algHom_iff R.val R.val.injective).2 h)
  exact hasPrincipalDivisors_of_transcendental_of_isSeparable htr hfd ⟨hsep⟩

/-- For every field `k`, every `N, q` with `q` prime and `N, q` nonzero in `k`, the degeneracy curve
`charLDegeneracyRoof k N q` has principal divisors: `hasPrincipalDivisors_charLDegeneracyRoof`. On the proof path: it is
the input `ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof`, the `HasPrincipalDivisors` instance of the width
balance inputs and of the supersingular Hecke matrix. -/
theorem modularCurve_hasPrincipalDivisors_charLDegeneracyRoof :
    RHIntake.FLTInputs.ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{u} :=
  fun k _ N q _ _ _ hN hq => hasPrincipalDivisors_charLDegeneracyRoof k N q hN hq

end RH.FltInputs
