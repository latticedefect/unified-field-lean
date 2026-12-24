import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Localization.Integral

open IsLocalRing

theorem residue_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L) :
    IsAlgClosed (ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  have hlift : f ∈ Polynomial.lifts (residue A) := Polynomial.map_surjective _ residue_surjective f
  obtain ⟨g, hg, hdeg, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hf
  have hd : (g.map (algebraMap A L)).degree ≠ 0 := by
    rw [hgm.degree_map, hdeg]; exact hirr.degree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (g.map (algebraMap A L)) hd
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral A x from ⟨g, hgm, hx⟩)
  rw [Polynomial.eval₂_at_apply, map_eq_zero_iff _ (IsFractionRing.injective A L)] at hx
  exact ⟨residue A y, by rw [← hg, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]⟩

example : RHIntake.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed :=
  fun A => residue_isAlgClosed A

theorem residue_isAlgebraic (K : Type*) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (A : ValuationSubring K) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (ResidueField A)] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField A) := by
  refine ⟨fun r => ?_⟩
  obtain ⟨a, rfl⟩ := residue_surjective (R := A) r
  have ha : IsAlgebraic ℤ (a : K) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic (a : K))
  obtain ⟨g, hg0, hga⟩ := ha
  set h := g.primPart with hh
  have hprim : h.IsPrimitive := Polynomial.isPrimitive_primPart g
  have hha : Polynomial.aeval (a : K) h = 0 := by
    have hc : g.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 hg0
    have := g.eq_C_content_mul_primPart
    rw [this, map_mul, Polynomial.aeval_C] at hga
    refine (mul_eq_zero.1 hga).resolve_left ?_
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    rw [eq_intCast]; exact_mod_cast hc
  refine ⟨h.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · intro h0
    have hdvd : Polynomial.C (p : ℤ) ∣ h := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun P => Polynomial.coeff P i) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_unit (hprim _ hdvd)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap (ZMod p) (ResidueField A)).comp (Int.castRingHom (ZMod p)) =
        (residue A).comp (Int.castRingHom A) := RingHom.ext_int _ _
    rw [e1, ← Polynomial.hom_eval₂]
    have e2 : Polynomial.eval₂ (Int.castRingHom A) a h = 0 := by
      have h3 := Polynomial.hom_eval₂ h (Int.castRingHom A) A.subtype a
      rw [show A.subtype.comp (Int.castRingHom A) = algebraMap ℤ K from RingHom.ext_int _ _,
        ← Polynomial.aeval_def] at h3
      have h4 : A.subtype (Polynomial.eval₂ (Int.castRingHom A) a h) = 0 := by
        rw [h3]; exact hha
      exact (map_eq_zero_iff _ Subtype.coe_injective).1 h4
    rw [e2, map_zero]

example : RHIntake.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat :=
  fun K _ _ _ A p _ _ => residue_isAlgebraic K A p

#print axioms residue_isAlgClosed
#print axioms residue_isAlgebraic
