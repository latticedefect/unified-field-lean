import Vendor.Whole.Dec31.DedekindGalois.Rabin

/-!
# Dedekind's theorem: the Frobenius element acts on the roots as `y ↦ y^p` on their reductions

Tom, 2026-12-31: the one new foundation for `Gal(Q_b) = S₁₂` (thesis ch. 5, condition C4 of Theorem 1.6.L). Neither
Mathlib nor the tree had it; Mathlib has the Frobenius element itself (`AlgHom.IsArithFrobAt.exists_of_isInvariant`,
in `Mathlib/RingTheory/Frobenius.lean`) and the Galois action of `Gal(L/ℚ)` on `𝓞 L` (`IsGaloisGroup.of_isFractionRing`,
as in Mathlib's `NumberField.exists_not_isUnramifiedAt_int_of_isGalois`).

`dedekind_frobenius`: for a monic `f ∈ ℤ[X]` and a prime `p` such that `f mod p` has no repeated root in any field of
characteristic `p` (`f′(y) ≠ 0` at each root `y`), there are an element `σ` of the Galois group of `f` over `ℚ`, a field
`k` of characteristic `p` (the residue field `𝓞 L / 𝔔` of a prime `𝔔 ∣ p` of the splitting field `L`) and an **injective**
map `ρ` from the roots of `f` in `L` to `k` (reduction mod `𝔔`) such that every `ρ r` is a root of `f` in `k` and
`ρ (σ r) = (ρ r)^p`. Everything about cycle types then follows from arithmetic in `k` (`Cycles.lean`).

Proof: `σ` is a Frobenius at `𝔔` (`σ x ≡ x^{#(ℤ/p)} = x^p mod 𝔔` on `𝓞 L`). The roots are algebraic integers, and in
`𝓞 L[X]`, `f = ∏ (X − r)` over the roots (the factorisation in `L[X]`, pulled back along the injective `𝓞 L → L`); mod `𝔔`,
`f = ∏ (X − ρ r)`. A coincidence `ρ r = ρ r'`, `r ≠ r'`, would be a double root of `f mod 𝔔`, at which `f′` vanishes.
-/

set_option autoImplicit false

namespace RH.DedekindGalois

open Polynomial NumberField

/-- The Galois group of the rational polynomial acts on its roots in its splitting field by evaluation. -/
theorem coe_gal_smul (g : ℚ[X]) (σ : g.Gal) (r : g.rootSet g.SplittingField) :
    ((σ • r : g.rootSet g.SplittingField) : g.SplittingField) = σ r := rfl

theorem isIntegral_of_root (f : ℤ[X]) (hf : f.Monic) {L : Type*} [Field L] [CharZero L] (x : L)
    (hx : aeval x (f.map (Int.castRingHom ℚ)) = 0) : IsIntegral ℤ x := by
  refine ⟨f, hf, ?_⟩
  rw [← aeval_def]
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap] at hx
  exact hx

/-- An element of `𝓞 L` with value `x`, when there is one. -/
noncomputable def liftInt {L : Type*} [Field L] [NumberField L] (x : L) : 𝓞 L :=
  Classical.epsilon fun y : 𝓞 L => algebraMap (𝓞 L) L y = x

theorem coe_liftInt {L : Type*} [Field L] [NumberField L] (x : L) (h : IsIntegral ℤ x) :
    algebraMap (𝓞 L) L (liftInt x) = x := by
  exact Classical.epsilon_spec (p := fun y : 𝓞 L => algebraMap (𝓞 L) L y = x) ⟨⟨x, h⟩, rfl⟩

/-- **Dedekind's theorem, in the form used here.** -/
theorem dedekind_frobenius (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [hp : Fact p.Prime]
    (hgs : (f.map (Int.castRingHom ℚ)).Separable)
    (hsep : ∀ (K : Type) [Field K] [CharP K p] (y : K), aeval y f = 0 → aeval y (derivative f) ≠ 0) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal, ∃ (k : Type) (_ : Field k) (_ : CharP k p)
      (ρ : (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField → k),
      Function.Injective ρ ∧ (∀ r, aeval (ρ r) f = 0) ∧ ∀ r, ρ (σ • r) = ρ r ^ p := by
  set g := f.map (Int.castRingHom ℚ) with hgdef
  set L := g.SplittingField
  have : NumberField L := ⟨⟩
  have hgm : g.Monic := hf.map _
  have hg0 : g ≠ 0 := hgm.ne_zero
  -- the Galois group acting on the ring of integers
  have : IsSplittingField ℚ L g := Polynomial.IsSplittingField.splittingField g
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := g) hgs
  have hGal := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have : Algebra.IsInvariant ℤ (𝓞 L) Gal(L/ℚ) := hGal.isInvariant
  have : SMulCommClass Gal(L/ℚ) ℤ (𝓞 L) := hGal.commutes
  -- a prime over `p`
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hPmax : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQmax, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hunder : Q.under ℤ = P := hQP.over.symm
  have hpQ : ((p : ℤ) : 𝓞 L) ∈ Q := by
    have : (p : ℤ) ∈ Q.under ℤ := by rw [hunder]; exact Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using this
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpQ
    have : ((p : ℤ) : 𝓞 L) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact this hpQ
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQ0
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hunder, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hfrob : ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = Ideal.Quotient.mk Q x ^ p := by
    intro x
    have h := hσ x
    rw [hcard, MulSemiringAction.toAlgHom_apply] at h
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  -- the residue field
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have hchar : CharP (𝓞 L ⧸ Q) p := by
    refine ⟨fun n => ?_⟩
    rw [show ((n : ℕ) : 𝓞 L ⧸ Q) = Ideal.Quotient.mk Q ((n : ℤ) : 𝓞 L) by simp,
      Ideal.Quotient.eq_zero_iff_mem]
    have : ((n : ℤ) : 𝓞 L) ∈ Q ↔ (n : ℤ) ∈ Q.under ℤ := by simp [Ideal.mem_comap]
    rw [this, hunder, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  -- the roots as algebraic integers
  have hint : ∀ r : g.rootSet L, IsIntegral ℤ (r : L) := fun r =>
    isIntegral_of_root f hf (r : L) ((mem_rootSet.1 r.2).2)
  let lift : g.rootSet L → 𝓞 L := fun r => ⟨(r : L), hint r⟩
  have hlift : ∀ r, ((lift r : 𝓞 L) : L) = r := fun r => rfl
  let ρ : g.rootSet L → 𝓞 L ⧸ Q := fun r => Ideal.Quotient.mk Q (lift r)
  -- `ρ` sends roots to roots
  have hroot : ∀ r, aeval (ρ r) f = 0 := by
    intro r
    have h1 : aeval (lift r) f = 0 := by
      apply RingOfIntegers.coe_injective
      rw [map_zero, ← aeval_algebraMap_apply]
      show aeval ((lift r : 𝓞 L) : L) f = 0
      rw [hlift]
      exact (aeval_map_algebraMap ℚ (r : L) f).symm.trans (mem_rootSet.1 r.2).2
    show aeval (Ideal.Quotient.mkₐ ℤ Q (lift r)) f = 0
    rw [aeval_algHom_apply, h1, map_zero]
  -- `ρ` intertwines `σ` and the `p`-th power
  have hsm : ∀ r, ρ (σ • r) = ρ r ^ p := by
    intro r
    have e : lift (σ • r) = σ • lift r := by
      apply RingOfIntegers.ext
      rfl
    show Ideal.Quotient.mk Q (lift (σ • r)) = _
    rw [e, hfrob]
  -- `ρ` is injective
  have hinj : Function.Injective ρ := by
    classical
    -- the factorisation of `f` over `𝓞 L`
    have hsplit : (g.map (algebraMap ℚ L)).Splits := SplittingField.splits g
    have hroots : (g.map (algebraMap ℚ L)).roots.card = (g.map (algebraMap ℚ L)).natDegree :=
      (splits_iff_card_roots.1 hsplit)
    have hfac : (((g.map (algebraMap ℚ L)).roots.map fun x => X - C x).prod) = g.map (algebraMap ℚ L) :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hgm.map _) hroots
    let liftL : L → 𝓞 L := liftInt
    have hmemint : ∀ x ∈ (g.map (algebraMap ℚ L)).roots, IsIntegral ℤ x := by
      intro x hx
      refine isIntegral_of_root f hf x ?_
      rw [mem_roots (map_ne_zero hg0), IsRoot, ← eval₂_eq_eval_map] at hx
      rw [aeval_def]; exact hx
    let G : (𝓞 L)[X] := ((g.map (algebraMap ℚ L)).roots.map fun x => X - C (liftL x)).prod
    have hGmap : G.map (algebraMap (𝓞 L) L) = g.map (algebraMap ℚ L) := by
      rw [← hfac, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun x hx => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, liftL]
      rw [coe_liftInt x (hmemint x hx)]
    have hfO : G = f.map (algebraMap ℤ (𝓞 L)) := by
      apply map_injective _ RingOfIntegers.coe_injective
      have hgL : g.map (algebraMap ℚ L) = f.map (algebraMap ℤ L) := by
        have := Polynomial.map_map (Int.castRingHom ℚ) (algebraMap ℚ L) f
        rw [show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L from RingHom.ext_int _ _] at this
        exact this
      rw [hGmap, hgL, Polynomial.map_map]
      congr 1
      try exact RingHom.ext_int _ _
    -- reduce mod `𝔔`
    set fk := f.map (algebraMap ℤ (𝓞 L ⧸ Q))
    have hfk : fk = ((g.map (algebraMap ℚ L)).roots.map fun x =>
        X - C (Ideal.Quotient.mk Q (liftL x))).prod := by
      have := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) hfO
      rw [Polynomial.map_map] at this
      rw [show fk = f.map ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 L))) by
        congr 1; try exact RingHom.ext_int _ _, ← this, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    have hfk0 : fk ≠ 0 := (hf.map _).ne_zero
    have hrootsk : fk.roots = (g.map (algebraMap ℚ L)).roots.map fun x => Ideal.Quotient.mk Q (liftL x) := by
      have e : ((g.map (algebraMap ℚ L)).roots.map fun x => X - C (Ideal.Quotient.mk Q (liftL x))) =
          (((g.map (algebraMap ℚ L)).roots.map fun x => Ideal.Quotient.mk Q (liftL x)).map fun a => X - C a) := by
        rw [Multiset.map_map]; rfl
      rw [hfk, e, roots_multiset_prod_X_sub_C]
    -- no repeated root mod `𝔔`
    have hnodup : fk.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      by_contra hc
      push Not at hc
      rw [count_roots] at hc
      have hdr := (one_lt_rootMultiplicity_iff_isRoot hfk0).1 hc
      apply hsep (𝓞 L ⧸ Q) y
      · rw [aeval_def, eval₂_eq_eval_map]; exact hdr.1
      · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]; exact hdr.2
    intro r s hrs
    rw [hrootsk] at hnodup
    have hr : (r : L) ∈ (g.map (algebraMap ℚ L)).roots := Multiset.mem_toFinset.1 r.2
    have hs : (s : L) ∈ (g.map (algebraMap ℚ L)).roots := Multiset.mem_toFinset.1 s.2
    have hnd : (g.map (algebraMap ℚ L)).roots.Nodup := Multiset.Nodup.of_map _ hnodup
    have key := (Multiset.inj_on_of_nodup_map hnodup) (r : L) hr (s : L) hs
    apply Subtype.ext
    apply key
    have er : liftL (r : L) = lift r := RingOfIntegers.ext (coe_liftInt _ (hint r))
    have es : liftL (s : L) = lift s := RingOfIntegers.ext (coe_liftInt _ (hint s))
    rw [er, es]
    exact hrs
  exact ⟨σ, 𝓞 L ⧸ Q, inferInstance, hchar, ρ, hinj, hroot, hsm⟩

end RH.DedekindGalois
