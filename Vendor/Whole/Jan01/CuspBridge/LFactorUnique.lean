import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# Cusp bridge, part B5: constantterm/gln's local L-factor pins its multiset

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5 (gln's roots against the Hecke
roots of the spherical forms).

gln defines the local roots of a cuspidal representation `π` at a finite place `v` as
`π.roots v = ε β, ∀ c : π.Component v, IsLFactor β c.coefficients`, where `IsLFactor β C` says: `0 ∉ β`, and for every additive
Haar measure `μ` on `K_v`, every test function `Φ` and coefficient `c ∈ C` have a quotient `F` in the Laurent span of `q^{−s}`
with `F(s) = ∏_{z∈β}(1 − z q^{−s}) · ∫ Φ c |det|^{s−(n+1)/2}` on `Re s ≥ (n+1)/2`, and these quotients span the Laurent
polynomials. This file proves, with no hypothesis on the representation:

* `isCompact_adicCompletionIntegers`, `instLocallyCompactSpace`: `O_v` is compact and `K_v` locally compact, so an additive
  Haar measure on `K_v` exists and `IsLFactor` is not vacuous. The proof is the one in Alpöge's port
  (`Ports/AlpogeRow0b/GroundTheory/GlobalFields/LocalAtPlace.lean`), copied by hand with its residue-field lemmas.
* `laurent_repr`: every element of gln's `laurent v` is `s ↦ Q(q^{−s}) / (q^{−s})^N` for a polynomial `Q`.
* `eulerPoly`, `eval_eulerPoly`, `roots_eulerPoly`: `∏_{z∈β}(1 − zX)` as a polynomial, with roots `β⁻¹` when `0 ∉ β`.
* `eulerPoly_dvd` (main step): if `IsLFactor β C` and `IsLFactor β' C` (the same `C`), then `∏(1 − zX)` over `β` divides the
  one over `β'`. From the span clause of `β`, `1 = Σ λ_j F_j`, so `Σ λ_j Z_j = 1/P_β` on the half plane; the quotients of the
  same `(Φ_j, c_j)` for `β'` sum to the Laurent polynomial `P_β'/P_β`; so `X^N P_β' = Q P_β` on infinitely many `X = q^{−t}`,
  hence as polynomials, and `P_β` is prime to `X`.
* `isLFactor_unique` (main): **`IsLFactor β C → IsLFactor β' C → β = β'`**, for every place, rank and set `C`.
* `roots_eq_of_forall` (main): if `π` has a component at `v` and every component has L-factor `a`, then `π.roots v = a`.
* `roots_eq_of_component`: if some `β` is an L-factor for every component (so gln's `roots` is well defined) and one component
  has L-factor `a`, then `π.roots v = a`.

So gln's `roots` is determined by the L-factor of **one** component. What this file does not prove: that the L-factor of the
spherical component is the Satake multiset `a` of `Sat v φ a` (the unramified Godement–Jacquet computation), which is not written; for the wave vectors gln's
`IsAdelisation₂.sat` gives the Satake parameters instead (`WaveVector.lean`). No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial MeasureTheory
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.GLnGalois.GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

namespace RH.CuspBridge.LFactor

/-! ## 1. `K_v` is locally compact (after Alpöge's port) -/

section compact

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem algebraMap_mem_maximalIdeal_iff (r : 𝓞 K) :
    algebraMap (𝓞 K) (v.adicCompletionIntegers K) r ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ r ∈ v.asIdeal := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem, not_not]

theorem exists_algebraMap_sub_mem (x : v.adicCompletionIntegers K) :
    ∃ r : 𝓞 K, x - algebraMap (𝓞 K) (v.adicCompletionIntegers K) r ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  have hnhds : {y : v.adicCompletion K | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) :=
    Valued.mem_nhds.2 ⟨1, fun y hy ↦ by simpa [Valuation.restrict_lt_one_iff] using hy⟩
  obtain ⟨k, hk⟩ := (denseRange_algebraMap (K := K) v).mem_nhds hnhds
  have hk' : Valued.v ((x : v.adicCompletion K) - (k : v.adicCompletion K)) < 1 := by
    rw [Valuation.map_sub_swap]; exact hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    have : (k : v.adicCompletion K) = (x : v.adicCompletion K) -
        ((x : v.adicCompletion K) - (k : v.adicCompletion K)) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le x.2 hk'.le)
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨r, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  refine ne_of_lt ?_
  have hr' : Valued.v (algebraMap K (v.adicCompletion K) (k - algebraMap (𝓞 K) K r)) < 1 := by
    rw [Valuation.map_sub_swap] at hr
    have := valuedAdicCompletion_eq_valuation' (R := 𝓞 K) v (k - algebraMap (𝓞 K) K r)
    exact this.trans_lt (by simpa using hr)
  have : ((x - algebraMap (𝓞 K) (v.adicCompletionIntegers K) r : v.adicCompletionIntegers K) :
      v.adicCompletion K) = ((x : v.adicCompletion K) - (k : v.adicCompletion K)) +
        algebraMap K (v.adicCompletion K) (k - algebraMap (𝓞 K) K r) := by
    rw [map_sub]
    simp [algebraMap_adicCompletion]
  rw [this]
  exact Valuation.map_add_lt _ hk' hr'

/-- The residue map `𝓞_K → O_v/𝔪_v`. -/
def toResidue : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (IsLocalRing.residue _).comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))

theorem ker_toResidue : RingHom.ker (toResidue v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, toResidue, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    algebraMap_mem_maximalIdeal_iff]

theorem toResidue_surjective : Function.Surjective (toResidue v) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem v x
  exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩

/-- `𝓞_K/v ≃ O_v/𝔪_v`. -/
def residueEquiv : (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_toResidue v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toResidue_surjective v))

instance instFiniteResidue : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  haveI := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv _ (residueEquiv v).toEquiv

theorem isClosed_adicCompletionIntegers :
    IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  (Valued.isClopen_integer (v.adicCompletion K)).isClosed

theorem isOpen_adicCompletionIntegers :
    IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  Valued.isOpen_valuationSubring _

/-- **`O_v` is compact.** -/
theorem isCompact_adicCompletionIntegers :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have : CompleteSpace (Valued.integer (v.adicCompletion K)) :=
    (isClosed_adicCompletionIntegers v).completeSpace_coe
  have : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) :=
    inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K))
  have : Finite (Valued.ResidueField (v.adicCompletion K)) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
  have h : CompactSpace (Valued.integer (v.adicCompletion K)) :=
    Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.2
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isCompact_iff_compactSpace.2 h

/-- **`K_v` is locally compact.** -/
instance instLocallyCompactSpace : LocallyCompactSpace (v.adicCompletion K) :=
  (isCompact_adicCompletionIntegers v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((isOpen_adicCompletionIntegers v).mem_nhds (v.adicCompletionIntegers K).zero_mem)

end compact

/-! ## 2. Laurent polynomials in `q^{−s}` -/

section laurent

variable {K : Type} [Field K] [NumberField K] (v : Pl K)

theorem one_lt_q : (1 : ℝ) < q v := by
  unfold q
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem q_pos : (0 : ℝ) < q v := lt_trans one_pos (one_lt_q v)

theorem qs_ne_zero (s : ℂ) : qs v s ≠ 0 := by
  unfold qs
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h, -⟩
  exact (q_pos v).ne' (by exact_mod_cast h)

/-- On real `t`, `q^{−t}` is the real power. -/
theorem qs_ofReal (t : ℝ) : qs v (t : ℂ) = ((q v ^ (-t) : ℝ) : ℂ) := by
  unfold qs
  rw [Complex.ofReal_cpow (q_pos v).le]
  push_cast
  rfl

theorem qs_injective_real : Function.Injective fun t : ℝ => qs v (t : ℂ) := by
  intro t t' h
  simp only [qs_ofReal] at h
  have h' : q v ^ (-t) = q v ^ (-t') := by exact_mod_cast h
  exact neg_injective ((Real.rpow_right_inj (q_pos v) (one_lt_q v).ne').1 h')

/-- **Every element of `laurent v` is `Q(q^{−s})/(q^{−s})^N`.** -/
theorem laurent_repr {F : ℂ → ℂ} (hF : F ∈ laurent v) :
    ∃ N : ℕ, ∃ Q : ℂ[X], ∀ s, qs v s ^ N * F s = Q.eval (qs v s) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rcases Int.eq_nat_or_neg j with ⟨m, rfl | rfl⟩
    · exact ⟨0, X ^ m, fun s => by simp⟩
    · refine ⟨m, 1, fun s => ?_⟩
      simp only [zpow_neg, zpow_natCast, eval_one]
      exact mul_inv_cancel₀ (pow_ne_zero _ (qs_ne_zero v s))
  | zero => exact ⟨0, 0, fun s => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, Q₁, h₁⟩ := hx
    obtain ⟨N₂, Q₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, X ^ N₂ * Q₁ + X ^ N₁ * Q₂, fun s => ?_⟩
    simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← h₁, ← h₂]
    ring
  | smul c x _ hx =>
    obtain ⟨N, Q, h⟩ := hx
    refine ⟨N, C c * Q, fun s => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, ← h]
    ring

end laurent

/-! ## 3. The Euler polynomial -/

/-- `∏_{z∈β} (1 − zX)`. -/
def eulerPoly (β : Multiset ℂ) : ℂ[X] := (β.map fun z => 1 - C z * X).prod

theorem eval_eulerPoly (β : Multiset ℂ) (x : ℂ) : (eulerPoly β).eval x = eulerFactorPolynomial β x := by
  unfold eulerPoly eulerFactorPolynomial
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp

theorem eulerPoly_eval_zero (β : Multiset ℂ) : (eulerPoly β).eval 0 = 1 := by
  rw [eval_eulerPoly]
  unfold eulerFactorPolynomial
  simp

theorem eulerPoly_ne_zero (β : Multiset ℂ) : eulerPoly β ≠ 0 := by
  intro h
  have := eulerPoly_eval_zero β
  rw [h, eval_zero] at this
  exact zero_ne_one this

theorem roots_factor {z : ℂ} (hz : z ≠ 0) : (1 - C z * X : ℂ[X]).roots = {z⁻¹} := by
  have : (1 - C z * X : ℂ[X]) = C (-z) * (X - C z⁻¹) := by
    rw [mul_sub, ← C_mul]
    simp only [neg_mul, mul_inv_cancel₀ hz, C_neg, C_1]
    ring
  rw [this, roots_C_mul _ (neg_ne_zero.2 hz), roots_X_sub_C]

/-- **The roots of `∏(1 − zX)` are the `z⁻¹`.** -/
theorem roots_eulerPoly {β : Multiset ℂ} (h0 : (0 : ℂ) ∉ β) : (eulerPoly β).roots = β.map (·⁻¹) := by
  unfold eulerPoly
  rw [roots_multiset_prod]
  · rw [Multiset.bind_map, ← Multiset.bind_singleton]
    exact Multiset.bind_congr fun z hz => roots_factor (fun h => h0 (h ▸ hz))
  · intro hm
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.1 hm
    have := congrArg (eval 0) hz
    simp at this

theorem eq_of_roots_eq {β β' : Multiset ℂ} (h0 : (0 : ℂ) ∉ β) (h0' : (0 : ℂ) ∉ β')
    (h : (eulerPoly β).roots = (eulerPoly β').roots) : β = β' := by
  rw [roots_eulerPoly h0, roots_eulerPoly h0'] at h
  exact Multiset.map_injective inv_injective h

theorem isCoprime_X_pow (β : Multiset ℂ) (N : ℕ) : IsCoprime (eulerPoly β) (X ^ N) := by
  apply IsCoprime.pow_right
  have hdvd : (X : ℂ[X]) ∣ eulerPoly β - 1 := by
    rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, eulerPoly_eval_zero, coeff_one_zero, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨1, -r, ?_⟩
  rw [one_mul, sub_eq_iff_eq_add.1 hr]
  ring

/-! ## 4. Uniqueness -/

section unique

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

attribute [local instance] RH.GLnGalois.GeneralLinearForms.MainStatements₂.borelLocal

instance instBorel : BorelSpace (v.adicCompletion K) := ⟨rfl⟩

/-- **Main step.** Two L-factors of the same set of coefficients: the first Euler polynomial divides the second. -/
theorem eulerPoly_dvd {β β' : Multiset ℂ} {C : Set (GeneralLinearAtPlace v n → ℂ)}
    (h : IsLFactor β C) (h' : IsLFactor β' C) : eulerPoly β ∣ eulerPoly β' := by
  obtain ⟨-, hβ⟩ := h
  obtain ⟨-, hβ'⟩ := h'
  let μ : Measure (v.adicCompletion K) := Measure.addHaar
  obtain ⟨-, hspan⟩ := hβ μ
  obtain ⟨hall', -⟩ := hβ' μ
  have h1 : (fun _ : ℂ => (1 : ℂ)) ∈ laurent v :=
    Submodule.subset_span ⟨0, by funext s; simp⟩
  rw [← hspan, Submodule.mem_span_set'] at h1
  obtain ⟨k, f, g, hsum⟩ := h1
  choose Φ hΦ c hc hq using fun i => (g i).2
  choose F' hF' using fun i => hall' (Φ i) (hΦ i) (c i) (hc i)
  have hG' : (∑ i, f i • F' i) ∈ laurent v :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hF' i).1
  obtain ⟨N, Q, hNQ⟩ := laurent_repr v hG'
  -- the identity on the real half line
  have key : ∀ t : ℝ, ((n : ℝ) + 1) / 2 ≤ t →
      (X ^ N * eulerPoly β').eval (qs v (t : ℂ)) = (Q * eulerPoly β).eval (qs v (t : ℂ)) := by
    intro t ht
    have hre : ((n : ℝ) + 1) / 2 ≤ (t : ℂ).re := by simpa using ht
    set x := qs v (t : ℂ)
    set Z : Fin k → ℂ := fun i => ∫ y, integrand (Φ i) (c i) (t : ℂ) y ∂onMatrices μ n
    have e1 : (1 : ℂ) = eulerFactorPolynomial β x * ∑ i, f i * Z i := by
      have := congrFun hsum (t : ℂ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [((hq i).2 (t : ℂ) hre).2]
      ring
    have e2 : (∑ i, f i • F' i) (t : ℂ) = eulerFactorPolynomial β' x * ∑ i, f i * Z i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [((hF' i).2 (t : ℂ) hre).2]
      ring
    have e3 := hNQ (t : ℂ)
    simp only [eval_mul, eval_pow, eval_X, eval_eulerPoly]
    have e4 : (eulerFactorPolynomial β' x * ∑ i, f i * Z i) * eulerFactorPolynomial β x =
        eulerFactorPolynomial β' x := by
      rw [mul_assoc, mul_comm (∑ i, f i * Z i), ← e1, mul_one]
    rw [← e3, e2, mul_assoc (qs v (t : ℂ) ^ N), e4]
  have hpoly : X ^ N * eulerPoly β' = Q * eulerPoly β := by
    apply eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := (fun t : ℝ => qs v (t : ℂ)) '' Set.Ici (((n : ℝ) + 1) / 2))
    · rintro _ ⟨t, ht, rfl⟩
      exact key t ht
    · exact (Set.Ici_infinite _).image (qs_injective_real v).injOn
  have hd : eulerPoly β ∣ eulerPoly β' * X ^ N := ⟨Q, by rw [mul_comm _ (X ^ N), hpoly, mul_comm]⟩
  exact (isCoprime_X_pow β N).dvd_of_dvd_mul_right hd

/-- **gln's L-factor determines its multiset**: for every place, rank and set of coefficients. -/
theorem isLFactor_unique {β β' : Multiset ℂ} {C : Set (GeneralLinearAtPlace v n → ℂ)}
    (h : IsLFactor β C) (h' : IsLFactor β' C) : β = β' :=
  eq_of_roots_eq h.1 h'.1 (le_antisymm (roots.le_of_dvd (eulerPoly_ne_zero _) (eulerPoly_dvd h h'))
    (roots.le_of_dvd (eulerPoly_ne_zero _) (eulerPoly_dvd h' h)))

end unique

/-! ## 5. gln's roots -/

section roots

variable {K : Type} [Field K] [NumberField K] (π : CuspidalRep K) (v : Pl K)

/-- **gln's roots from one component**, when an L-factor common to all components exists. -/
theorem roots_eq_of_component (c₀ : π.Component v) {a : Multiset ℂ} (ha : IsLFactor a c₀.coefficients)
    (hex : ∃ β, ∀ c : π.Component v, IsLFactor β c.coefficients) : π.roots v = a :=
  isLFactor_unique (Classical.epsilon_spec hex c₀) ha

/-- **gln's roots**: if `π` has a component at `v` and every component has L-factor `a`, then `π.roots v = a`. -/
theorem roots_eq_of_forall [Nonempty (π.Component v)] {a : Multiset ℂ}
    (ha : ∀ c : π.Component v, IsLFactor a c.coefficients) : π.roots v = a :=
  roots_eq_of_component π v (Classical.arbitrary _) (ha _) ⟨a, ha⟩

end roots

end RH.CuspBridge.LFactor

#print axioms RH.CuspBridge.LFactor.isLFactor_unique
#print axioms RH.CuspBridge.LFactor.roots_eq_of_forall
#print axioms RH.CuspBridge.LFactor.roots_eq_of_component
