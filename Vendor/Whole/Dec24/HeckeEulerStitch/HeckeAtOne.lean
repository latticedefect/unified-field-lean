import Vendor.Whole.Dec24.HeckeEulerStitch.EulerDictionary
import Lib.ClassField.HeckeL.HeckeContinuation

/-!
# grh-compact's Hecke theorem at `s = 1` for OpenAI's Hecke `L`-functions

OpenAI's statements about a Hecke `L`-function (`IsLFunction`, `RegularOffCriticalLine`) cover `Re s > 1` and the open
strip `0 < Re s < 1`. grh-compact proves, on the real line, that the Euler product of a Hecke character `ψ` of type `n`
(`IsHeckeOfType ψ n`) is continuous on `[1, ∞)` and nonzero at `1` when `ψ² ≠ 1` (`exists_hasPrimeDensity`,
`eulerProd_ne_zero`).

* `isHeckeOfType_finPart`: an OpenAI Hecke character trivial at infinity has `IsHeckeOfType (finPart χ) 0`.
* `analyticAt_ne_zero_of_tendsto_ofReal`: a function meromorphic in normal form at `1` with a nonzero limit along
  real `s ↓ 1` is analytic and nonzero at `1`.
* `isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType`: every OpenAI `L`-function of a `χ` with
  `IsHeckeOfType (finPart χ) n` and `(finPart χ)² ≠ 1` is analytic and nonzero at `s = 1`;
  `isLFunction_analyticAt_one_ne_zero`: the same for `χ` trivial at infinity with `χ² ≠ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeEulerStitch

open NumberField IsDedekindDomain Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter Ideles FinitePrime HasHeckeEulerFactors IsLFunction)

variable {K : Type} [Field K] [NumberField K]

/-- **An OpenAI Hecke character trivial at infinity is grh-compact's Hecke character of type 0**:
`IsHeckeOfType (finPart χ) 0`. On the path: it is the hypothesis of grh-compact's Hecke theorem at `s = 1`, met by
OpenAI's characters. -/
theorem isHeckeOfType_finPart [PlaceEmbedding K] (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) :
    IsHeckeOfType (finPart χ) 0 :=
  ⟨isOpen_ker_finPart χ, fun x => by simp [finPart_principalIdele χ h x]⟩

/-- For `χ` trivial at infinity, `χ² ≠ 1` on the idèles gives `(finPart χ)² ≠ 1`. -/
theorem finPart_sq_ne_one (χ : HeckeCharacter K) (h : TrivialAtInfinity χ)
    (h2 : ∃ x : Ideles K, χ.character x ^ 2 ≠ 1) : finPart χ ^ 2 ≠ 1 := by
  intro hsq
  obtain ⟨x, hx⟩ := h2
  apply hx
  rw [character_eq_finPart χ h x]
  have := congrArg (fun f : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ => ((f (finProj x) : ℂˣ) : ℂ)) hsq
  simpa using this

/-- A function meromorphic in normal form at `1` whose values at real `s ↓ 1` tend to `c ≠ 0` is analytic at `1` with
nonzero value. On the path: it turns grh-compact's real-variable Hecke theorem into a statement about OpenAI's complex
`L`-function. -/
theorem analyticAt_ne_zero_of_tendsto_ofReal {L : ℂ → ℂ} (hL : MeromorphicNFAt L 1) {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun s : ℝ => L s) (𝓝[>] 1) (𝓝 c)) : AnalyticAt ℂ L 1 ∧ L 1 ≠ 0 := by
  have hr : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [Complex.ofReal_eq_one] using (Set.mem_Ioi.1 hs).ne'
  have h0 : meromorphicOrderAt L 1 = 0 := by
    rcases lt_trichotomy (meromorphicOrderAt L 1) 0 with hlt | heq | hgt
    · exfalso
      have h1 := (tendsto_cobounded_of_meromorphicOrderAt_neg hlt).comp hr
      rw [← tendsto_norm_atTop_iff_cobounded] at h1
      exact not_tendsto_atTop_of_tendsto_nhds h.norm h1
    · exact heq
    · exact absurd (tendsto_nhds_unique h ((tendsto_zero_of_meromorphicOrderAt_pos hgt).comp hr)) hc
  exact ⟨hL.meromorphicOrderAt_nonneg_iff_analyticAt.1 h0.ge, hL.meromorphicOrderAt_eq_zero_iff.1 h0⟩

/-- **grh-compact's Hecke theorem at `s = 1` for OpenAI's `L`-functions**: for an OpenAI finite-order Hecke character
`χ` whose finite part is a grh-compact Hecke character of some type `n` (`IsHeckeOfType (finPart χ) n`) with
`(finPart χ)² ≠ 1`, every `L` with `IsLFunction D S L` for `χ`'s Euler denominators `D` is analytic at `1` with
`L 1 ≠ 0`. On the path: the point `s = 1`, which OpenAI's Hecke statement leaves out, is supplied by grh-compact's
`exists_hasPrimeDensity` and `eulerProd_ne_zero` through `isLFunction_ofReal_eq_eulerProd`. -/
theorem isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType [PlaceEmbedding K] (χ : HeckeCharacter K)
    {n : InfinitePlace K → ℤ} (hT : IsHeckeOfType (finPart χ) n) (hsq : finPart χ ^ 2 ≠ 1)
    {D : FinitePrime K → ℂ → ℂ} (hD : HasHeckeEulerFactors χ D) {S : Finset (FinitePrime K)} {L : ℂ → ℂ}
    (hL : IsLFunction D S L) : AnalyticAt ℂ L 1 ∧ L 1 ≠ 0 := by
  have h0 : finPart χ ≠ 1 := fun e => hsq (by
    rw [e]
    ext y
    simp)
  have hS : (↑S ∪ ramifiedPlaces χ : Set (FinitePrime K)).Finite :=
    S.finite_toSet.union (finite_ramifiedPlaces χ)
  obtain ⟨hcont, -⟩ := hT.exists_hasPrimeDensity hS h0
  have hne := hT.eulerProd_ne_zero hS hsq (le_refl 1)
  refine analyticAt_ne_zero_of_tendsto_ofReal (hL.nf (Set.mem_univ 1)) hne ?_
  have hw := ((hcont 1 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self).tendsto
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (isLFunction_ofReal_eq_eulerProd χ hD hL hs).symm

/-- **Hecke's theorem at `s = 1` for OpenAI's characters whose finite part is trivial on `Kˣ`**: for an OpenAI
finite-order Hecke character `χ` with `finPart χ (principalIdele x) = 1` for every `x : Kˣ` and `(finPart χ)² ≠ 1`, every
`L` with `IsLFunction D S L` for `χ`'s Euler denominators is analytic at `1` with `L 1 ≠ 0`. On the path:
`isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType` at `n = 0`, with the hypotheses on grh-compact's side. -/
theorem isLFunction_analyticAt_one_ne_zero_of_finPart (χ : HeckeCharacter K)
    (hp : ∀ x : Kˣ, finPart χ (principalIdele x) = 1) (hsq : finPart χ ^ 2 ≠ 1) {D : FinitePrime K → ℂ → ℂ}
    (hD : HasHeckeEulerFactors χ D) {S : Finset (FinitePrime K)} {L : ℂ → ℂ} (hL : IsLFunction D S L) :
    AnalyticAt ℂ L 1 ∧ L 1 ≠ 0 :=
  isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType χ (n := 0)
    ⟨isOpen_ker_finPart χ, fun x => by simp [hp x]⟩ hsq hD hL

/-- **Hecke's theorem at `s = 1` for OpenAI's characters trivial at infinity**: for an OpenAI finite-order Hecke
character `χ` trivial on the infinite idèles with `χ² ≠ 1`, every `L` with `IsLFunction D S L` for `χ`'s Euler
denominators is analytic at `1` with `L 1 ≠ 0`. On the path: `isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType` at
`n = 0`, with both hypotheses read off OpenAI's character. -/
theorem isLFunction_analyticAt_one_ne_zero (χ : HeckeCharacter K) (h : TrivialAtInfinity χ)
    (h2 : ∃ x : Ideles K, χ.character x ^ 2 ≠ 1) {D : FinitePrime K → ℂ → ℂ} (hD : HasHeckeEulerFactors χ D)
    {S : Finset (FinitePrime K)} {L : ℂ → ℂ} (hL : IsLFunction D S L) : AnalyticAt ℂ L 1 ∧ L 1 ≠ 0 :=
  isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType χ (isHeckeOfType_finPart χ h) (finPart_sq_ne_one χ h h2) hD hL

end RH.HeckeEulerStitch
