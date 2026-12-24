import Lib.ClassField.HeckeL.EulerProduct
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs

/-!
# The Hecke Euler data of the two proofs

OpenAI's Hecke layer (`OAI.NumberTheory.ExtendedRiemannHypothesis`: `ideleSingle`, `IsUnramifiedAt`,
`HasHeckeEulerFactors`, `IsLFunction`, on the units of Mathlib's `AdeleRing`) and grh-compact's (`locIdele`,
`CharUnramifiedAt`, `heckeCoeff`, `eulerProd`, on the units of Mathlib's `FiniteAdeleRing`) index the finite places by the
same `HeightOneSpectrum (𝓞 K)` and complete at them by the same `adicCompletion`.

* `finIncl`, `infIncl`, `finProj`, `infProj`: the finite and infinite idèles in Mathlib's idèles and back;
  `ideleSingle_eq_finIncl_locIdele`: OpenAI's `ideleSingle v` is grh-compact's `locIdele v` followed by `finIncl`.
* `finPart χ`: an OpenAI Hecke character restricted to the finite idèles, a character of grh-compact's `(𝔸f K)ˣ`;
  `isUnramifiedAt_iff_charUnramifiedAt`.
* `hasHeckeEulerFactors_iff`: OpenAI's Euler denominators are exactly `heckeEulerDen χ`, built from grh-compact's
  `heckeCoeff` with the ramified places removed.
* `isLFunction_ofReal_eq_eulerProd`: at real `s > 1` every OpenAI `L`-function of `χ` is grh-compact's `eulerProd`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeEulerStitch

open NumberField IsDedekindDomain Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter Ideles FinitePrime ideleSingle IsUnramifiedAt
  HasHeckeEulerFactors IsLFunction)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-! ## The finite and infinite idèles in Mathlib's idèles -/

/-- The finite idèles in Mathlib's idèles, `y ↦ (1, y)`. On the path: it carries grh-compact's finite idèles, where its
characters live, into OpenAI's idèles, where its Hecke characters live. -/
def finIncl : (FiniteAdeleRing (𝓞 K) K)ˣ →* Ideles K :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

/-- The infinite idèles in Mathlib's idèles, `y ↦ (y, 1)`. On the path: a character trivial on its image is one of
grh-compact's characters of infinity type `0`. -/
def infIncl : (InfiniteAdeleRing K)ˣ →* Ideles K :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

/-- The finite component of an idèle. On the path: it pulls grh-compact's characters back to OpenAI's idèles. -/
def finProj : Ideles K →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

/-- The infinite component of an idèle. On the path: with `finProj` it splits every OpenAI idèle. -/
def infProj : Ideles K →* (InfiniteAdeleRing K)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

theorem continuous_finIncl : Continuous (finIncl (K := K)) :=
  Continuous.units_map _ (continuous_const.prodMk continuous_id)

theorem continuous_finProj : Continuous (finProj (K := K)) :=
  Continuous.units_map _ continuous_snd

/-- Every idèle is its infinite part times its finite part. On the path: a character trivial at infinity is determined
by its values on the finite idèles. -/
theorem infIncl_infProj_mul_finIncl_finProj (x : Ideles K) : infIncl (infProj x) * finIncl (finProj x) = x := by
  apply Units.ext
  refine Prod.ext ?_ ?_
  · exact mul_one _
  · exact one_mul _

@[simp] theorem finProj_finIncl (y : (FiniteAdeleRing (𝓞 K) K)ˣ) : finProj (finIncl y) = y :=
  Units.ext rfl

@[simp] theorem finProj_infIncl (y : (InfiniteAdeleRing K)ˣ) : finProj (infIncl y) = 1 :=
  Units.ext rfl

/-- OpenAI's principal idèle of `x` is the infinite principal idèle times grh-compact's `principalIdele x`. On the path:
it moves OpenAI's `principal` condition onto grh-compact's characters. -/
theorem diag_eq_infIncl_mul_finIncl (x : Kˣ) :
    Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x =
      infIncl (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom x) * finIncl (principalIdele x) := by
  apply Units.ext
  refine Prod.ext ?_ ?_
  · change algebraMap K (InfiniteAdeleRing K) x = algebraMap K (InfiniteAdeleRing K) x * 1
    exact (mul_one _).symm
  · change algebraMap K (FiniteAdeleRing (𝓞 K) K) x = 1 * algebraMap K (FiniteAdeleRing (𝓞 K) K) x
    exact (one_mul _).symm

/-- **OpenAI's `ideleSingle v` is grh-compact's `locIdele v` in the finite idèles**: for every unit `x` of `K_v`,
`ideleSingle v x = finIncl (locIdele v x)`. On the path: it is the one identity under the whole dictionary between the two
proofs' Hecke `L`-functions. -/
theorem ideleSingle_eq_finIncl_locIdele (v : FinitePrime K) (x : (v.adicCompletion K)ˣ) :
    ideleSingle v x = finIncl (locIdele v x) := by
  apply Units.ext
  refine Prod.ext rfl (FiniteAdeleRing.ext K fun w => ?_)
  change RestrictedProduct.mulSingle _ v (x : v.adicCompletion K) w =
    (locIdele v x : FiniteAdeleRing (𝓞 K) K) w
  by_cases h : w = v
  · subst h
    rw [RestrictedProduct.mulSingle_eq_same, locIdele_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, locIdele_of_ne h]

/-! ## The finite part of an OpenAI Hecke character -/

/-- An OpenAI Hecke character restricted to the finite idèles, as a character of grh-compact's `(𝔸f K)ˣ`. On the path:
the object on which grh-compact's `CharUnramifiedAt`, `heckeCoeff` and `IsHeckeOfType` are evaluated. -/
def finPart (χ : HeckeCharacter K) : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ :=
  (χ.character.toMonoidHom.comp finIncl).toHomUnits

@[simp] theorem coe_finPart (χ : HeckeCharacter K) (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ((finPart χ y : ℂˣ) : ℂ) = χ.character (finIncl y) :=
  rfl

/-- A finite-order Hecke character has norm one at every idèle. On the path: it bounds grh-compact's Euler coefficients
by one, the hypothesis of its Euler product. -/
theorem norm_character (χ : HeckeCharacter K) (x : Ideles K) : ‖χ.character x‖ = 1 := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  exact Complex.norm_eq_one_of_pow_eq_one (h x) hn.ne'

/-- **OpenAI's unramified places are grh-compact's**: `IsUnramifiedAt χ v ↔ CharUnramifiedAt (finPart χ) v`. On the path:
the two proofs omit the same Euler factors. -/
theorem isUnramifiedAt_iff_charUnramifiedAt (χ : HeckeCharacter K) (v : FinitePrime K) :
    IsUnramifiedAt χ v ↔ CharUnramifiedAt (finPart χ) v := by
  unfold IsUnramifiedAt CharUnramifiedAt
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [ideleSingle_eq_finIncl_locIdele, ← Units.val_eq_one, coe_finPart]

/-- The kernel of a finite-order Hecke character is open: its values lie in the finite set of `n`-th roots of unity.
On the path: grh-compact's characters are required to have open kernel. -/
theorem isOpen_ker_character (χ : HeckeCharacter K) :
    IsOpen ((χ.character.toMonoidHom.ker : Subgroup (Ideles K)) : Set (Ideles K)) := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  let S : Finset ℂ := ((Polynomial.nthRoots n (1 : ℂ)).toFinset).erase 1
  have hS : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
  convert hS.isOpen_compl.preimage χ.character.continuous using 1
  ext x
  have hx : χ.character x ∈ (Polynomial.nthRoots n (1 : ℂ)).toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (h _))
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, Set.mem_preimage,
    Set.mem_compl_iff, S, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
  exact ⟨fun h1 _ => h1, fun h' => h' hx⟩

/-- The kernel of `finPart χ` is open. On the path: the first condition of grh-compact's `IsHeckeOfType` and of its
`algHeckeChars`, for OpenAI's characters. -/
theorem isOpen_ker_finPart (χ : HeckeCharacter K) : (finPart χ).ker.IsOpen := by
  have := (isOpen_ker_character χ).preimage continuous_finIncl
  convert this using 1
  ext y
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker,
    ← Units.val_eq_one, coe_finPart]
  rfl

/-- The places where `finPart χ` is ramified. -/
def ramifiedPlaces (χ : HeckeCharacter K) : Set (FinitePrime K) :=
  {v | ¬ CharUnramifiedAt (finPart χ) v}

/-- A finite-order Hecke character is ramified at finitely many places (grh-compact's `eventually_unramified`). On the
path: the set of omitted Euler factors stays finite, as grh-compact's Hecke theorem requires. -/
theorem finite_ramifiedPlaces (χ : HeckeCharacter K) : (ramifiedPlaces χ).Finite :=
  Filter.eventually_cofinite.1 (eventually_unramified (finPart χ) (isOpen_ker_finPart χ))

/-- A character trivial on the infinite idèles. -/
def TrivialAtInfinity (χ : HeckeCharacter K) : Prop :=
  ∀ y : (InfiniteAdeleRing K)ˣ, χ.character (infIncl y) = 1

/-- For `χ` trivial at infinity, `χ(x) = finPart χ (finProj x)` at every idèle. On the path: such a `χ` is its finite
part. -/
theorem character_eq_finPart (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) (x : Ideles K) :
    χ.character x = finPart χ (finProj x) := by
  conv_lhs => rw [← infIncl_infProj_mul_finIncl_finProj x]
  rw [map_mul, h, one_mul, coe_finPart]

/-- For `χ` trivial at infinity, `finPart χ` is trivial on grh-compact's principal idèles. On the path: the second
condition of `IsHeckeOfType (finPart χ) 0` and of `algHeckeChars` at infinity type `0`. -/
theorem finPart_principalIdele (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) (x : Kˣ) :
    finPart χ (principalIdele x) = 1 := by
  apply Units.ext
  rw [coe_finPart, Units.val_one]
  have h1 := χ.principal x
  rw [diag_eq_infIncl_mul_finIncl, map_mul, h, one_mul] at h1
  exact h1

/-! ## The Euler denominators -/

/-- grh-compact's coefficient of `finPart χ` off a set `T` of places: `ψ(ϖ_v)` at the chosen uniformizer. -/
theorem heckeCoeff_finPart_of_notMem (χ : HeckeCharacter K) {T : Set (FinitePrime K)} {v : FinitePrime K}
    (hv : v ∉ T) : heckeCoeff (finPart χ) T v = χ.character (ideleSingle v (uniformizer v)) := by
  rw [heckeCoeff, Set.indicator_of_mem (show v ∈ Tᶜ from hv), ideleSingle_eq_finIncl_locIdele]
  rfl

theorem heckeCoeff_of_mem (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) {T : Set (FinitePrime K)} {v : FinitePrime K}
    (hv : v ∈ T) : heckeCoeff ψ T v = 0 := by
  rw [heckeCoeff, Set.indicator_of_notMem (by simpa using hv)]

theorem heckeCoeff_union_of_notMem (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) {A B : Set (FinitePrime K)}
    {v : FinitePrime K} (hv : v ∉ A) : heckeCoeff ψ (A ∪ B) v = heckeCoeff ψ B v := by
  simp only [heckeCoeff, Set.indicator_apply, Set.mem_compl_iff, Set.mem_union, hv, false_or]

/-- grh-compact's coefficients of an OpenAI character have norm at most one. On the path: the hypothesis `‖a v‖ ≤ 1` of
`hasProd_eulerProd`. -/
theorem norm_heckeCoeff_finPart_le (χ : HeckeCharacter K) (T : Set (FinitePrime K)) (v : FinitePrime K) :
    ‖heckeCoeff (finPart χ) T v‖ ≤ 1 := by
  refine (norm_indicator_le_norm_self _ _).trans (le_of_eq ?_)
  change ‖((finPart χ (locIdele v (uniformizer v)) : ℂˣ) : ℂ)‖ = 1
  rw [coe_finPart, norm_character]

/-- Any uniformizer gives the same value of an unramified character: `χ(ϖ) = χ(ϖ_v)` for grh-compact's `ϖ_v`. -/
theorem character_ideleSingle_eq_of_unramified (χ : HeckeCharacter K) {v : FinitePrime K}
    (hv : IsUnramifiedAt χ v) (x : (v.adicCompletion K)ˣ) (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    χ.character (ideleSingle v x) = χ.character (ideleSingle v (uniformizer v)) := by
  have hu : Valued.v (((uniformizer v)⁻¹ * x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, v_uniformizer, hx,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  have e : x = uniformizer v * ((uniformizer v)⁻¹ * x) := by group
  rw [e, map_mul, map_mul, hv _ hu, mul_one]

/-- grh-compact's Euler denominator of `χ`: `1 − ψ(ϖ_v) N(v)^{−s}` with `ψ = finPart χ`, and `1` at the ramified
places. On the path: the denominator both proofs' Hecke `L`-functions use. -/
def heckeEulerDen (χ : HeckeCharacter K) (v : FinitePrime K) (s : ℂ) : ℂ :=
  1 - heckeCoeff (finPart χ) (ramifiedPlaces χ) v * (v.asIdeal.absNorm : ℂ) ^ (-s)

/-- grh-compact's denominators satisfy OpenAI's `HasHeckeEulerFactors`, at every uniformizer. On the path: it supplies
the `D` of OpenAI's Hecke statement from grh-compact's coefficients. -/
theorem hasHeckeEulerFactors_heckeEulerDen (χ : HeckeCharacter K) :
    HasHeckeEulerFactors χ (heckeEulerDen χ) where
  exists_uniformizer v := ⟨uniformizer v, v_uniformizer v⟩
  formula v x hx s := by
    unfold heckeEulerDen
    by_cases hv : IsUnramifiedAt χ v
    · rw [if_pos hv, heckeCoeff_finPart_of_notMem χ
        (show v ∉ ramifiedPlaces χ from fun h => h ((isUnramifiedAt_iff_charUnramifiedAt χ v).1 hv)),
        character_ideleSingle_eq_of_unramified χ hv x hx]
    · rw [if_neg hv, heckeCoeff_of_mem _
        (show v ∈ ramifiedPlaces χ from fun h => hv ((isUnramifiedAt_iff_charUnramifiedAt χ v).2 h)),
        zero_mul, sub_zero]

/-- **OpenAI's Hecke Euler denominators are grh-compact's**: `HasHeckeEulerFactors χ D ↔ D = heckeEulerDen χ`. On the
path: OpenAI's existential `D` is a single function, written in grh-compact's `heckeCoeff`. -/
theorem hasHeckeEulerFactors_iff (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ) :
    HasHeckeEulerFactors χ D ↔ D = heckeEulerDen χ := by
  refine ⟨fun h => ?_, fun h => h ▸ hasHeckeEulerFactors_heckeEulerDen χ⟩
  funext v s
  obtain ⟨x, hx⟩ := h.exists_uniformizer v
  rw [h.formula v x hx, (hasHeckeEulerFactors_heckeEulerDen χ).formula v x hx]

/-- **OpenAI's Euler denominator in grh-compact's coefficient**: for `HasHeckeEulerFactors χ D`,
`D v s = 1 − heckeCoeff (finPart χ) ∅ v · N(v)^{−s}` where `χ` is unramified at `v`, and `1` elsewhere. On the path:
OpenAI's denominators, fixed by a condition at every uniformizer, are evaluated at grh-compact's chosen one. -/
theorem eulerFactor_eq_heckeCoeff (χ : HeckeCharacter K) {D : FinitePrime K → ℂ → ℂ}
    (hD : HasHeckeEulerFactors χ D) (v : FinitePrime K) (s : ℂ) :
    D v s = if IsUnramifiedAt χ v then
      1 - heckeCoeff (finPart χ) ∅ v * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1 := by
  rw [hD.formula v (uniformizer v) (v_uniformizer v) s, heckeCoeff_finPart_of_notMem χ (Set.notMem_empty v)]

/-- **OpenAI's Hecke `L`-function at real `s > 1` is grh-compact's Euler product**: for `D` with
`HasHeckeEulerFactors χ D` and `L` an OpenAI `L`-function omitting `S`,
`L s = eulerProd (heckeCoeff (finPart χ) (S ∪ ramified)) s`. On the path: every statement of grh-compact about
`eulerProd` at real points is a statement about OpenAI's `L`. -/
theorem isLFunction_ofReal_eq_eulerProd (χ : HeckeCharacter K) {D : FinitePrime K → ℂ → ℂ}
    (hD : HasHeckeEulerFactors χ D) {S : Finset (FinitePrime K)} {L : ℂ → ℂ} (hL : IsLFunction D S L) {s : ℝ}
    (hs : 1 < s) : L s = eulerProd (heckeCoeff (finPart χ) (↑S ∪ ramifiedPlaces χ)) s := by
  obtain rfl := (hasHeckeEulerFactors_iff χ D).1 hD
  refine (hL.euler s (by simpa using hs)).unique ?_
  convert hasProd_eulerProd (norm_heckeCoeff_finPart_le χ _) hs using 1
  funext v
  split_ifs with hv
  · rw [heckeCoeff_of_mem _ (Or.inl hv), zero_mul, sub_zero, inv_one]
  · rw [heckeEulerDen, heckeCoeff_union_of_notMem _ hv]

end RH.HeckeEulerStitch
