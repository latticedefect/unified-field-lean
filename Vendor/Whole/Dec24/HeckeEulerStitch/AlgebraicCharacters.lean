import Vendor.Whole.Dec24.HeckeEulerStitch.EulerDictionary
import Lib.ClassField.Places.AdeleNorm

/-!
# OpenAI's Hecke characters trivial at infinity are grh-compact's algebraic Hecke characters of infinity type 0

OpenAI's `HeckeCharacter K` is a continuous finite-order character of the idèles `(𝔸_K)ˣ` trivial on `Kˣ`. grh-compact's
`AlgHeckeChar K` (`algHeckeChars K`, the characters its Artin map and class field theory run on) is a pair `(θ, n)` of a
character `θ` of the finite idèles with open kernel and an infinity type `n ∈ ℤ^{Hom(K, ℂ)}`, with
`θ(x) = ∏_σ σ(x)^{−n_σ}` on `Kˣ`.

* `toAlgHeckeChar χ h`: for `χ` trivial at infinity, `(finPart χ, 0)`.
* `ofAlgHeckeChar θ h`: for `θ` of infinity type `0`, the character `x ↦ θ(x_fin)` of the idèles; it has finite order
  because the kernel of `θ` is open and contains the principal idèles, so it has finite index
  (`finiteIndex_idele_subgroup_of_isOpen`).
* `algHeckeCharEquiv`: the two constructions are inverse to each other.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeEulerStitch

open NumberField IsDedekindDomain
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter Ideles FinitePrime IsUnramifiedAt)

variable {K : Type} [Field K] [NumberField K]

/-- Two OpenAI Hecke characters with the same values are equal. -/
theorem heckeCharacter_ext {χ χ' : HeckeCharacter K} (h : ∀ x, χ.character x = χ'.character x) : χ = χ' := by
  cases χ
  cases χ'
  congr
  ext x
  exact h x

/-- **An OpenAI Hecke character trivial at infinity is a grh-compact algebraic Hecke character of infinity type 0**:
`(finPart χ, 0)`. On the path: it puts OpenAI's characters into the group on which grh-compact's Artin map and class
field theory are stated. -/
def toAlgHeckeChar (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) : AlgHeckeChar K :=
  ⟨(finPart χ, 1), isOpen_ker_finPart χ, fun x => by simp [finPart_principalIdele χ h x]⟩

theorem toAlgHeckeChar_fst (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) :
    (toAlgHeckeChar χ h).1.1 = finPart χ :=
  rfl

/-- OpenAI's unramified places of `χ` are grh-compact's unramified places of `toAlgHeckeChar χ`. -/
theorem isUnramifiedAt_iff_toAlgHeckeChar (χ : HeckeCharacter K) (h : TrivialAtInfinity χ) (v : FinitePrime K) :
    IsUnramifiedAt χ v ↔ CharUnramifiedAt (toAlgHeckeChar χ h).1.1 v :=
  isUnramifiedAt_iff_charUnramifiedAt χ v

/-- The idèle character `x ↦ θ(x_fin)` of a character `θ` of the finite idèles. -/
def finPullback (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) : Ideles K →* ℂ :=
  (Units.coeHom ℂ).comp (θ.comp finProj)

theorem isOpen_ker_finPullback {θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} (hθ : θ.ker.IsOpen) :
    (finPullback θ).ker.IsOpen := by
  have := hθ.preimage continuous_finProj
  convert this using 1
  ext x
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]
  exact Units.val_eq_one

/-- **A grh-compact algebraic Hecke character of infinity type 0 is an OpenAI Hecke character**: `x ↦ θ(x_fin)`. It is
continuous because its kernel is open, trivial on `Kˣ` because `θ(x) = ∏_σ σ(x)^0 = 1` there, and of finite order
because `ker θ` is open and contains every principal idèle, so has finite index. On the path: the inverse of
`toAlgHeckeChar`. -/
def ofAlgHeckeChar (θ : AlgHeckeChar K) (h : θ.1.2 = 1) : HeckeCharacter K where
  character :=
    { toMonoidHom := finPullback θ.1.1
      continuous_toFun := Continuous.of_isOpen_ker _ (isOpen_ker_finPullback θ.2.1) }
  principal x := by
    change ((θ.1.1 (finProj (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x)) : ℂˣ) : ℂ) = 1
    have e : finProj (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = principalIdele x :=
      Units.ext rfl
    rw [e, θ.2.2 x, h]
    simp
  finite_order := by
    have hp : ∀ x : Kˣ, θ.1.1 (principalIdele x) = 1 := fun x => by
      apply Units.ext
      rw [θ.2.2 x, h]
      simp
    have hfi := finiteIndex_idele_subgroup_of_isOpen θ.1.1.ker θ.2.1 fun x _ => hp x
    refine ⟨θ.1.1.ker.index, Nat.pos_of_ne_zero hfi.index_ne_zero, fun x => ?_⟩
    change ((θ.1.1 (finProj x) : ℂˣ) : ℂ) ^ θ.1.1.ker.index = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, θ.1.1.ker.pow_index_mem (finProj x), Units.val_one]

theorem ofAlgHeckeChar_apply (θ : AlgHeckeChar K) (h : θ.1.2 = 1) (x : Ideles K) :
    (ofAlgHeckeChar θ h).character x = θ.1.1 (finProj x) :=
  rfl

theorem trivialAtInfinity_ofAlgHeckeChar (θ : AlgHeckeChar K) (h : θ.1.2 = 1) :
    TrivialAtInfinity (ofAlgHeckeChar θ h) := fun y => by
  rw [ofAlgHeckeChar_apply, finProj_infIncl, map_one, Units.val_one]

/-- **OpenAI's Hecke characters trivial at infinity are grh-compact's algebraic Hecke characters of infinity type 0**:
`toAlgHeckeChar` and `ofAlgHeckeChar` are inverse bijections. On the path: the two proofs' independent class field
theories (grh-compact's `Lib.ClassField`, OpenAI's `Transcendence.Arith.CFT`) are stated on the same characters. -/
def algHeckeCharEquiv :
    {χ : HeckeCharacter K // TrivialAtInfinity χ} ≃ {θ : AlgHeckeChar K // θ.1.2 = 1} where
  toFun χ := ⟨toAlgHeckeChar χ.1 χ.2, rfl⟩
  invFun θ := ⟨ofAlgHeckeChar θ.1 θ.2, trivialAtInfinity_ofAlgHeckeChar θ.1 θ.2⟩
  left_inv χ := Subtype.ext <| heckeCharacter_ext fun x => by
    rw [ofAlgHeckeChar_apply, character_eq_finPart χ.1 χ.2 x]
    rfl
  right_inv θ := Subtype.ext <| Subtype.ext <| Prod.ext (MonoidHom.ext fun y => Units.ext <| by
      change (ofAlgHeckeChar θ.1 θ.2).character (finIncl y) = _
      rw [ofAlgHeckeChar_apply, finProj_finIncl]) θ.2.symm

end RH.HeckeEulerStitch
