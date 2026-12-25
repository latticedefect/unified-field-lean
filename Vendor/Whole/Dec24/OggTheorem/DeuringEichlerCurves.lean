import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerRoot
import Vendor.Whole.Dec23.FltInputs.OggFrobenius
import Vendor.Whole.Dec23.FltInputs.FromFlt
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd
import Vendor.Whole.Dec15.CdData.HePlace
import Vendor.Whole.Dec15.CdData.ClassFinite

/-!
# The `𝔽_p`-rational supersingular `j` inject into the classes with a square root of `−p`

Over an algebraically closed `κ` of characteristic `p`, algebraic over `𝔽_p`, take a definite `ℍ[ℚ, a, b]` ramified exactly
at `p` and a maximal order `Λ`. The Fermat tree's Čerednik–Drinfeld matching `Φ₁ : ClassSet ≃ ssPlaces` sends the class of
`x` to a place whose curves have endomorphism ring `x Λ̂ x⁻¹ ∩ B`, and Deuring's criterion
(`RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg`) says `j^p = j` exactly when that ring contains a square root of `−p`.

* `ncard_fixed_le_sqrtClasses`: `#{j ∈ ssJSet : j^p = j}` is at most the number of classes `[x]` whose left order contains
  `γ` with `γ² = −p`; the map is `j ↦ Φ₁⁻¹(place of j)`, injective because the place determines `j`.

On the proof path: with `DeuringEichlerRoot.lean` and `DeuringEichlerCount.lean` this bounds the `𝔽_p`-rational
supersingular `j` by class numbers of `ℚ(√−p)`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra ModularCurve

namespace RH.OggTheorem

/-- The classes whose left order contains a square root of `−p`. -/
def SqrtClasses {a b : ℚ} (Λ : Submodule ℤ ℍ[ℚ, a, b]) (p : ℕ) : Set (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
  {c | ∃ x, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = c ∧
    ∃ γ ∈ Submodule.conjByFiniteIdele Λ x, γ * γ = -(p : ℍ[ℚ, a, b])}

/-- **The `𝔽_p`-rational supersingular `j` inject into the classes with a square root of `−p`.** -/
theorem ncard_fixed_le_sqrtClasses (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] {a b : ℚ}
    (hdef : IsDefiniteRamifiedExactlyAt a b p) {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsMaximalOrder Λ) :
    {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j}.ncard ≤ (SqrtClasses Λ p).ncard := by
  classical
  haveI hCfin : Finite (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    RH.CdData.finite_classSet_of_isOrder hdef.neg_left hdef.neg_right Λ hΛ.isOrder
  haveI : Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ)) := Fintype.ofFinite _
  haveI : Fintype ↥(ssPlaces p 1 κ) := (RH.FltInputs.modularCurve_ssPlaces_finite p 1 κ).fintype
  obtain ⟨X₀, hX₀, hss₀, θ, hθ, hθΛ⟩ :=
    RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
      (κ := κ) p a b hdef Λ hΛ
  obtain ⟨Φ₁, hΦ, -⟩ :=
    RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
      (κ := κ) p X₀ hss₀ a b hdef Λ hΛ θ hθ hθΛ
  -- the place of each supersingular `j`
  have hV : ∀ j : {j : κ // j ∈ ssJSet p κ}, ∃ V ∈ ssPlaces p 1 κ, V.evalAt (jGeomGen κ 1) = j.1 := by
    intro j
    have hj' : (WeierstrassCurve.ofJ j.1).j ∈ ssJSet p κ := by rw [WeierstrassCurve.ofJ_j]; exact j.2
    obtain ⟨V, hVs, -, hVj⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one p (WeierstrassCurve.ofJ j.1) hj' ⊥
      (by simp)
    exact ⟨V, hVs, by rw [hVj, WeierstrassCurve.ofJ_j]⟩
  choose V hVs hVj using hV
  let F : κ → ClassSet (Submodule.finiteIdeleStabilizer Λ) := fun j =>
    if hj : j ∈ ssJSet p κ then Φ₁.symm ⟨V ⟨j, hj⟩, hVs ⟨j, hj⟩⟩ else ClassSet.mk _ 1
  have hF : ∀ j (hj : j ∈ ssJSet p κ), F j = Φ₁.symm ⟨V ⟨j, hj⟩, hVs ⟨j, hj⟩⟩ := fun j hj => by simp [F, hj]
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (Set.toFinite _)
  · rintro j ⟨hj, hjp⟩
    obtain ⟨x, hx⟩ := ClassSet.mk_surjective (F j)
    refine ⟨x, hx, ?_⟩
    have hss : ∀ P : (WeierstrassCurve.ofJ j).toAffine.Point, p • P = 0 → P = 0 :=
      mem_ssJSet_iff.1 hj _ (WeierstrassCurve.ofJ_j j)
    have hjx : (WeierstrassCurve.ofJ j).j = ((Φ₁ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) := by
      rw [hx, hF j hj, Equiv.apply_symm_apply, WeierstrassCurve.ofJ_j, hVj ⟨j, hj⟩]
    obtain ⟨-, θW, hθW, hθWr⟩ := hΦ x (WeierstrassCurve.ofJ j) hjx
    have := (RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg (WeierstrassCurve.ofJ j) hss
      (Submodule.conjByFiniteIdele Λ x) θW hθW hθWr).1 (by rw [WeierstrassCurve.ofJ_j]; exact hjp)
    exact this
  · rintro j₁ ⟨hj₁, -⟩ j₂ ⟨hj₂, -⟩ h
    rw [hF j₁ hj₁, hF j₂ hj₂] at h
    have h' : V ⟨j₁, hj₁⟩ = V ⟨j₂, hj₂⟩ := congrArg Subtype.val (Φ₁.symm.injective h)
    have e1 := hVj ⟨j₁, hj₁⟩
    have e2 := hVj ⟨j₂, hj₂⟩
    rw [h'] at e1
    exact e1.symm.trans e2

end RH.OggTheorem
