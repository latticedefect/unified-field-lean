import Vendor.Whole.Dec31.RootTriangle.NodeUnitsAll
import Vendor.Whole.Dec23.FltInputs.FromFlt
import Vendor.Whole.Dec14.CdBalance.CdGamma
import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Whole.Dec23.DeuringBridge.CMReduction

/-!
# Deuring wired: the five orders are the one node's endomorphism rings

Tom, 2026-12-31: "durieng is here wire it".

Deuring's correspondence is proved in the tree: every maximal order of the definite quaternion algebra ramified exactly at `p` is the endomorphism ring of
a supersingular curve (`RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, the FLT tree's theorem with no
hypothesis; it is `RH.OggShtuka.DeuringEvery`). With the five class-number-one algebras (`RH.CdData.isDefiniteRamifiedExactlyAt_*`) and the tree's
maximal orders (`isMaximalOrder_hurwitzOrder`, `gamma_three`, `gamma_five`, `gamma_seven`, `isMaximalOrder_O13`):

* **`deuring_two`**: at `2` some supersingular curve has endomorphism ring the Hurwitz order (24 units, `RH.TwinLink.hurwitz_length`).
* **`deuring_three`**: at `3` some supersingular curve has endomorphism ring `Lam1 0`, and its endomorphisms of norm `1` are exactly the twelve of
  `units_three`.
* **`deuring_five`**, **`deuring_seven`**, **`deuring_thirteen`**: at `5, 7, 13` the same with `Lam0 1`, `Lam1 1`, `O13`: six, four and two endomorphisms
  of norm `1` (`units_five`, `units_seven`, `units_thirteen`), and the curve **is the one node**: every node of the network has its `j`.

**What it teaches.** The turn counts `24, 12, 6, 4, 2` (`all_turns`) are now counts of the node's own endomorphisms of norm `1`: at `5, 7, 13` of the one
node's curve, at `2, 3` of a supersingular curve whose ring is the order.

**Not here.** That a norm-one endomorphism is an automorphism of the curve (an endomorphism of degree `1`; the degree is the reduced norm under `θ`,
not stated by the FLT theorem). The node identification at `2` and `3`, where the tree's place lemma `exists_ssPlace` needs `p ≥ 5`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RH.RootTriangle

open scoped Quaternion
open RH.Thesis.Ricci.CMOrders QuaternionAlgebra ModularCurve

theorem deuring : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder :=
  RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

section

variable (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **At `2`**: a supersingular curve with endomorphism ring the Hurwitz order. -/
theorem deuring_two [Fact (Nat.Prime 2)] [CharP κ 2] [Algebra (ZMod 2) κ] [Algebra.IsAlgebraic (ZMod 2) κ] :
    ∃ (X : WeierstrassCurve κ) (_ : X.IsElliptic), (∀ P : X.toAffine.Point, 2 • P = 0 → P = 0) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, -1, -1],
        Function.Injective θ ∧ Set.range θ = (RH.CdBalance.hurwitzOrder : Set ℍ[ℚ, -1, -1]) :=
  @deuring κ _ _ _ 2 _ _ _ _ (-1) (-1) RH.CdData.isDefiniteRamifiedExactlyAt_two RH.CdBalance.hurwitzOrder
    RH.CdBalance.isMaximalOrder_hurwitzOrder

/-- **At `3`**: a supersingular curve with endomorphism ring `Lam1 0`; its norm-one endomorphisms are the twelve. -/
theorem deuring_three [Fact (Nat.Prime 3)] [CharP κ 3] [Algebra (ZMod 3) κ] [Algebra.IsAlgebraic (ZMod 3) κ] :
    ∃ (X : WeierstrassCurve κ) (_ : X.IsElliptic), (∀ P : X.toAffine.Point, 3 • P = 0 → P = 0) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* BB 0,
        Function.Injective θ ∧ Set.range θ = (Lam1 0 : Set (BB 0)) ∧
          ∀ f, nrd (θ f) = 1 ↔ ∃ v ∈ twelve_units, θ f = lamElt 0 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(4 * ((0 : ℤ) : ℚ) + 3)) 3 := by
    have h := RH.CdData.isDefiniteRamifiedExactlyAt_three
    rwa [show (-(4 * ((0 : ℤ) : ℚ) + 3)) = -3 by norm_num]
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := @deuring κ _ _ _ 3 _ _ _ _ (-1) _ hdef (Lam1 0) RH.CdBalance.gamma_three.1
  refine ⟨X, hX, hss, θ, hθ, hr, fun f => ⟨fun h => ?_, ?_⟩⟩
  · have hm : θ f ∈ Lam1 0 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨f, rfl⟩
    obtain ⟨a, b, c, d, e⟩ := lam1_coords hm
    rw [e] at h
    exact ⟨(a, b, c, d), (units_three a b c d).1 h, e⟩
  · rintro ⟨⟨a, b, c, d⟩, hv, e⟩
    rw [e]; exact (units_three a b c d).2 hv

/-- **At `5`**: the one node is a curve with endomorphism ring `Lam0 1`, and its norm-one endomorphisms are six. -/
theorem deuring_five [Fact (Nat.Prime 5)] [CharP κ 5] [Algebra (ZMod 5) κ] [Algebra.IsAlgebraic (ZMod 5) κ] :
    ∃ (X : WeierstrassCurve κ) (hX : X.IsElliptic), (∀ P : X.toAffine.Point, 5 • P = 0 → P = 0) ∧
      (∀ x : ↥(ssPlaces 5 1 κ), jOf κ x = @WeierstrassCurve.j κ _ X hX) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* BA 1,
        Function.Injective θ ∧ Set.range θ = (Lam0 1 : Set (BA 1)) ∧
          ∀ f, nrd (θ f) = 1 ↔ ∃ v ∈ [(-1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)],
            θ f = lam0Elt v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3 : ℚ) (-(3 * ((1 : ℤ) : ℚ) + 2)) 5 := by
    have h := RH.CdData.isDefiniteRamifiedExactlyAt_five
    rwa [show (-(3 * ((1 : ℤ) : ℚ) + 2)) = -5 by norm_num]
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := @deuring κ _ _ _ 5 _ _ _ _ (-3) _ hdef (Lam0 1) RH.CdBalance.gamma_five.1
  haveI := hX
  have h1 : Nat.card ↥(ssPlaces 5 1 κ) = 1 := ((one_node_tfae 5 κ).out 0 4).2 (by decide)
  have hj : X.j ∈ ssJSet 5 κ := fun W _ hW => RH.OggShtuka.noTorsion_of_j_eq W X hW hss
  refine ⟨X, hX, hss, fun x => the_node κ (by norm_num) h1 hj x, θ, hθ, hr, fun f => ⟨fun h => ?_, ?_⟩⟩
  · have hm : θ f ∈ Lam0 1 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨f, rfl⟩
    obtain ⟨a, b, c, d, e⟩ := lam0_coords hm
    rw [e] at h
    exact ⟨(a, b, c, d), (units_five a b c d).1 h, e⟩
  · rintro ⟨⟨a, b, c, d⟩, hv, e⟩
    rw [e]; exact (units_five a b c d).2 hv

/-- **At `7`**: the one node is a curve with endomorphism ring `Lam1 1`, and its norm-one endomorphisms are four. -/
theorem deuring_seven [Fact (Nat.Prime 7)] [CharP κ 7] [Algebra (ZMod 7) κ] [Algebra.IsAlgebraic (ZMod 7) κ] :
    ∃ (X : WeierstrassCurve κ) (hX : X.IsElliptic), (∀ P : X.toAffine.Point, 7 • P = 0 → P = 0) ∧
      (∀ x : ↥(ssPlaces 7 1 κ), jOf κ x = @WeierstrassCurve.j κ _ X hX) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* BB 1,
        Function.Injective θ ∧ Set.range θ = (Lam1 1 : Set (BB 1)) ∧
          ∀ f, nrd (θ f) = 1 ↔ ∃ v ∈ [(-1, 0, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0)],
            θ f = lamElt 1 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(4 * ((1 : ℤ) : ℚ) + 3)) 7 := by
    have h := RH.CdData.isDefiniteRamifiedExactlyAt_seven
    rwa [show (-(4 * ((1 : ℤ) : ℚ) + 3)) = -7 by norm_num]
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := @deuring κ _ _ _ 7 _ _ _ _ (-1) _ hdef (Lam1 1) RH.CdBalance.gamma_seven.1
  haveI := hX
  have h1 : Nat.card ↥(ssPlaces 7 1 κ) = 1 := ((one_node_tfae 7 κ).out 0 4).2 (by decide)
  have hj : X.j ∈ ssJSet 7 κ := fun W _ hW => RH.OggShtuka.noTorsion_of_j_eq W X hW hss
  refine ⟨X, hX, hss, fun x => the_node κ (by norm_num) h1 hj x, θ, hθ, hr, fun f => ⟨fun h => ?_, ?_⟩⟩
  · have hm : θ f ∈ Lam1 1 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨f, rfl⟩
    obtain ⟨a, b, c, d, e⟩ := lam1_coords hm
    rw [e] at h
    exact ⟨(a, b, c, d), (units_seven a b c d).1 h, e⟩
  · rintro ⟨⟨a, b, c, d⟩, hv, e⟩
    rw [e]; exact (units_seven a b c d).2 hv

/-- **At `13`**: the one node is a curve with endomorphism ring Pizer's `O13`, and its norm-one endomorphisms are `±1`. -/
theorem deuring_thirteen [Fact (Nat.Prime 13)] [CharP κ 13] [Algebra (ZMod 13) κ] [Algebra.IsAlgebraic (ZMod 13) κ] :
    ∃ (X : WeierstrassCurve κ) (hX : X.IsElliptic), (∀ P : X.toAffine.Point, 13 • P = 0 → P = 0) ∧
      (∀ x : ↥(ssPlaces 13 1 κ), jOf κ x = @WeierstrassCurve.j κ _ X hX) ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* RH.CdBalance.B13,
        Function.Injective θ ∧ Set.range θ = (RH.CdBalance.O13 : Set RH.CdBalance.B13) ∧
          ∀ f, nrd (θ f) = 1 ↔ ∃ v ∈ [(-2, 0, 1, 1), (2, 0, -1, -1)], θ f = o13Elt v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := @deuring κ _ _ _ 13 _ _ _ _ (-2) (-13) RH.CdData.isDefiniteRamifiedExactlyAt_thirteen
    RH.CdBalance.O13 RH.CdBalance.isMaximalOrder_O13
  haveI := hX
  have h1 : Nat.card ↥(ssPlaces 13 1 κ) = 1 := ((one_node_tfae 13 κ).out 0 4).2 (by decide)
  have hj : X.j ∈ ssJSet 13 κ := fun W _ hW => RH.OggShtuka.noTorsion_of_j_eq W X hW hss
  refine ⟨X, hX, hss, fun x => the_node κ (by norm_num) h1 hj x, θ, hθ, hr, fun f => ⟨fun h => ?_, ?_⟩⟩
  · have hm : θ f ∈ RH.CdBalance.O13 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨f, rfl⟩
    obtain ⟨a, b, c, d, e⟩ := o13_coords hm
    rw [e] at h
    exact ⟨(a, b, c, d), (units_thirteen a b c d).1 h, e⟩
  · rintro ⟨⟨a, b, c, d⟩, hv, e⟩
    rw [e]; exact (units_thirteen a b c d).2 hv

end

end RH.RootTriangle
