import Vendor.Whole.Dec31.RootTriangle.DeuringNodes
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_zero_of_mem_ssJSet_two
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_zero_of_mem_ssJSet_three
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet

/-!
# At `2` and `3` Deuring's curve is `j = 0`

Tom, 2026-12-31: "Prove it" (the curves at `2` and `3`).

In characteristic `2` and `3` every supersingular `j` is `0` (the FLT tree's `ModularCurve.eq_zero_of_mem_ssJSet_two`, `_three`, with
`pow_q_sq_eq_self_of_mem_ssJSet` for their input `j^{p²} = j`), where `j = 0` and `j = 1728` are one curve.

* **`ss_j_zero_two`**, **`ss_j_zero_three`**: every supersingular curve in characteristic `2` or `3` has `j = 0`.
* **`deuring_two_j`**: at `2` a curve with `j = 0` has endomorphism ring the Hurwitz order (24 units).
* **`deuring_three_j`**: at `3` a curve with `j = 0` has endomorphism ring `Lam1 0`, with exactly twelve endomorphisms of norm `1`.

**What it teaches.** With `deuring_five`, `deuring_seven`, `deuring_thirteen`: the one supersingular curve at each silent level is `j = 0` at `2, 3, 5`,
`j = 1728` at `7` (`node_seven`) and `j = 5` at `13` (`node_thirteen_j`), with rings of `24, 12, 6, 4, 2` norm-one elements.

**Not here.** The place-level statement at `2, 3` (`exists_ssPlace` needs `p ≥ 5`); here the curve is pinned by its `j`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RH.RootTriangle

open RH.Thesis.Ricci.CMOrders QuaternionAlgebra ModularCurve
open scoped Quaternion

variable (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]

theorem ss_j_mem {p : ℕ} (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ∈ ssJSet p κ := fun W _ hW => RH.OggShtuka.noTorsion_of_j_eq W X hW hss

/-- **Every supersingular curve in characteristic `2` has `j = 0`.** -/
theorem ss_j_zero_two [Fact (Nat.Prime 2)] [CharP κ 2] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, 2 • P = 0 → P = 0) : X.j = 0 := by
  have h := ss_j_mem κ X hss
  exact eq_zero_of_mem_ssJSet_two _ h (pow_q_sq_eq_self_of_mem_ssJSet 2 h)

/-- **Every supersingular curve in characteristic `3` has `j = 0`.** -/
theorem ss_j_zero_three [Fact (Nat.Prime 3)] [CharP κ 3] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, 3 • P = 0 → P = 0) : X.j = 0 := by
  have h := ss_j_mem κ X hss
  exact eq_zero_of_mem_ssJSet_three _ h (pow_q_sq_eq_self_of_mem_ssJSet 3 h)

/-- **At `2` the curve `j = 0` has endomorphism ring the Hurwitz order.** -/
theorem deuring_two_j [Fact (Nat.Prime 2)] [CharP κ 2] [Algebra (ZMod 2) κ] [Algebra.IsAlgebraic (ZMod 2) κ] :
    ∃ (X : WeierstrassCurve κ) (hX : X.IsElliptic), @WeierstrassCurve.j κ _ X hX = 0 ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, -1, -1],
        Function.Injective θ ∧ Set.range θ = (RH.CdBalance.hurwitzOrder : Set ℍ[ℚ, -1, -1]) := by
  obtain ⟨X, hX, hss, θ, hθ, hr⟩ := deuring_two κ
  haveI := hX
  exact ⟨X, hX, ss_j_zero_two κ X hss, θ, hθ, hr⟩

/-- **At `3` the curve `j = 0` has endomorphism ring `Lam1 0`, with twelve norm-one endomorphisms.** -/
theorem deuring_three_j [Fact (Nat.Prime 3)] [CharP κ 3] [Algebra (ZMod 3) κ] [Algebra.IsAlgebraic (ZMod 3) κ] :
    ∃ (X : WeierstrassCurve κ) (hX : X.IsElliptic), @WeierstrassCurve.j κ _ X hX = 0 ∧
      ∃ θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* BB 0,
        Function.Injective θ ∧ Set.range θ = (Lam1 0 : Set (BB 0)) ∧
          ∀ f, nrd (θ f) = 1 ↔ ∃ v ∈ twelve_units, θ f = lamElt 0 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  obtain ⟨X, hX, hss, θ, hθ, hr, hu⟩ := deuring_three κ
  haveI := hX
  exact ⟨X, hX, ss_j_zero_three κ X hss, θ, hθ, hr, hu⟩

end RH.RootTriangle
