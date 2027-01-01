import Vendor.Whole.Jan01.CurveFluid.Eigen

/-!
# The levels with one wave: `11`, `17`, `19`

**In plain words.** `curve_speeds` asks that `S₂(Γ₀(p))` be a line. At `11` that is `RH.RootTriangle.first_wave`. Here the same count
(`RH.RootTriangle.waves_add_one`, `nodes_formula`: nodes `= (p − 1)/12 + (2 − ν₂)/4 + (2 − ν₃)/3`) at `17` and `19`, so the curves of
conductor `17` and `19` get their speeds too (`speeds_seventeen`, `speeds_nineteen`).

**What it is not.** Not that these are the only such primes (they are: genus one at prime level means `p ∈ {11, 17, 19}`; not proved here).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveFluid

open CongruenceSubgroup ModularCurve Matrix

theorem nu_seventeen_nineteen : nuTwo 17 = 2 ∧ nuThree 17 = 0 ∧ nuTwo 19 = 0 ∧ nuThree 19 = 2 := by
  simp only [RH.RootTriangle.nuTwo_filter, RH.RootTriangle.nuThree_filter]
  decide +kernel

theorem finrank_of_nodes (p : ℕ) [Fact p.Prime]
    (h : ((p : ℚ) - 1) / 12 + (2 - (nuTwo p : ℚ)) / 4 + (2 - (nuThree p : ℚ)) / 3 = 2) :
    Module.finrank ℂ (CuspForm (Gamma0 p) 2) = 1 := by
  classical
  have h1 := RH.RootTriangle.waves_add_one p (AlgebraicClosure (ZMod p))
  have h2 := RH.RootTriangle.nodes_formula p (AlgebraicClosure (ZMod p))
  rw [h] at h2
  have : Nat.card ↥(ssPlaces p 1 (AlgebraicClosure (ZMod p))) = 2 := by exact_mod_cast h2
  omega

/-- **One wave at `17`.** -/
theorem finrank_seventeen : Module.finrank ℂ (CuspForm (Gamma0 17) 2) = 1 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact finrank_of_nodes 17 (by rw [nu_seventeen_nineteen.1, nu_seventeen_nineteen.2.1]; norm_num)

/-- **One wave at `19`.** -/
theorem finrank_nineteen : Module.finrank ℂ (CuspForm (Gamma0 19) 2) = 1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact finrank_of_nodes 19 (by rw [nu_seventeen_nineteen.2.2.1, nu_seventeen_nineteen.2.2.2]; norm_num)

/-- **Conductor `17`**: one vector on the supersingular points of characteristic `17`, eigenvector of every `B(ℓ)` with eigenvalue `a_ℓ(E)`. -/
theorem speeds_seventeen (E : WeierstrassCurve ℚ) [E.IsElliptic] (hE : PrimeConductor E 17)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 17) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 17 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces 17 1 (IsLocalRing.ResidueField A))] :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ v : ↥(ssPlaces 17 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∀ ℓ : RH.BrandtCommute.Good 17,
        ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) 17 ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v =
          (((ℓ.1 : ℕ) : ℂ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩) • v :=
  curve_speeds E (by norm_num) hE finrank_seventeen A hA

/-- **Conductor `19`.** -/
theorem speeds_nineteen (E : WeierstrassCurve ℚ) [E.IsElliptic] (hE : PrimeConductor E 19)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 19) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 19 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces 19 1 (IsLocalRing.ResidueField A))] :
    haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    ∃ v : ↥(ssPlaces 19 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∀ ℓ : RH.BrandtCommute.Good 19,
        ((RH.BrandtCommute.B (IsLocalRing.ResidueField A) 19 ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v =
          (((ℓ.1 : ℕ) : ℂ) + 1 - pts E ⟨ℓ.1, ℓ.2.1⟩) • v :=
  curve_speeds E (by norm_num) hE finrank_nineteen A hA

end RH.CurveFluid

#print axioms RH.CurveFluid.finrank_seventeen
#print axioms RH.CurveFluid.finrank_nineteen
#print axioms RH.CurveFluid.speeds_seventeen
