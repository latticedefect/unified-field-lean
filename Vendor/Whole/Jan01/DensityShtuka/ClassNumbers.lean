import Vendor.Whole.Jan01.DensityShtuka.Forms
import Vendor.Whole.Jan01.EichlerTrace.Assembly
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-!
# The first moment of the shtuka's Kohn–Sham density is a sum of Hurwitz class numbers

Tom, 2027-01-01: "the shutka and this should have joins or what are we diong to prove things", "Prove it".

**What the tree had**, used by name. The first moment of the Kohn–Sham density of the shtuka's cusp modes is `2π r (Tr B − (ℓ + 1))/(2√ℓ (h − 1))`, with `B` the supersingular Hecke matrix at `ℓ` on the supersingular places in characteristic `p` (`RH.DensityShtuka.first_moment`, join 934). The quaternion side of the shtuka: FLT's Deuring theorem, a supersingular curve whose endomorphism ring is a given maximal order `Λ` of the algebra ramified at `p` and `∞`
(`WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`), and Čerednik–Drinfeld at level one, a bijection from the right ideal classes of `Λ` to the supersingular places that carries the Brandt matrix to the Hecke matrix at every `ℓ ≠ p` (`CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`). Eichler's trace formula on the Brandt matrix, `Tr B(ℓ) = Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)`
(`RH.EichlerTrace.brandt_trace`).

* **`trace_is_class_numbers`**: the trace of the supersingular Hecke matrix at `ℓ ≠ p` is `Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)`, for every prime `p ≥ 5`.
* **`first_moment_is_class_numbers`**: so the first moment of the Kohn–Sham density of the shtuka's cusp modes is `2π r (Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²) − (ℓ + 1))/(2√ℓ (h − 1))`, `h` the number of supersingular places.

**What it teaches.** The density functional on the shtuka reads, in its first moment, the class numbers of the imaginary quadratic orders of discriminant `s² − 4ℓ` that embed in the quaternion order: the isogenies from a class to itself are the quadratic orders inside it.

**Triviality check.** `first_moment` with the trace moved to the class set by Čerednik–Drinfeld and read by Eichler; the content is the three theorems it joins.

**Put in.** The algebra `(a, b)`, its maximal order and the field's structure as instance arguments, as in `RH.EichlerTrace` and `RH.ZerosBalance.Deuring`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityShtuka

open Finset Matrix ModularCurve QuaternionAlgebra CerednikDrinfeld YangMills
open scoped Quaternion TensorProduct

/-- **The trace of the supersingular Hecke matrix is Eichler's sum of Hurwitz class numbers.** -/
theorem trace_is_class_numbers {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [Fintype ↥(ssPlaces p 1 κ)] (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    ((∑ i, ssHeckeMatrixC p κ 1 ℓ hα hβ i i : ℤ) : ℚ) = RH.EichlerTrace.eichlerSumP p ℓ := by
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := κ) p a b hdef Λ hΛ
  obtain ⟨Φ, -, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    p X₀ hss a b hdef Λ hΛ θ hθ hθΛ
  rw [← RH.EichlerTrace.brandt_trace p hp5 hdef Λ hΛ ℓ hℓ, Matrix.trace, ← Equiv.sum_comp Φ]
  congr 2
  funext c
  rw [Matrix.diag_apply, hΦ ℓ hℓ hℓp hα hβ]

/-- **The first moment of the shtuka's Kohn–Sham density is a sum of Hurwitz class numbers.** -/
theorem first_moment_is_class_numbers (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (Av : ValuationSubring (AlgebraicClosure ℚ)) (hA : Av.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField Av)] [IsAlgClosed (IsLocalRing.ResidueField Av)] [CharP (IsLocalRing.ResidueField Av) p]
    [Algebra (ZMod p) (IsLocalRing.ResidueField Av)] [Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField Av)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral)
    (F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))) (hq : F.q = ℓ)
    (hc : ∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ j i) (hR : F.Ramanujan)
    [Nonempty (Cusp F)] {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ * shtukaDensity F r θ =
      2 * Real.pi * r * ((((RH.EichlerTrace.eichlerSumP p ℓ : ℚ) : ℝ) - ((ℓ : ℝ) + 1)) /
        (2 * √(ℓ : ℝ) * ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)) : ℝ) - 1))) := by
  have := RH.PictureJoins.nonempty_ssPlaces p (Fact.out) Av hA
  have hq2 : 2 ≤ F.q := by rw [hq]; exact ℓ.2.two_le
  have hqr : (F.q : ℝ) = (ℓ : ℝ) := by exact_mod_cast hq
  have hs : (∑ i, (F.count i i : ℝ)) = ((RH.EichlerTrace.eichlerSumP p ℓ : ℚ) : ℝ) := by
    rw [← trace_is_class_numbers p hp5 hdef Λ hΛ (ℓ : ℕ) ℓ.2 hℓp hα hβ]
    push_cast
    exact sum_congr rfl fun i _ => by exact_mod_cast hc i i
  rw [first_moment F hR hq2 h0 h1, hs, hqr]

end RH.DensityShtuka
