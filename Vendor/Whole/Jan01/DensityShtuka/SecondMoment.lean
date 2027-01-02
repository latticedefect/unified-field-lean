import Vendor.Whole.Jan01.DensityShtuka.ClassNumbers

/-!
# The second moment of the shtuka's Kohn–Sham density is Eichler's sum for `Tr B(ℓ)²`

Tom, 2027-01-01: "Second moment".

**What the tree had**, used by name. The Fourier coefficients of the Kohn–Sham density (`RH.DensityShtuka.fourier_ks`, join 954); the first moment as a sum of Hurwitz class numbers (`first_moment_is_class_numbers`, join 975) through FLT's Deuring theorem and Čerednik–Drinfeld at level one. Eichler's trace formula for the square, `Tr B(ℓ)² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ h` (`RH.EichlerTrace.brandt_trace_sq`), and `h = Σ_{s² ≤ 4} H_p(4 − s²)` (`card_classSet`).

* **`sum_sq_heckeVal`**: on every network the squares of the modes' eigenvalues add up to `Tr B²`, by the spectral theorem for the symmetric Laplacian.
* **`trace_sq_is_class_numbers`**: on the supersingular places `Tr B(ℓ)² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ Σ_{s² ≤ 4} H_p(4 − s²)`, for every prime `p ≥ 5` and `ℓ ≠ p`.
* **`second_moment_is_class_numbers`**: so the second Fourier coefficient of the Kohn–Sham density of the shtuka's cusp modes is `2π r² ((E(ℓ²) + ℓ E(1) − (ℓ + 1)²)/(2ℓ) − (h − 1))/(h − 1)`, with `E(m) = Σ_{s² ≤ 4m} H_p(4m − s²)`.

**What it teaches.** The second harmonic of the density reads the class numbers at `ℓ²`: the walks of two steps from a class back to itself, the quadratic orders of norm `ℓ²`, and the `ℓ + 1` ways out and back, which count the classes.

**Triviality check.** `fourier_ks` at `n = 2`, `cos 2θ = λ²/2ℓ − 1`, and the three theorems of the first moment with `brandt_trace_sq` for `brandt_trace`.

**Put in.** As for the first moment: the algebra, its maximal order and the residue field's structure.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityShtuka

open Finset Matrix ModularCurve QuaternionAlgebra CerednikDrinfeld YangMills RH.HoleNetwork
open scoped Quaternion TensorProduct
open RH.DensityFabric (ksDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The network's matrix over `ℝ`. -/
def countMat (F : HalfStepFamily ι) : Matrix ι ι ℝ := Matrix.of fun i j => (F.count i j : ℝ)

/-- **The squares of the modes' eigenvalues add up to `Tr B²`.** -/
theorem sum_sq_heckeVal (F : HalfStepFamily ι) : ∑ k, heckeVal F k ^ 2 = (countMat F * countMat F).trace := by
  set hS := symLap_isHermitian F
  set c : ℝ := (F.q : ℝ) + 1
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℝ, D = diagonal fun i => √(F.mass i) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι ι ℝ, E = diagonal fun i => 1 / √(F.mass i) := ⟨_, rfl⟩
  have hDE : D * E = 1 := by
    rw [hD, hE, diagonal_mul_diagonal]; convert diagonal_one using 2; funext i; have := (sqrt_mass_pos F i).ne'; field_simp
  have hED : E * D = 1 := by
    rw [hD, hE, diagonal_mul_diagonal]; convert diagonal_one using 2; funext i; have := (sqrt_mass_pos F i).ne'; field_simp
  have hc : symLap F = D * lap F * E := by rw [hD, hE]; exact symLap_conj F
  have hlap : lap F = c • (1 : Matrix ι ι ℝ) - countMat F := by
    ext i j; by_cases hij : i = j <;> simp [lap, countMat, Matrix.one_apply, hij, c]
  -- the symmetric form of the step
  have hBs : c • (1 : Matrix ι ι ℝ) - symLap F = D * countMat F * E := by
    rw [hc, hlap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hDE]; abel
  have htr : ((c • (1 : Matrix ι ι ℝ) - symLap F) * (c • (1 : Matrix ι ι ℝ) - symLap F)).trace = (countMat F * countMat F).trace := by
    rw [hBs]
    have e : D * countMat F * E * (D * countMat F * E) = D * (countMat F * countMat F * E) := by
      simp only [Matrix.mul_assoc]
      congr 1; congr 1; rw [← Matrix.mul_assoc E D, hED, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hED, Matrix.mul_one]
  -- the spectral side
  set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  have hsp : symLap F = U * diagonal (fun k => hS.eigenvalues k) * star U := by
    have := hS.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id] at this
    exact this
  have hX : c • (1 : Matrix ι ι ℝ) - symLap F = U * diagonal (fun k => c - hS.eigenvalues k) * star U := by
    conv_lhs => rw [hsp]
    have e1 : c • (1 : Matrix ι ι ℝ) = U * (c • (1 : Matrix ι ι ℝ)) * star U := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
    rw [e1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [← htr, hX]
  have e2 : U * diagonal (fun k => c - hS.eigenvalues k) * star U * (U * diagonal (fun k => c - hS.eigenvalues k) * star U) =
      U * (diagonal (fun k => c - hS.eigenvalues k) * diagonal (fun k => c - hS.eigenvalues k) * star U) := by
    simp only [Matrix.mul_assoc]; congr 1; congr 1; rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]
  rw [e2, Matrix.trace_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
  exact sum_congr rfl fun k _ => by rw [heckeVal, sq]

/-- **On the supersingular places `Tr B(ℓ)²` is Eichler's sum at `ℓ²` plus `ℓ h`.** -/
theorem trace_sq_is_class_numbers {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [Fintype ↥(ssPlaces p 1 κ)] (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    ((∑ i, ∑ j, ssHeckeMatrixC p κ 1 ℓ hα hβ i j * ssHeckeMatrixC p κ 1 ℓ hα hβ j i : ℤ) : ℚ) =
      RH.EichlerTrace.eichlerSumP p (ℓ ^ 2) + ℓ * RH.EichlerTrace.eichlerSumP p 1 := by
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := κ) p a b hdef Λ hΛ
  obtain ⟨Φ, -, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    p X₀ hss a b hdef Λ hΛ θ hθ hθΛ
  rw [← RH.EichlerTrace.brandt_trace_sq p hp5 hdef Λ hΛ ℓ hℓ hℓp, Matrix.trace, ← Equiv.sum_comp Φ]
  congr 2
  funext c
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Equiv.sum_comp Φ]
  exact sum_congr rfl fun d _ => by rw [hΦ ℓ hℓ hℓp hα hβ, hΦ ℓ hℓ hℓp hα hβ]

/-- **The second moment of the shtuka's Kohn–Sham density is a sum of Hurwitz class numbers.** -/
theorem second_moment_is_class_numbers (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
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
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ) * shtukaDensity F r θ =
      2 * Real.pi * r ^ 2 * ((((((RH.EichlerTrace.eichlerSumP p ((ℓ : ℕ) ^ 2) : ℚ) : ℝ) + (ℓ : ℝ) * ((RH.EichlerTrace.eichlerSumP p 1 : ℚ) : ℝ)
        - ((ℓ : ℝ) + 1) ^ 2) / (2 * (ℓ : ℝ))) - ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)) : ℝ) - 1)) /
        ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)) : ℝ) - 1)) := by
  classical
  have := RH.PictureJoins.nonempty_ssPlaces p (Fact.out) Av hA
  have hq2 : 2 ≤ F.q := by rw [hq]; exact ℓ.2.two_le
  have hq0 : 0 < F.q := by omega
  have hqr : (F.q : ℝ) = (ℓ : ℝ) := by exact_mod_cast hq
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast ℓ.2.pos
  -- the squares of all the modes
  have hall : (∑ k, heckeVal F k ^ 2) = ((RH.EichlerTrace.eichlerSumP p ((ℓ : ℕ) ^ 2) : ℚ) : ℝ) + (ℓ : ℝ) * ((RH.EichlerTrace.eichlerSumP p 1 : ℚ) : ℝ) := by
    rw [sum_sq_heckeVal]
    have h := trace_sq_is_class_numbers p hp5 hdef Λ hΛ (ℓ : ℕ) ℓ.2 hℓp hα hβ
    have e : (countMat F * countMat F).trace = (((∑ i, ∑ j, ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ i j *
        ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ j i : ℤ) : ℚ) : ℝ) := by
      rw [Matrix.trace]; push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      simp only [countMat, Matrix.of_apply]
      have a1 : (F.count i j : ℝ) = (ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ j i : ℝ) := by exact_mod_cast hc i j
      have a2 : (F.count j i : ℝ) = (ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ i j : ℝ) := by exact_mod_cast hc j i
      rw [a1, a2, mul_comm]
    rw [e, h]; push_cast; ring
  -- the photon's square
  obtain ⟨k0, hk0⟩ := exists_zero (symLap_isHermitian F)
  have h1c : Fintype.card {k // (symLap_isHermitian F).eigenvalues k = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨k0, hk0⟩, fun k => Subtype.ext (zero_unique (symLap_isHermitian F) hR hq2 k.2 hk0)⟩
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k => (symLap_isHermitian F).eigenvalues k = 0) (fun k => heckeVal F k ^ 2)
  have hz : ∑ k : {k // (symLap_isHermitian F).eigenvalues k = 0}, heckeVal F k ^ 2 = ((F.q : ℝ) + 1) ^ 2 := by
    have e : ∀ k : {k // (symLap_isHermitian F).eigenvalues k = 0}, heckeVal F k ^ 2 = ((F.q : ℝ) + 1) ^ 2 := fun k => by rw [heckeVal, k.2, sub_zero]
    simp only [e, sum_const, card_univ, h1c, one_smul]
  have hcusp : ∑ k : Cusp F, heckeVal F k ^ 2 = ((RH.EichlerTrace.eichlerSumP p ((ℓ : ℕ) ^ 2) : ℚ) : ℝ) + (ℓ : ℝ) * ((RH.EichlerTrace.eichlerSumP p 1 : ℚ) : ℝ) - ((ℓ : ℝ) + 1) ^ 2 := by
    rw [← hall, ← hsplit, hz, hqr]; ring
  -- `cos 2θ = λ²/2ℓ − 1`
  have hcos : ∀ k : Cusp F, Real.cos (2 * modeAngle F k) = heckeVal F k ^ 2 / (2 * ℓ) - 1 := fun k => by
    rw [Real.cos_two_mul, cos_modeAngle F hR hq0 k, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hqr]
    ring
  have hcard : (Fintype.card (Cusp F) : ℝ) = (Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)) : ℝ) - 1 := by
    rw [card_cusp F hR hq2, Nat.cast_sub Fintype.card_pos]; push_cast; ring
  have hf := fourier_ks h0 h1 (fun k : Cusp F => modeAngle F k) 2
  simp only [shtukaDensity]
  rw [show (fun θ : ℝ => Real.cos (2 * θ) * ksDensity (fun k : Cusp F => modeAngle F k) r θ) =
      fun θ => Real.cos (((2 : ℕ) : ℝ) * θ) * ksDensity (fun k : Cusp F => modeAngle F k) r θ by norm_num, hf]
  simp only [Nat.cast_ofNat, hcos, sum_sub_distrib, ← sum_div, hcusp, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard]
  have hh : (Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)) : ℝ) - 1 ≠ 0 := by
    rw [← hcard]; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end RH.DensityShtuka
