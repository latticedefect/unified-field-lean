import Vendor.Whole.Jan01.DensityShtuka.Family
import Vendor.Whole.Dec31.JLEveryLevel.EveryLevel

/-!
# The shtuka's cusp modes are weight-two cusp forms: the density functional is on the forms

Tom, 2027-01-01: "stitch the next one".

**What the tree had**, used by name. The density functional on the shtuka's network at every prime level: every cusp mode `k` has an eigenvalue `λ_k = 2√ℓ cos θ_k`, a density, Hohenberg–Kohn for one mode and for the family (`RH.DensityShtuka`, joins 934 and 954), the network being the supersingular Hecke matrix with Ramanujan's bound (`RH.FltInputs.ramanujan_every_level`). Jacquet–Langlands for the Brandt step at every level (`RH.JLEveryLevel.jl_every_level_real`, `Dec31/JLEveryLevel`, which no later folder used): every real eigenvalue of the supersingular Hecke matrix on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`.

* **`mode_eigen_sum_zero`**: the network's step is the supersingular Hecke matrix transposed; a cusp mode's eigenvalue has an eigenvector of the matrix itself, of sum zero, because it is not the photon's `ℓ + 1`.
* **`modes_are_cusp_forms`**: so every cusp mode's eigenvalue `λ_k` is an eigenvalue of `T_ℓ` on the weight-two cusp forms of level `p`, and its density `P_r(θ − θ_k)` is the density of a cusp form's eigenvalue at `ℓ`.
* **`modes_are_cusp_forms_every_level`**: at every prime level and every `ℓ ≠ p`, on the tree's network.

**What it teaches.** The density functional on the shtuka is one on the weight-two forms of level `p`: each cusp mode is read off a form, and the family's density (`hohenberg_kohn_family`) fixes the distribution of the forms' Satake roots at `ℓ` met by the network.

**Triviality check.** `jl_every_level_real` at the network's modes; new is passing from the transpose to the matrix and the sum zero.

**Not here.** The converse, every eigenvalue of `T_ℓ` met by a mode, and multiplicities (`JLEveryLevel` has neither), so the family's density is not yet shown to be that of all the forms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityShtuka

open Finset Matrix ModularCurve RH.HoleNetwork YangMills

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A cusp mode's eigenvalue has an eigenvector of the transposed step, of sum zero.** -/
theorem mode_eigen_sum_zero (F : HalfStepFamily ι) (M : Matrix ι ι ℂ) (hM : ∀ i j, M j i = (F.count i j : ℂ)) (k : Cusp F) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∑ i, v i = 0 ∧ M *ᵥ v = ((heckeVal F k : ℝ) : ℂ) • v := by
  have hu0 : (fun i => (mode (symLap_isHermitian F) k i : ℂ)) ≠ 0 := by
    intro h0; apply mode_ne_zero (symLap_isHermitian F) k; funext i
    have := congrFun h0 i; simpa using this
  have e1 : (diagonal (fun _ => ((heckeVal F k : ℝ) : ℂ)) - Mᵀ) *ᵥ (fun i => (mode (symLap_isHermitian F) k i : ℂ)) = 0 := by
    funext i
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, Pi.zero_apply, sub_eq_zero]
    simp only [mulVec, dotProduct, transpose_apply, hM]
    have h := hecke_mode F k i
    exact_mod_cast h.symm
  have d1 : (diagonal (fun _ => ((heckeVal F k : ℝ) : ℂ)) - Mᵀ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hu0, e1⟩
  have d2 : (diagonal (fun _ => ((heckeVal F k : ℝ) : ℂ)) - M).det = 0 := by
    have e : diagonal (fun _ => ((heckeVal F k : ℝ) : ℂ)) - M = (diagonal (fun _ => ((heckeVal F k : ℝ) : ℂ)) - Mᵀ)ᵀ := by
      rw [transpose_sub, diagonal_transpose, transpose_transpose]
    rw [e, det_transpose]; exact d1
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d2
  have hev : M *ᵥ v = ((heckeVal F k : ℝ) : ℂ) • v := by
    funext i
    have h := congrFun hv0 i
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, Pi.zero_apply, sub_eq_zero] at h
    rw [Pi.smul_apply, smul_eq_mul]; exact h.symm
  refine ⟨v, hv, ?_, hev⟩
  have hcol : ∀ j, ∑ i, M i j = (F.q : ℂ) + 1 := fun j => by
    simp only [hM]; exact_mod_cast F.ward j
  have hs : ∑ i, (M *ᵥ v) i = ((F.q : ℂ) + 1) * ∑ i, v i := by
    simp only [mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcol]
  rw [hev] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
  have hne : ((heckeVal F k : ℝ) : ℂ) ≠ (F.q : ℂ) + 1 := fun h0 => k.2 (by
    have e : ((heckeVal F k : ℝ) : ℂ) = (((F.q : ℝ) + 1 : ℝ) : ℂ) := by rw [h0]; push_cast; ring
    have := Complex.ofReal_injective e
    rw [heckeVal] at this; linarith)
  have := sub_eq_zero.2 hs
  rw [← sub_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- **Every cusp mode of the shtuka is a weight-two cusp form of level `p`**: its eigenvalue is one of `T_ℓ` on `S₂(Γ₀(p))`. -/
theorem modes_are_cusp_forms (p : ℕ) (hp : p.Prime) (Av : ValuationSubring (AlgebraicClosure ℚ)) (hA : Av.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField Av)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral) [NeZero (1 * p)]
    (F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)))
    (hc : ∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ j i) (k : Cusp F) :
    Module.End.HasEigenvalue (RH.JLEveryLevel.heckeOp (1 * p) ℓ) ((heckeVal F k : ℝ) : ℂ) := by
  have hM : ∀ i j, ((ssHeckeMatrixC p (IsLocalRing.ResidueField Av) 1 ℓ hα hβ).map (Int.cast : ℤ → ℂ)) j i = (F.count i j : ℂ) := fun i j => by
    rw [Matrix.map_apply, ← hc i j]; push_cast; rfl
  obtain ⟨v, hv, hsum, hev⟩ := mode_eigen_sum_zero F _ hM k
  exact RH.JLEveryLevel.jl_every_level_real p hp 1 hp.not_dvd_one Av hA ℓ hℓp hα hβ v _ hv hsum hev

/-- **At every prime level and every `ℓ ≠ p`, on the tree's network.** -/
theorem modes_are_cusp_forms_every_level (p : ℕ) (hp : p.Prime) (Av : ValuationSubring (AlgebraicClosure ℚ)) (hA : Av.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField Av)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField Av) 1 ℓ).toRingHom.IsIntegral) [NeZero (1 * p)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField Av)), F.q = ℓ ∧ F.Ramanujan ∧
      ∀ k : Cusp F, Module.End.HasEigenvalue (RH.JLEveryLevel.heckeOp (1 * p) ℓ) ((heckeVal F k : ℝ) : ℂ) := by
  obtain ⟨F, hq, hc, hR⟩ := shtuka_every_level p hp Av hA ℓ hℓp hα hβ
  exact ⟨F, hq, hR, modes_are_cusp_forms p hp Av hA ℓ hℓp hα hβ F hc⟩

end RH.DensityShtuka
