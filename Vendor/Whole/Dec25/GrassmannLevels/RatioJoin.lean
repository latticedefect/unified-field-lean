/-
  Vendor/Whole/Dec25/GrassmannLevels/RatioJoin.lean

  The one-scale inequality, where the tree already has it, joined to the areas and the minors
  (Tom 2026-12-25: "now prove the one-scale inequality here"; "we're at a point where most stuff should be a
  join"; "why are we stuck on brandt … we have all dimensions and lever iconsion isoswaa"; "and evaluate").

  Searched first, every body. The tree's own form of the one-scale inequality is
  `RH.TransferOperator.HasRatio T r` (`Vendor/Whole/Dec23/TransferOperator/KernelGap.lean`): a unit vector `Ω`
  with `T Ω = λ Ω`, `λ > 0`, and `‖T f‖ ≤ r λ ‖f‖` for `f ⊥ Ω`. It is proved, by name:

  * for the supersingular Hecke step at every prime level `p` and every prime `ℓ ≠ p`, with no hypothesis:
    `RH.PictureJoins.brandt_hasRatio_every_level_supplied`, ratio `2√ℓ/(ℓ + 1) < 1`
    (`Vendor/Whole/Dec25/PictureJoins/WalkRatio.lean`, on `RH.FltInputs.ramanujan_every_level`);
  * for every half-step family with the bound of Ramanujan: `RH.PictureJoins.halfStep_hasRatio`. The icosian
    families of every level are of this kind (`Vendor/Whole/Dec25/IcosianEveryLevel`);
  * for the transfer operator of the 4D Wilson lattice, `SU(N)`, at every side `L` and `β ≥ 0`:
    `RH.TransferOperator.transfer_hasRatio`; with the ratio `40(1 − e^{−4β})` at every volume:
    `transfer_hasRatio_rate`, below one for `β ≤ 1/160` (`uniformGap_small`).

  Nothing of that is proved again here. This file is the join to `GramForm` and `TransferStep`:

  * `stepOfEigen`, `stepOfEigen_contracts`: a symmetric operator with such an eigenvector, divided by its
    eigenvalue, is a `VacuumStep ℝ H`, and the bound off `Ω` is `Contracts r`.
  * `eigen_area_le`, `eigen_minor_le`, **`eigen_ratio_iff_area`**: for `0 ≤ r ≤ 1` the bound off the vacuum
    holds exactly when `λ⁻¹ T` contracts the Gram determinant of every pair by `r²`; and then the 2×2 minors
    of its kernel are bounded by `r²` times the two squared areas.
  * **`hasRatio_area_minor`**: the same from `HasRatio T r`.
  * `halfStep_area_le`, **`halfStep_minor_le`**: for every half-step family with the bound of Ramanujan and
    `q > 1`, with `r = 2√q/(q + 1)`.
  * **`brandt_area_minor_every_level_supplied`**: at every prime level, with no hypothesis.
  * `rate_le_one`, **`transfer_area_minor`**: for the 4D Wilson transfer operator, `0 ≤ β ≤ 1/160`, every
    side `L`.

  Not joined here: `massGap_every_dimension` (`Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`), the gap of
  the shtuka of every dimension `8k`. It is a statement on the eigenvalues of `heckeAt S.G p` over `ℚ`, positive
  under `Connected`, with no rate; `HasRatio` needs the operator on the space with the weights `1/aut` and a
  rate, which there is the bound of Ramanujan for the matter block (`gap16_ge_touch`).

  Not proved here or anywhere in the tree: `HasRatio` for the 4D Wilson transfer operator with one ratio at
  every volume at a weak coupling (`RH.TransferOperator.UniformGap N β` for large `β`; `dag/YM_MAP.md` §8.4).
-/

import Vendor.Whole.Dec25.GrassmannLevels.TransferStep
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Dec23.TransferOperator.SmallCoupling

set_option autoImplicit false

noncomputable section

namespace RH.GrassmannLevels

open RH.TransferOperator (HasRatio)
open RH.GrassmannLevels.GramForm
open YangMills (HalfStepFamily)

/-! ### A symmetric operator with an eigenvector is a step with a vacuum -/

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric operator with a unit eigenvector `Ω` of eigenvalue `lam ≠ 0`, divided by `lam`: a step with
the vacuum `Ω`. -/
def stepOfEigen (T : H →L[ℝ] H) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam : ℝ} {Ω : H} (hl : lam ≠ 0)
    (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) : VacuumStep ℝ H where
  T := lam⁻¹ • (T : H →ₗ[ℝ] H)
  omega := Ω
  norm_omega := hΩ
  T_omega := by
    show lam⁻¹ • T Ω = Ω
    rw [hT, smul_smul, inv_mul_cancel₀ hl, one_smul]
  inner_omega_T := fun u => by
    show inner ℝ Ω (lam⁻¹ • T u) = inner ℝ Ω u
    have h : inner ℝ (T Ω) u = inner ℝ Ω (T u) := hs Ω u
    rw [real_inner_smul_right, ← h, hT, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

/-- The bound off the eigenvector is the one-scale inequality of the step. -/
theorem stepOfEigen_contracts (T : H →L[ℝ] H) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H}
    (hl : 0 < lam) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) :
    (stepOfEigen T hs hl.ne' hΩ hT).Contracts r := by
  intro u hu
  show ‖lam⁻¹ • T u‖ ≤ r * ‖u‖
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl]
  calc lam⁻¹ * ‖T u‖ ≤ lam⁻¹ * (r * lam * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hf u hu) (inv_nonneg.mpr hl.le)
    _ = r * ‖u‖ := by field_simp

/-- **The ratio contracts every area.** -/
theorem eigen_area_le (T : H →L[ℝ] H) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H}
    (hl : 0 < lam) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u v : H) :
    gramDet ℝ (lam⁻¹ • T u) (lam⁻¹ • T v) ≤ r ^ 2 * gramDet ℝ u v :=
  (stepOfEigen T hs hl.ne' hΩ hT).gramDet_T_le (stepOfEigen_contracts T hs hl hΩ hT hf) hr0 hr1 u v

/-- **The ratio bounds every 2×2 minor of the kernel.** -/
theorem eigen_minor_le (T : H →L[ℝ] H) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H}
    (hl : 0 < lam) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u v u' v' : H) :
    ‖crossGram ℝ u v (lam⁻¹ • T u') (lam⁻¹ • T v')‖ ^ 2 ≤ r ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') :=
  (stepOfEigen T hs hl.ne' hΩ hT).norm_sq_minor_T_le (stepOfEigen_contracts T hs hl hΩ hT hf) hr0 hr1
    u v u' v'

/-- **The one-scale inequality, in the tree's definition, is contraction of areas.** For a symmetric `T` with
`T Ω = lam Ω`, `lam > 0`, `‖Ω‖ = 1` and `0 ≤ r ≤ 1`: `‖T f‖ ≤ r lam ‖f‖` off `Ω` exactly when `lam⁻¹ T`
contracts the Gram determinant of every pair by `r²`. -/
theorem eigen_ratio_iff_area (T : H →L[ℝ] H) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H}
    (hl : 0 < lam) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) ↔
      ∀ u v : H, gramDet ℝ (lam⁻¹ • T u) (lam⁻¹ • T v) ≤ r ^ 2 * gramDet ℝ u v := by
  constructor
  · intro hf u v
    exact eigen_area_le T hs hl hΩ hT hf hr0 hr1 u v
  · intro h f hf
    have hc : ‖lam⁻¹ • T f‖ ≤ r * ‖f‖ :=
      (stepOfEigen T hs hl.ne' hΩ hT).contracts_of_area hr0 (fun u v => h u v) f hf
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl] at hc
    have h2 := mul_le_mul_of_nonneg_left hc hl.le
    rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at h2
    calc ‖T f‖ ≤ lam * (r * ‖f‖) := h2
      _ = r * lam * ‖f‖ := by ring

/-- **From the tree's `HasRatio`: areas and minors.** A symmetric operator with the ratio `r ≤ 1` has a vacuum
`Ω` and an eigenvalue `lam > 0` for which `lam⁻¹ T` contracts every Gram determinant by `r²` and has every 2×2
minor of its kernel bounded by `r²` times the two squared areas. -/
theorem hasRatio_area_minor {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (h : HasRatio T r)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧
      (∀ u v : H, gramDet ℝ (lam⁻¹ • T u) (lam⁻¹ • T v) ≤ r ^ 2 * gramDet ℝ u v) ∧
      ∀ u v u' v' : H,
        ‖crossGram ℝ u v (lam⁻¹ • T u') (lam⁻¹ • T v')‖ ^ 2 ≤ r ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h
  exact ⟨lam, Ω, hl, hΩ, hT, fun u v => eigen_area_le T hs hl hΩ hT hf hr0 hr1 u v,
    fun u v u' v' => eigen_minor_le T hs hl hΩ hT hf hr0 hr1 u v u' v'⟩

end general

/-! ### Half-step families: every level -/

section halfStep

open RH.PictureJoins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A half-step family with the bound of Ramanujan contracts every area** by `(2√q/(q + 1))²`. -/
theorem halfStep_area_le [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : 1 < F.q)
    (u v : EuclideanSpace ℝ ι) :
    gramDet ℝ (halfStepCLM F u) (halfStepCLM F v) ≤ F.r ^ 2 * gramDet ℝ u v := by
  have h := eigen_area_le (halfStepCLM F) (halfStepCLM_symm F) one_pos (norm_vacuum F)
    (by rw [halfStepCLM_vacuum, one_smul]) (fun f hf => by simpa using norm_halfStepCLM_le F hR f hf)
    F.r_nonneg_vendored (r_lt_one F hq).le u v
  simpa using h

/-- **The 2×2 minors of a half-step family's kernel**, with the bound of Ramanujan: at most
`(2√q/(q + 1))²` times the two squared areas. -/
theorem halfStep_minor_le [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : 1 < F.q)
    (u v u' v' : EuclideanSpace ℝ ι) :
    ‖crossGram ℝ u v (halfStepCLM F u') (halfStepCLM F v')‖ ^ 2
      ≤ F.r ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') := by
  have h := eigen_minor_le (halfStepCLM F) (halfStepCLM_symm F) one_pos (norm_vacuum F)
    (by rw [halfStepCLM_vacuum, one_smul]) (fun f hf => by simpa using norm_halfStepCLM_le F hR f hf)
    F.r_nonneg_vendored (r_lt_one F hq).le u v u' v'
  simpa using h

section everyLevel

open ModularCurve

/-- **Areas and minors of the supersingular Hecke step at every prime level, with no hypothesis.** For every
prime `p`, every place of `ℚ̄` over `p` and every prime `ℓ ≠ p`, the step of
`RH.PictureJoins.brandt_hasRatio_every_level_supplied` has a vacuum for which every Gram determinant contracts
by `(2√ℓ/(ℓ + 1))²` and every 2×2 minor of the kernel is bounded by that times the two squared areas. -/
theorem brandt_area_minor_every_level_supplied (p : ℕ) (hp : p.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧
      ∃ (lam : ℝ) (Ω : EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
        0 < lam ∧ ‖Ω‖ = 1 ∧ halfStepCLM F Ω = lam • Ω ∧
        (∀ u v, gramDet ℝ (lam⁻¹ • halfStepCLM F u) (lam⁻¹ • halfStepCLM F v)
          ≤ (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ^ 2 * gramDet ℝ u v) ∧
        ∀ u v u' v', ‖crossGram ℝ u v (lam⁻¹ • halfStepCLM F u') (lam⁻¹ • halfStepCLM F v')‖ ^ 2
          ≤ (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') := by
  obtain ⟨F, hq, -, -, hR, hlt⟩ := brandt_hasRatio_every_level_supplied p hp A hA ℓ hℓp
  exact ⟨F, hq, hasRatio_area_minor (halfStepCLM_symm F) hR (by positivity) hlt.le⟩

end everyLevel

end halfStep

/-! ### The transfer operator of the 4D Wilson lattice -/

section wilson

open RH.TransferOperator

/-- The small-coupling ratio `40(1 − e^{−4β})` is at most one for `β ≤ 1/160`. -/
theorem rate_le_one {β : ℝ} (h : β ≤ 1 / 160) : rate β ≤ 1 := by
  unfold rate
  have h1 := Real.add_one_le_exp (-(4 * β))
  linarith

/-- **Areas and minors of the 4D Wilson transfer operator at small coupling.** For `SU(N)` on a torus of any
side `L` and `0 ≤ β ≤ 1/160`, the transfer operator has a vacuum and a top eigenvalue for which every Gram
determinant contracts by `rate β ²` and every 2×2 minor of the kernel is bounded by that times the two squared
areas, `rate β = 40(1 − e^{−4β})`, the same at every volume. -/
theorem transfer_area_minor (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 160) :
    ∃ (lam : ℝ), ∃ Ω, 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
      (∀ u v, gramDet ℝ (lam⁻¹ • transfer N L β u) (lam⁻¹ • transfer N L β v)
        ≤ rate β ^ 2 * gramDet ℝ u v) ∧
      ∀ u v u' v', ‖crossGram ℝ u v (lam⁻¹ • transfer N L β u') (lam⁻¹ • transfer N L β v')‖ ^ 2
        ≤ rate β ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') :=
  hasRatio_area_minor (transfer_symm N L β) (transfer_hasRatio_rate N L hβ) (rate_nonneg hβ) (rate_le_one h)

end wilson

end RH.GrassmannLevels

#print axioms RH.GrassmannLevels.eigen_ratio_iff_area
#print axioms RH.GrassmannLevels.halfStep_minor_le
#print axioms RH.GrassmannLevels.brandt_area_minor_every_level_supplied
#print axioms RH.GrassmannLevels.transfer_area_minor
