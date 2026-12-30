import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Nov02.EsTower

/-!
# Thesis chapter 14, §14.3 and §14.4, at every prime level

Tom, 2026-12-29: "lets read just the thesis final chapter number theory in sections and see if they start to wire into our
lean now". Chapter 14 of `thesis_final` (`14_number_theory/chapter.md`) proves graph-RH and the finite gap at level 167 only,
from two axioms: Deligne's bound (its Lean, `Framework.NumberTheory.DeligneRamanujan`, assumes `eichler_shimura`) and
Jacquet–Langlands (`JacquetLanglandsB2.brandt_eq_newform_hecke`, an axiom). The tree has the Ramanujan form of the
supersingular Hecke step at every prime level, from FLT's inputs (`RH.FltInputs.ramanujan_every_level`). Here the
chapter's three statements follow from that form, at every level, with neither axiom.

* **`eigen_sq_le`** (Cor. 14.3.3): a family with the Ramanujan form has `λ² ≤ 4q` for every eigenvalue on a vector of
  mass zero.
* **`ihara_on_circle`** (Thm. 14.3.4): the roots of `q u² − λ u + 1` then lie on `‖u‖² = 1/q`, i.e. `Re s = ½` under
  `u = q^{−s}` (`RH.EsTower.ihara_root_on_circle_vendored`).
* **`gap_ge`** (Thm. 14.4.1): `λ` lies at least `(√q − 1)²` below the top eigenvalue `q + 1`, which the constant vector
  carries (`top_eigen`, the Ward identity).
* **`graph_rh_every_level`**: all three, at every prime `p`, for every prime `ℓ ≠ p`, on the supersingular Hecke matrix
  `ssHeckeMatrixC p κ 1 ℓ` with the masses `1/placeWidthChar`.

**Used by name.** `RH.FltInputs.ramanujan_every_level` (Dec23/FltInputs), `YangMills.HalfStepFamily.Ramanujan`,
`RH.EsTower.ihara_root_on_circle_vendored` (Nov02/EsTower). At 167 the tree already had these from the kernel certificate
(`RH.EsTower.L167_ramanujan_abs_vendored`, `RH.Thesis.Ramanujan167.ihara_root_on_circle_vendored`); at 41 and 83 likewise.

**What it does not say.** The two integrality hypotheses `hαc`, `hβc` are the ones under which `ssHeckeMatrixC` is defined at
all; they are carried as in `ramanujan_every_level`. The eigenvalue statements are about the mass-weighted step, the form in
which the Brandt matrix is self-adjoint (the chapter's §14.2.2 point that `B₂(167)` is not symmetric). Nothing here reaches
`ζ`: the top eigenvalue `q + 1` is the Eisenstein one, off the circle, as the chapter says (§14.5.2).
-/

set_option autoImplicit false

open ModularCurve

namespace RH.ThesisCh14

open Finset

section Family

variable {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι)

/-- **The Ward identity: the constant vector carries `q + 1`**, the Eisenstein eigenvalue of the chapter (§14.5.2). -/
theorem top_eigen (i : ι) : ∑ j, (F.count i j : ℝ) * 1 = (F.q : ℝ) + 1 := by
  simp only [mul_one]
  exact_mod_cast F.ward i

/-- **Cor. 14.3.3 from the Ramanujan form**: an eigenvalue of the counts on a vector of mass zero has `λ² ≤ 4q`. -/
theorem eigen_sq_le (hR : F.Ramanujan) {u : ι → ℝ} {lam : ℝ} (hu : u ≠ 0) (hperp : ∑ i, F.mass i * u i = 0)
    (hev : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) : lam ^ 2 ≤ 4 * (F.q : ℝ) := by
  have h := hR u hperp
  simp_rw [hev] at h
  have hS : 0 < ∑ i, F.mass i * u i ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
    have hk2 : 0 < u k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
    exact lt_of_lt_of_le (mul_pos (F.mass_pos k) hk2)
      (Finset.single_le_sum (fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg (u i))) (Finset.mem_univ k))
  have hrw : ∑ i, F.mass i * (lam * u i) ^ 2 = lam ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrw] at h
  exact le_of_mul_le_mul_right h hS

/-- **Thm. 14.3.4 from the Ramanujan form**: the Ihara roots of such an eigenvalue lie on `‖u‖² = 1/q`. -/
theorem ihara_on_circle (hR : F.Ramanujan) (hq : 0 < F.q) {u : ι → ℝ} {lam : ℝ} (hu : u ≠ 0)
    (hperp : ∑ i, F.mass i * u i = 0) (hev : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (z : ℂ)
    (hz : (F.q : ℂ) * z ^ 2 - lam * z + 1 = 0) : ‖z‖ ^ 2 = 1 / (F.q : ℝ) :=
  RH.EsTower.ihara_root_on_circle_vendored F.q hq lam (eigen_sq_le F hR hu hperp hev) z hz

/-- **Thm. 14.4.1 from the Ramanujan form**: such an eigenvalue lies at least `(√q − 1)²` below the top `q + 1`. -/
theorem gap_ge (hR : F.Ramanujan) {u : ι → ℝ} {lam : ℝ} (hu : u ≠ 0) (hperp : ∑ i, F.mass i * u i = 0)
    (hev : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) :
    (Real.sqrt F.q - 1) ^ 2 ≤ (F.q : ℝ) + 1 - |lam| := by
  have h := eigen_sq_le F hR hu hperp hev
  have hq : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have habs : |lam| ≤ Real.sqrt (4 * F.q) := Real.abs_le_sqrt h
  have h4 : Real.sqrt (4 * (F.q : ℝ)) = 2 * Real.sqrt F.q := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : (Real.sqrt F.q - 1) ^ 2 = (F.q : ℝ) - 2 * Real.sqrt F.q + 1 := by
    rw [sub_sq, Real.sq_sqrt hq]; ring
  rw [e]
  linarith [habs, h4]

end Family

/-- **Graph-RH and the finite gap at every prime level** (chapter 14, Cor. 14.3.3, Thm. 14.3.4 and Thm. 14.4.1, at every
`p` rather than at 167, with no Deligne or Jacquet–Langlands axiom). For a prime `p`, a valuation ring `A` of `ℚ̄` over `p` and
a prime `ℓ ≠ p`, the supersingular Hecke step at `ℓ` (counts the transposed `ssHeckeMatrixC`, masses `1/placeWidthChar`)
has top eigenvalue `ℓ + 1` on the constant vector, and every eigenvalue `λ` on a vector of mass zero has `λ² ≤ 4ℓ`, a gap of
at least `(√ℓ − 1)²` below the top, and Ihara roots on the circle `‖u‖² = 1/ℓ`. -/
theorem graph_rh_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      (∀ i, ∑ j, (F.count i j : ℝ) * 1 = ((ℓ : ℕ) : ℝ) + 1) ∧
      ∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 → ∑ i, F.mass i * u i = 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) →
        lam ^ 2 ≤ 4 * ((ℓ : ℕ) : ℝ) ∧ (Real.sqrt ((ℓ : ℕ) : ℝ) - 1) ^ 2 ≤ ((ℓ : ℕ) : ℝ) + 1 - |lam| ∧
          ∀ z : ℂ, (((ℓ : ℕ) : ℕ) : ℂ) * z ^ 2 - lam * z + 1 = 0 → ‖z‖ ^ 2 = 1 / ((ℓ : ℕ) : ℝ) := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  refine ⟨F, hq, hc, hm, fun i => by rw [top_eigen F i, hq], fun u lam hu hperp hev => ⟨?_, ?_, fun z hz => ?_⟩⟩
  · have h := eigen_sq_le F hR hu hperp hev
    rwa [hq] at h
  · have h := gap_ge F hR hu hperp hev
    rwa [hq] at h
  · have hq0 : 0 < F.q := by rw [hq]; exact ℓ.2.pos
    rw [← hq] at hz
    have h := ihara_on_circle F hR hq0 hu hperp hev z hz
    rwa [hq] at h

end RH.ThesisCh14
