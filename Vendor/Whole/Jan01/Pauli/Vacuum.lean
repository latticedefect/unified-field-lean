import Vendor.Whole.Jan01.Pauli.Rung
import Vendor.Whole.Dec30.ThesisDirac.ElectronLine

/-!
# The electron's mass and the vacuum: the `25` is the electron's at 197, the `27` is the vacuum's determinant at 167, and how the vacuum answers a shift

**In plain words.** The thesis's mass is `m = m_Pl φ^{−107} √(25/27)` (`RH.Pauli.rungMass`). The three numbers have owners. The `107` is a count on the electron's network at 197 (`depth_is_197`). The `5` is the electron's own mass on that network, before any flow (`RH.ThesisDirac.electron_bare_mass`). And the `27` is the size of the determinant of the vacuum's network at 167, so that `1/√27` is what a sum over one real field with that network as its kernel gives.
Now shift that kernel by a number `s`. To first order the vacuum answers with the trace of its inverse, and that is `−12`, exactly.

* **`vacuum_trace`**: `tr B₂(167)⁻¹ = −12`. `vacuum_det`: `det (B₂(167) + s) = −27 (1 − 12 s + …)`.
* `vacMass G s`: the mass with the shifted vacuum, `5 φ^{−107} / √|det (B₂(167) + s)|` in Planck's units. **`vacMass_zero`**: at `s = 0` it is the thesis's. **`electron_bare`**: the 5 is the electron's.
* **`vacMass_slope`**: a shift `s` changes the mass by the share `6 s`.

**A prediction, not a theorem** (2027-01-01). With `s = α²` the mass is `1 + 6α²` times the thesis's, and Newton's constant comes out as `6.67449 · 10⁻¹¹` in SI units, from the electron's mass and `α` alone. The measured one is `6.67430(15)` (CODATA 2022): `1.2` of its errors away, where without the shift it is `27`. Of the two most precise single measurements (Li and others, Nature 2018) it agrees with `6.674484(78)` and is `3.9` errors from `6.674184(78)`.
**What is not derived.** That the shift is `α²`: it has the sign of a mass squared, and the thesis reads gravity as the square of electromagnetism, and that is a reading; what chapter 10's action has to say is in `Sheets.lean` and `Twin.lean`. If gravity's field is a change of the network that light walks on, it follows (`Moving.lean`). About twenty corrections were tried before and beside this one, so that one of them fits as well as this by chance is not rare, perhaps one time in five. A better `G` decides it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Real Matrix RH.Thesis.Framework.Brandt Polynomial

/-- Three times the inverse of the step at 2 at 167. -/
def vacInv : Matrix (Fin 15) (Fin 15) ℤ := !![-1, 4, 0, 2, -2, -4, -2, 2, 2, 8, 4, -4, -4, 0, -4; 2, -2, 0, -1, 1, 2, 1, -1, -1, -4, -2, 2, 2, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 1, -1, 0, -2, 2, 4, 2, -2, -2, -8, -4, 3, 4, 0, 4; -1, 1, 0, 2, 1, -1, -2, -1, 2, 2, 1, -1, -1, 0, -1; -2, 2, 0, 4, -1, -6, -1, 2, 2, 10, 5, -4, -5, -1, -4; -1, 1, 0, 2, -2, -1, 1, 2, -1, 2, 1, -1, -1, 0, -1; 1, -1, 0, -2, -1, 2, 2, 0, 0, -2, -1, 1, 1, 1, 0; 1, -1, 0, -2, 2, 2, -1, 0, 0, -2, -1, 1, 1, 1, 0; 4, -4, 0, -8, 2, 10, 2, -2, -2, -14, -4, 6, 7, 0, 4; 2, -2, 0, -4, 1, 5, 1, -1, -1, -4, -2, 2, 2, 0, 2; -6, 6, 3, 9, -3, -12, -3, 3, 3, 18, 6, -8, -9, 0, -6; -2, 2, 0, 4, -1, -5, -1, 1, 1, 7, 2, -3, -2, 0, -2; 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, -1, 1; -2, 2, 0, 4, -1, -4, -1, 0, 0, 4, 2, -2, -2, 1, 0]

theorem vacInv_mul : B167 * vacInv = (3 : ℤ) • 1 := by decide +kernel

/-- The vacuum's network over the reals. -/
def vac : Matrix (Fin 15) (Fin 15) ℝ := B167.map (Int.castRingHom ℝ)

theorem vac_inv : vac⁻¹ = (1 / 3 : ℝ) • vacInv.map (Int.castRingHom ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  have h := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℤ => M.map (Int.castRingHom ℝ)) vacInv_mul
  simp only [Matrix.map_mul] at h
  have e : ((3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)).map (Int.castRingHom ℝ) = (3 : ℝ) • 1 := by
    ext i j
    show ((((3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) i j : ℤ) : ℝ) = _
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [vac, Matrix.mul_smul, h, e, smul_smul]; norm_num

/-- **How the vacuum answers a shift**: the trace of the inverse of its network is `−12`. -/
theorem vacuum_trace : vac⁻¹.trace = -12 := by
  have t : vacInv.trace = -36 := by decide +kernel
  have e : (vacInv.map (Int.castRingHom ℝ)).trace = ((vacInv.trace : ℤ) : ℝ) := by simp [Matrix.trace]
  rw [vac_inv, Matrix.trace_smul, e, t]; norm_num

theorem vac_det : vac.det = -27 := by
  have b : B167 = RH.Connect.BrandtCharpoly.brandt167 := by decide +kernel
  have h : B167.det = -27 := by rw [b]; exact RH.ThesisCh4.det_B
  have e : vac = (Int.castRingHom ℝ).mapMatrix B167 := rfl
  rw [e, ← RingHom.map_det, h]; norm_num

/-- **The vacuum's determinant after a shift.** -/
theorem vacuum_det : ∃ R : ℝ[X], ∀ s : ℝ, (vac + s • 1).det = -27 * (1 - 12 * s + R.eval s * s ^ 2) := by
  refine ⟨(det (1 + (X : ℝ[X]) • vac⁻¹.map C)).divX.divX, fun s => ?_⟩
  have u : IsUnit vac.det := by rw [vac_det]; norm_num
  have e : vac + s • 1 = vac * (1 + s • vac⁻¹) := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_nonsing_inv _ u]
  rw [e, Matrix.det_mul, vac_det, Matrix.det_one_add_smul, vacuum_trace]
  congr 1; ring

/-- **The mass with the vacuum shifted by `s`**: the electron's own mass at 197 over the root of the vacuum's determinant, 107 golden steps below Planck's. -/
def vacMass (G s : ℝ) : ℝ := (goldenRatio ^ 107)⁻¹ * (5 / √|(vac + s • 1).det|) / √G

/-- **The 5 is the electron's**: what the network at 197 gives its wave as a mass, before any flow. -/
theorem electron_bare : RH.ThesisDirac.own RH.ThesisDirac.net197 RH.ThesisDirac.eField = (5 : ℂ) • RH.ThesisDirac.eField ∧ RH.ThesisDirac.eField ≠ 0 := ⟨RH.ThesisDirac.electron_bare_mass, RH.ThesisDirac.eField_ne⟩

/-- **Without a shift it is the thesis's mass.** -/
theorem vacMass_zero (G : ℝ) : vacMass G 0 = rungMass G := by
  have h : √(25 / 27 : ℝ) = 5 / √27 := by rw [Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [vacMass, rungMass, zero_smul, add_zero, vac_det, h]; norm_num

/-- **A shift `s` of the vacuum changes the mass by the share `6 s`.** -/
theorem vacMass_slope (G : ℝ) : HasDerivAt (vacMass G) (6 * rungMass G) 0 := by
  obtain ⟨R, hR⟩ := vacuum_det
  have h0 : HasDerivAt (fun s : ℝ => -27 * (1 - 12 * s + R.eval s * s ^ 2)) 324 0 := by
    have h1 : HasDerivAt (fun s : ℝ => R.eval s * s ^ 2) 0 0 := by
      exact ((R.hasDerivAt (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
    have h2 := ((((hasDerivAt_id' (0 : ℝ)).const_mul 12).const_sub 1).add h1).const_mul (-27 : ℝ)
    refine h2.congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ => (vac + s • 1).det) 324 0 := h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hR)
  have v0 : (vac + (0 : ℝ) • 1).det = -27 := by rw [zero_smul, add_zero, vac_det]
  have neg : ∀ᶠ s in nhds (0 : ℝ), (vac + s • 1).det < 0 := h3.continuousAt.eventually (gt_mem_nhds (by show (vac + (0 : ℝ) • 1).det < 0; rw [v0]; norm_num))
  have h4 : HasDerivAt (fun s : ℝ => √|(vac + s • 1).det|) (-324 / (2 * √27)) 0 := by
    have h5 := h3.neg.sqrt (by rw [Pi.neg_apply, v0]; norm_num)
    rw [Pi.neg_apply, v0, neg_neg] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [neg] with s hs
    rw [abs_of_neg hs]; rfl
  have w0 : √|(vac + (0 : ℝ) • 1).det| = √27 := by rw [v0]; norm_num
  have r27 : √(27 : ℝ) ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  have p27 : 0 < √(27 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h6 := ((((hasDerivAt_const (0 : ℝ) (5 : ℝ)).div h4 (by rw [w0]; exact p27.ne')).const_mul (goldenRatio ^ 107)⁻¹).div_const (√G))
  refine h6.congr_deriv ?_
  rw [← vacMass_zero, vacMass, w0, r27]
  have e : (0 * √27 - 5 * (-324 / (2 * √27))) / 27 = 6 * (5 / √(27 : ℝ)) := by field_simp; norm_num
  rw [e]; ring

end RH.Pauli

#print axioms RH.Pauli.vacuum_trace
#print axioms RH.Pauli.vacuum_det
#print axioms RH.Pauli.vacMass_zero
#print axioms RH.Pauli.vacMass_slope
