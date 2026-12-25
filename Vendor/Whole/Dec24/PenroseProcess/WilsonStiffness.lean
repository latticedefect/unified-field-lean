import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw
import Vendor.Whole.Nov17.YmGapNewer.KanazawaEndgame

/-!
# The Wilson loops of the lattice are bounded by the stiffness of the sheet

Tom, 2026-12-24: "wire the stiffness to the wilson area law". ym_gap proves the Tomboulis–Yaffe inequality on the lattice of
OpenAI's statement (`YangMills.KanazawaEndgame.tomboulis_yaffe`): for a gauge group with a scalar centre element of order
`q ≥ 2`, every `β`, and the rectangles `R × T` of the plane (`i`, time) with `n = 2^p R = 2^{q'} T`, `q' ≥ 1`,

`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − Re ⟨F⁰[V]⟩)^{RT/n²}`,

with `F⁰[V]` the mean over the powers of the centre element of the vortex observables of the sheet `V`. That module and its
import cone (ten more files of ym_gap; its two trace-doubling modules are the tree's unit 64) were on disk and are brought into the build for this file by
`scripts/ymgap_port/bring_in.py`. `StiffnessAreaLaw.lean` has the other end: for a twist equal to its own inverse the vortex
deficit `1 − Z(τ)/Z(1)` of a cell is twice the stiffness of the cell's pair (`vortex_deficit_eq_stiffness`).

Here the two are joined, for a centre element of order two (the element `−1` of `SU(2)`):

* `cellZ_one_eq_wilsonZ`, `integral_vortexObs`: with every link free the cell's untwisted partition function is the Wilson
  partition function, and the mean of a vortex observable is the twisted partition function over it.
* `electricObs_two`: for `q = 2` the observable `F⁰` is `(1 + O)/2`, `O` the vortex observable of the sheet.
* **`deficit_eq_stiffness`**: the base of the inequality is the stiffness, `1 − Re ⟨F⁰[V]⟩ = pairStiff (cellX) (cellY)`, the
  pair being that of the whole torus under the twist of the sheet.
* **`wilson_le_stiffness`**: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) · pairStiff^{RT/n²}`.
* **`wilson_le_mined`**: when the pair's inner level is nonnegative it is a hole, and the base is what the Penrose process can
  mine from it, `1 − irrShare`.

What is not here: a bound on the stiffness of the sheet that is small. The inequality is an area law exactly when the stiffness of
the sheet's pair is at most `e^{−ρ n²}`, and that is the Tomboulis–Yaffe open problem, as ym_gap's `KanazawaEndgame` says. The
centre elements of order `q > 2` are not treated: there a twist is not its own inverse and the base is a mean over `k` of
`1 − Re ⟨O^{[k]}⟩`, which the stiffness bounds only from above (ym_gap's `SheetStiffness.vortexDeficit_le`, on OpenAI's own
lattice, not in this build).

On the proof path: confinement of the lattice's Wilson loops is a bound on the share of `M²` that can be mined from the hole of
each time sheet.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open MeasureTheory
open YangMills YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.PinnedStiffness YangMills.StiffnessPair YangMills.TwistRatio
open YangMills.ErgoStiffness (pairStiff)

variable {g : GaugeGroup} {l : ℕ+}

/-- **With every link free, the cell's untwisted partition function is the Wilson partition function.** -/
theorem cellZ_one_eq_wilsonZ (β : ℝ) (haar : Measure g.image) :
    cellZ (l := l) β (Measure.pi fun _ : Site l × Axis => haar) (fun _ => (1 : g.image)) = wilsonZ l β haar := by
  unfold cellZ wilsonZ
  simp only [twistEnergy_one]

/-- **The mean of a vortex observable is the twisted partition function over the untwisted one.** -/
theorem integral_vortexObs (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (ω : ℂ)
    (n : Site l × Directions → ℤ) :
    ∫ U, vortexObs β ω n U ∂wilsonLaw g l β haar = ((twistedPartition β haar ω n / wilsonZ l β haar : ℝ) : ℂ) := by
  have h := integral_vortexObs_mul β haar ω n (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  rw [h, integral_complex_ofReal, ← Complex.ofReal_mul, div_eq_inv_mul]
  rfl

/-- **For a centre element of order two the observable `F⁰` is `(1 + O)/2`.** -/
theorem electricObs_two (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) :
    electricObs β ω 2 n 0 U = (2 : ℂ)⁻¹ * (1 + vortexObs β ω n U) := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h0 : (((0 : ZMod 2).val : ℕ) : ℤ) = 0 := by decide
  have h1 : (((1 : ZMod 2).val : ℕ) : ℤ) = 1 := by decide
  unfold electricObs
  rw [hu, Finset.sum_pair (by decide), h0, h1, zero_smul, one_smul, vortexObs_zero]
  simp

/-- **The base of the Tomboulis–Yaffe inequality is the stiffness**: for a scalar centre element `z` with `z² = 1` and any integer
field `n` on the plaquettes, `1 − Re ⟨F⁰⟩` is the stiffness of the pair of the torus under the twist `z^n`. -/
theorem deficit_eq_stiffness (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzz : z * z = 1)
    (n : Site l × Directions → ℤ) :
    1 - (∫ U, electricObs β ω 2 n 0 U ∂wilsonLaw g l β (coreHaar g)).re =
      pairStiff (cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ n p))
        (cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ n p)) := by
  have := isProbabilityMeasure_wilsonLaw (l := l) β (coreHaar g)
  have hω := hz.norm_eq_one
  have hint : Integrable (fun U : Configuration g l => vortexObs β ω n U) (wilsonLaw g l β (coreHaar g)) :=
    integrable_of_bound (coreHaar g) β (continuous_vortexObs β ω n).measurable (norm_vortexObs_le hω β n)
  have hτ : ∀ p, z ^ n p * z ^ n p = 1 := fun p => by rw [← (Commute.refl z).mul_zpow, hzz, one_zpow]
  have hd := vortex_deficit_eq_stiffness β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ n p) hτ
  rw [cellZ_torus_scalar β (coreHaar g) hz n, cellZ_one_eq_wilsonZ] at hd
  have e : (fun U : Configuration g l => electricObs β ω 2 n 0 U) = fun U => (2 : ℂ)⁻¹ * (1 + vortexObs β ω n U) :=
    funext fun U => electricObs_two β ω n U
  have hc : (2 : ℂ)⁻¹ * (1 + ((twistedPartition β (coreHaar g) ω n / wilsonZ l β (coreHaar g) : ℝ) : ℂ)) =
      (((1 + twistedPartition β (coreHaar g) ω n / wilsonZ l β (coreHaar g)) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, integral_const_mul, integral_add (integrable_const _) hint, integral_vortexObs, integral_const, probReal_univ,
    one_smul, hc, Complex.ofReal_re]
  linarith

/-- **The Wilson loops are bounded by the stiffness of the sheet**: for a gauge group with a scalar centre element of order two, every
`β`, and the rectangles `R × T` of the plane (`i`, time) with `n = 2^p R = 2^{q'} T`, `q' ≥ 1`,
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) · pairStiff^{RT/n²}`, the pair being that of the torus under the twist of the time sheet. -/
theorem wilson_le_stiffness {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzz : z * z = 1)
    (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val)
    (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        pairStiff (cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p))
          (cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p))
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := tomboulis_yaffe hL β hz (q := 2) (by norm_num) hωχ hi p q' R T hR hT hq'
  rwa [deficit_eq_stiffness β hz hzz (sheet i 0 0)] at h

/-- **When the pair of the sheet is a hole, the base is what can be mined from it**, `1 − irrShare`. -/
theorem wilson_le_mined {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzz : z * z = 1)
    (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val)
    (hq' : 1 ≤ q')
    (hY : 0 ≤ cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p)) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        (1 - irrShare
          ((cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) +
            cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p)) / 2)
          (√(cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) *
            cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p))))
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := wilson_le_stiffness hL β hz hzz hωχ hi p q' R T hR hT hq'
  have hle : cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) ≤
      cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) := by
    unfold cellX cellY; exact pairY_le_pairX _ _ _
  have hsum : 0 < cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) +
      cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) := by
    rw [cellX_add_cellY]
    exact cellZ_pos β _ _
  rwa [irrShare_pair hY hle (by linarith), sub_sub_cancel]

end RH.PenroseProcess
