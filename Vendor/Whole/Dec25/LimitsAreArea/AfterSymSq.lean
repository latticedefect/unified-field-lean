import Vendor.Whole.Dec25.LimitsAreArea.AfterEisenstein

/-!
# The Eisenstein part from the symmetric square on the critical line

`SymSqLine` (`EisensteinPart.lean`) asks that `∫_ℝ M h(−½ − it) R_j(½ + it) / Λ(1 + 2it) dt → 0`, with `R_j = HeckeWave.rsR`
the continued Rankin–Selberg integral of the wave (`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean`). This file ties it
to `EisensteinCoeff`, and so to `EisensteinPart` and `EisensteinPartR`.

Used by name: `SymSqLine`, `EisensteinCoeff`, `eisensteinPart_iff_coeff`, `wave_incEis_unfold`,
`lintegral_tile_incEis_one`, `TestProfile`, `inv_volume_tile_ne_top` (this folder); `lintegral_wave_incEis_lt_top`,
`lintegral_incEis_lt_top`, `eisensteinPart_iff_R` (`AfterEisenstein.lean`); `HeckeWave.rsR`, `HeckeWave.rsR_residue_one`,
`rsM` (`RankinTheta.lean`); `RH.Paths.Scattering.completedZeta_two` (`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean`);
`WeylLaw.area_tile_real` (`Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean`); `integral_sq` (`ClassicalLimit/QueLimits.lean`);
Mathlib's `differentiableAt_completedZeta`.

New, proved:
* `residue_main_term`: **the residue at `w = 1` of `2 R_ψ(w)/Λ(2w)` is `‖ψ‖² / area(tile)`**, for every Hecke wave: the residue
  `‖ψ‖²/2` of `rsR` (`rsR_residue_one`), `Λ(2) = π/6`, and the area `π/6` of the tile. This is the main term of the
  Eisenstein part, `(area)⁻¹ ∫ y^{−2} h`, read off the tree's own `rsR`: the mean the waves must approach is the pole.
* `eisCoeffSmooth_of_line`: `SymSqLineSmooth ∧ MellinShift → EisensteinCoeffSmooth`.
* `eisCoeff_of_smooth`: `EisensteinCoeffSmooth ∧ ProfileApprox → EisensteinCoeff` (a sandwich: the unfolded integral is
  monotone in the profile, so smooth profiles squeezing `h` give the limit for `h`).
* `eisensteinPart_of_line`, `eisensteinPartR_of_line`: **`SymSqLine ∧ MellinShift ∧ ProfileApprox → EisensteinPart`**, and
  the same for `EisensteinPartR`, the form `limitsAreArea_of_weyl` takes.

Named Props (not proved here):
* `MellinShift`: for a Hecke wave and a smooth profile, the line integrand is integrable and
  `∫_0^∞ y^{−2} h(y) ∑_n |a_n(y)|² dy = ‖ψ‖² (area)⁻¹ ∫_0^∞ y^{−2} h(y) dy + (1/π) ∫_ℝ M h(−½ − it) R(½ + it)/Λ(1 + 2it) dt`.
  It is three steps: Mellin inversion `h(y) = (1/2πi) ∫_{(σ)} M h(−w) y^w dw`, `σ > 1`; the unfolding with the profile `y^w`
  for complex `w`, `∫_0^∞ y^{w−2} ∑ |a_n|² = 2 R(w)/Λ(2w)` (the tree has it for real `σ > 1`, `rsR_eq`); and the shift of
  the line to `½`, which crosses only the pole at `1`, whose residue is `residue_main_term`. The constants are those the
  three steps give (checked by hand against `residue_main_term`, `area_tile`, `rsR_eq`), not by Lean.
* `ProfileApprox`: a statement about profiles alone, no wave: every test profile is squeezed between smooth test profiles
  with means `∫ y^{−2} g` within `ε` (mollification).
* `SymSqLineSmooth`: `SymSqLine` for smooth profiles; `SymSqLine` gives it (`symSqLineSmooth_of_symSqLine`).

`SymSqLine` in `EisensteinPart.lean` is stated for continuous profiles. An earlier version of this note called that a
defect (a non-integrable integrand, so a clause true for no reason). An independent check (2026-12-25) found that claim
wrong: for a fixed wave `R(½+it)/Λ(1+2it)` decays like `e^{−π|t|/2}`, through the archimedean factor, and does not grow.
Here the line statement is used for smooth profiles (`SymSqLineSmooth`), where the integrability is part of `MellinShift`,
and the passage to continuous profiles is the wave-free `ProfileApprox`. The same check proved, in its own file, that
given `MellinShift` and `ProfileApprox` the statement `SymSqLineSmooth` is **equivalent** to `EisensteinPart`: the line
statement is the Eisenstein part rewritten, not a weaker input.

Triviality: `MellinShift` does not contain the conclusion: it is an identity for each single wave, true or false wave by wave,
and says nothing about `j → ∞`; the limit comes only from `SymSqLineSmooth`. `residue_main_term` uses the tree's `rsR` and
would fail with an arbitrary function in its place (its residue is the mass of `ψ`, from the theta-series construction).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit
open scoped ENNReal Topology ContDiff

/-! ## 1. The objects -/

/-- The unfolded integral of `ψ` against the profile `h`: `∫_0^∞ y^{−2} h(y) ∑_n |a_n(y)|² dy`. -/
def unfolded (ψ : ℂ → ℂ) (h : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2

/-- The mean of a profile: `∫_0^∞ y^{−2} h(y) dy` (that is `M h(−1)`). -/
def profMean (h : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y)

/-- The integrand of the line `Re w = ½`: `M h(−½ − it) R(½ + it) / Λ(1 + 2it)`. -/
def lineIntegrand {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) (h : ℝ → ℝ) (t : ℝ) : ℂ :=
  mellin (fun y => (h y : ℂ)) (-(1 / 2 + t * Complex.I)) * hw.rsR (1 / 2 + t * Complex.I) /
    completedRiemannZeta (1 + 2 * t * Complex.I)

/-- A smooth test profile. -/
structure SmoothProfile (h : ℝ → ℝ) : Prop where
  test : TestProfile h
  smooth : ContDiff ℝ ∞ h

/-- **The Mellin step, the unfolding at complex `w` and the shift of the line** (named Prop). -/
def MellinShift : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (hw : HeckeWave ψ s lam) (h : ℝ → ℝ), SmoothProfile h →
    Integrable (lineIntegrand hw h) ∧
      (((unfolded ψ h).toReal : ℝ) : ℂ) =
        ((rsM ψ * ((volume : Measure ℍ).real tile)⁻¹ * (profMean h).toReal : ℝ) : ℂ) +
          (1 / Real.pi : ℂ) * ∫ t : ℝ, lineIntegrand hw h t

/-- `SymSqLine` for smooth profiles. -/
def SymSqLineSmooth : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam),
    ∀ h : ℝ → ℝ, SmoothProfile h → Tendsto (fun j => ∫ t : ℝ, lineIntegrand (hb j).wave h t) atTop (𝓝 0)

/-- `EisensteinCoeff` for smooth profiles. -/
def EisensteinCoeffSmooth : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ h : ℝ → ℝ, SmoothProfile h →
      Tendsto (fun j => unfolded (ψ j) h) atTop (𝓝 (((volume : Measure ℍ) tile)⁻¹ * profMean h))

/-- **Smooth profiles squeeze every test profile** (named Prop, about profiles only). -/
def ProfileApprox : Prop :=
  ∀ h : ℝ → ℝ, TestProfile h → ∀ ε : ℝ, 0 < ε → ∃ g₁ g₂ : ℝ → ℝ, SmoothProfile g₁ ∧ SmoothProfile g₂ ∧
    (∀ y, g₁ y ≤ h y) ∧ (∀ y, h y ≤ g₂ y) ∧ (profMean g₂).toReal - (profMean g₁).toReal ≤ ε

theorem symSqLineSmooth_of_symSqLine (hS : SymSqLine) : SymSqLineSmooth :=
  fun b ψ s lam hb h hh => hS b ψ s lam hb h hh.test

/-! ## 2. The residue is the mean -/

/-- **The residue at `1` of `2 R_ψ(w)/Λ(2w)` is `‖ψ‖²/area`.** -/
theorem residue_main_term {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) :
    Tendsto (fun w : ℂ => (w - 1) * (2 * hw.rsR w / completedRiemannZeta (2 * w))) (𝓝[≠] 1)
      (𝓝 ((rsM ψ * ((volume : Measure ℍ).real tile)⁻¹ : ℝ) : ℂ)) := by
  have h1 := hw.rsR_residue_one
  have hΛ : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := RH.Paths.Scattering.completedZeta_two
  have hne : completedRiemannZeta 2 ≠ 0 := by
    rw [hΛ]; exact div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (by norm_num)
  have hc : ContinuousAt (fun w : ℂ => 2 / completedRiemannZeta (2 * w)) 1 := by
    have hd : ContinuousAt completedRiemannZeta (2 * 1) := by
      rw [mul_one]
      exact (differentiableAt_completedZeta two_ne_zero (by norm_num)).continuousAt
    have hm : ContinuousAt (fun w : ℂ => 2 * w) 1 := (continuous_const_mul 2).continuousAt
    refine continuousAt_const.div (hd.comp hm) ?_
    simpa using hne
  have h2 : Tendsto (fun w : ℂ => 2 / completedRiemannZeta (2 * w)) (𝓝[≠] 1) (𝓝 (2 / completedRiemannZeta 2)) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    simpa using this
  have h3 := h1.mul h2
  have e : ((rsM ψ * ((volume : Measure ℍ).real tile)⁻¹ : ℝ) : ℂ) = (rsM ψ : ℂ) / 2 * (2 / completedRiemannZeta 2) := by
    rw [hΛ, WeylLaw.area_tile_real]
    push_cast
    field_simp
  rw [e]
  refine h3.congr fun w => ?_
  ring

/-! ## 3. Finiteness and monotonicity -/

theorem unfolded_ne_top {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) {h : ℝ → ℝ} (hh : TestProfile h) :
    unfolded ψ h ≠ ⊤ := by
  rw [unfolded, ← wave_incEis_unfold hw.smooth hw.inv hw.odd hh.measurable]
  exact ENNReal.mul_ne_top (by norm_num) (lintegral_wave_incEis_lt_top hw hh).ne

theorem profMean_ne_top {h : ℝ → ℝ} (hh : TestProfile h) : profMean h ≠ ⊤ := by
  rw [profMean, ← lintegral_tile_incEis_one hh.measurable]
  exact ENNReal.mul_ne_top (by norm_num) (lintegral_incEis_lt_top hh).ne

theorem unfolded_mono (ψ : ℂ → ℂ) {g h : ℝ → ℝ} (hgh : ∀ y, g y ≤ h y) : unfolded ψ g ≤ unfolded ψ h :=
  lintegral_mono fun y => by
    gcongr
    exact hgh y

theorem profMean_mono {g h : ℝ → ℝ} (hgh : ∀ y, g y ≤ h y) : profMean g ≤ profMean h :=
  lintegral_mono fun y => by
    gcongr
    exact hgh y

theorem toReal_target (h : ℝ → ℝ) :
    (((volume : Measure ℍ) tile)⁻¹ * profMean h).toReal = ((volume : Measure ℍ).real tile)⁻¹ * (profMean h).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-! ## 4. The joins -/

/-- **`SymSqLineSmooth ∧ MellinShift → EisensteinCoeffSmooth`.** -/
theorem eisCoeffSmooth_of_line (hS : SymSqLineSmooth) (hM : MellinShift) : EisensteinCoeffSmooth := by
  intro b ψ s lam hb h hh
  have hfin : ∀ j, unfolded (ψ j) h ≠ ⊤ := fun j => unfolded_ne_top (hb j).wave hh.test
  have hL : ((volume : Measure ℍ) tile)⁻¹ * profMean h ≠ ⊤ :=
    ENNReal.mul_ne_top inv_volume_tile_ne_top (profMean_ne_top hh.test)
  rw [← ENNReal.tendsto_toReal_iff hfin hL, toReal_target]
  set c : ℝ := ((volume : Measure ℍ).real tile)⁻¹ * (profMean h).toReal with hc
  have e : ∀ j, (unfolded (ψ j) h).toReal = c + 1 / Real.pi * (∫ t : ℝ, lineIntegrand (hb j).wave h t).re := by
    intro j
    have h1 := congrArg Complex.re (hM (ψ j) (s j) (lam j) (hb j).wave h hh).2
    have hm : rsM (ψ j) = 1 := integral_sq hb j
    rw [hm, one_mul] at h1
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.div_ofReal_re, Complex.one_re,
      Complex.div_ofReal_im, Complex.one_im, zero_div, zero_mul, sub_zero] at h1
    rw [h1, hc]
  simp only [e]
  have hre : Tendsto (fun j => (∫ t : ℝ, lineIntegrand (hb j).wave h t).re) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp (hS b ψ s lam hb h hh)
    rw [Complex.zero_re] at this
    exact this
  have := tendsto_const_nhds (x := c) |>.add (hre.const_mul (1 / Real.pi))
  simpa using this

/-- **The sandwich: smooth profiles give every test profile.** -/
theorem eisCoeff_of_smooth (hS : EisensteinCoeffSmooth) (hA : ProfileApprox) : EisensteinCoeff := by
  intro b ψ s lam hb h hh
  set c : ℝ := ((volume : Measure ℍ).real tile)⁻¹ with hcdef
  have hc0 : 0 < c := inv_pos.2 (by rw [WeylLaw.area_tile_real]; positivity)
  -- every smooth profile, in real numbers
  have hR : ∀ g : ℝ → ℝ, SmoothProfile g →
      Tendsto (fun j => (unfolded (ψ j) g).toReal) atTop (𝓝 (c * (profMean g).toReal)) := by
    intro g hg
    have hfin : ∀ j, unfolded (ψ j) g ≠ ⊤ := fun j => unfolded_ne_top (hb j).wave hg.test
    have hL : ((volume : Measure ℍ) tile)⁻¹ * profMean g ≠ ⊤ :=
      ENNReal.mul_ne_top inv_volume_tile_ne_top (profMean_ne_top hg.test)
    have := (ENNReal.tendsto_toReal_iff hfin hL).2 (hS b ψ s lam hb g hg)
    rwa [toReal_target] at this
  have hfin : ∀ j, unfolded (ψ j) h ≠ ⊤ := fun j => unfolded_ne_top (hb j).wave hh
  have hL : ((volume : Measure ℍ) tile)⁻¹ * profMean h ≠ ⊤ :=
    ENNReal.mul_ne_top inv_volume_tile_ne_top (profMean_ne_top hh)
  show Tendsto (fun j => unfolded (ψ j) h) atTop (𝓝 (((volume : Measure ℍ) tile)⁻¹ * profMean h))
  rw [← ENNReal.tendsto_toReal_iff hfin hL, toReal_target]
  set L : ℝ := c * (profMean h).toReal with hLdef
  -- the squeeze
  have hsq : ∀ ε : ℝ, 0 < ε → ∃ g₁ g₂ : ℝ → ℝ, SmoothProfile g₁ ∧ SmoothProfile g₂ ∧
      (∀ j, (unfolded (ψ j) g₁).toReal ≤ (unfolded (ψ j) h).toReal) ∧
      (∀ j, (unfolded (ψ j) h).toReal ≤ (unfolded (ψ j) g₂).toReal) ∧
      L - ε / 2 < c * (profMean g₁).toReal ∧ c * (profMean g₂).toReal < L + ε / 2 := by
    intro ε hε
    set δ : ℝ := ε / (2 * (c + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hcδ : c * δ < ε / 2 := by
      rw [hδ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨g₁, g₂, hg₁, hg₂, h1, h2, hgap⟩ := hA h hh δ hδ0
    have m1 : (profMean g₁).toReal ≤ (profMean h).toReal :=
      ENNReal.toReal_mono (profMean_ne_top hh) (profMean_mono h1)
    have m2 : (profMean h).toReal ≤ (profMean g₂).toReal :=
      ENNReal.toReal_mono (profMean_ne_top hg₂.test) (profMean_mono h2)
    refine ⟨g₁, g₂, hg₁, hg₂, fun j => ENNReal.toReal_mono (hfin j) (unfolded_mono _ h1),
      fun j => ENNReal.toReal_mono (unfolded_ne_top (hb j).wave hg₂.test) (unfolded_mono _ h2), ?_, ?_⟩
    · have : c * (profMean h).toReal ≤ c * (profMean g₁).toReal + c * δ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
      linarith
    · have : c * (profMean g₂).toReal ≤ c * (profMean h).toReal + c * δ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
      linarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨g₁, -, hg₁, -, h1, -, hlo, -⟩ := hsq (L - a) (by linarith)
    filter_upwards [(hR g₁ hg₁).eventually_const_lt (show L - (L - a) / 2 - (L - a) / 2 < c * (profMean g₁).toReal
      by linarith)] with j hj
    linarith [h1 j]
  · obtain ⟨-, g₂, -, hg₂, -, h2, -, hhi⟩ := hsq (a - L) (by linarith)
    filter_upwards [(hR g₂ hg₂).eventually_lt_const (show c * (profMean g₂).toReal < L + (a - L) / 2 + (a - L) / 2
      by linarith)] with j hj
    linarith [h2 j]

/-- **The Eisenstein part from the symmetric square on the critical line.** -/
theorem eisensteinPart_of_line (hS : SymSqLine) (hM : MellinShift) (hA : ProfileApprox) : EisensteinPart :=
  eisensteinPart_iff_coeff.2 (eisCoeff_of_smooth (eisCoeffSmooth_of_line (symSqLineSmooth_of_symSqLine hS) hM) hA)

/-- The same, in the Bochner form `limitsAreArea_of_weyl` takes. -/
theorem eisensteinPartR_of_line (hS : SymSqLine) (hM : MellinShift) (hA : ProfileApprox) : EisensteinPartR :=
  eisensteinPart_iff_R.1 (eisensteinPart_of_line hS hM hA)

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.residue_main_term
#print axioms RH.GravityLaw.LimitsAreAreaProof.unfolded_ne_top
#print axioms RH.GravityLaw.LimitsAreAreaProof.profMean_ne_top
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisCoeffSmooth_of_line
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisCoeff_of_smooth
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisensteinPart_of_line
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisensteinPartR_of_line
#print axioms RH.GravityLaw.LimitsAreAreaProof.symSqLineSmooth_of_symSqLine
