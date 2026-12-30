import Vendor.Whole.Dec30.WaveSystem.TrackD1.Inner

/-!
# Layer 2c, Track D1: the `W`-sum of `(Im gz)^s` is the lattice Eisenstein series, for complex `s`

Step 3 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`), its first part: for `Re s > 1` and `z`
generic, `Σ_{g ∈ W} 1_{strip}(gz) (Im gz)^s = E(z, s)` (`tsum_strip_cpow`); with bounds and joint continuity of `E` on the
line `Re s = σ > 1`.

**Tree hits used by name.**
* `RH.BilliardBound.bijective_bot`, `botW`, `botW_mem`, `latS`, `latS_botW`, `inStrip`, `generic`
  (`Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean`): at a generic point `(g, ±) ↦ ±(c, d)` is a bijection from
  `inStrip z × Bool` onto the coprime pairs. The real case is the tree's `eisW_eq_eisensteinE`; its proof is followed here
  with complex exponents.
* `RH.Paths.Scattering.eisensteinE`, `eisSummandS` (`Definitions/Def_RH_Triangle_Scattering.lean`);
  `summable_eisensteinE_vendored`, `norm_eisSummandS_le_of_vendored` (`Vendor/Nov01/Scattering.lean`).
* `RH.WaveSystem.eisCont`, `eisCont_eq`, `completedZeta_ne_zero_of_one_le_re` (`EisensteinLine.lean`).
* `RH.WaveSystem.TrackA.continuousOn_eisStar₂` (`TrackA/JointContinuity.lean`): `E*` is jointly continuous off `0, ½, 1`.
* Mathlib: `EisensteinSeries.summand_bound_of_mem_verticalStrip`, `summable_one_div_norm_rpow`, `differentiableAt_completedZeta`.

**Here.**
* `im_div_normSq_botW`, `eisSummandS_botW`: the lattice summand at the bottom row of `g` is `(Im gz)^s`.
* **`tsum_strip_cpow`**: `Σ_W 1_{strip}(gz) (Im gz)^s = eisensteinE s z` for `Re s > 1`, `z` generic.
* `norm_eisensteinE_le`: `‖E(z, s)‖ ≤ (Im z)^{Re s} r^{−2 Re s} Σ_{v ∈ ℤ²} ‖v‖^{−2 Re s}` on a vertical strip.
* `continuous_eisCont_line`: `(z, t) ↦ E(z, σ + it)` is continuous on `ℍ × ℝ` for `σ > 1`.

**What is not here.** Mellin inversion of the pseudo-Eisenstein series (`Mellin.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W halfStrip latS botW botW_mem inStrip latS_botW generic bijective_bot)
open RH.Paths.Scattering (eisensteinE eisSummandS eisStar)
open scoped ENNReal Topology ComplexConjugate

/-! ## 1. The lattice summand at a bottom row -/

theorem im_div_normSq_botW (g : W) (b : Bool) (z : ℍ) :
    z.im / Complex.normSq ((((botW g b) 0 : ℤ) : ℂ) * (z : ℂ) + (((botW g b) 1 : ℤ) : ℂ)) = (g • z).im := by
  have h := latS_botW 1 g b z
  simp only [latS, Real.rpow_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (div_nonneg z.im_pos.le (Complex.normSq_nonneg _)) (g • z).im_pos.le).1 h

theorem eisSummandS_botW (s : ℂ) (g : W) (b : Bool) (z : ℍ) :
    eisSummandS s z (botW g b) = (((g • z).im : ℝ) : ℂ) ^ s := by
  unfold eisSummandS
  rw [UpperHalfPlane.coe_im, im_div_normSq_botW]

/-- **The `W`-sum is the lattice Eisenstein series**: for `Re s > 1` and `z` generic,
`Σ_{g ∈ W} 1_{strip}(gz) (Im gz)^s = ½ Σ_{(c,d) = 1} (y/|cz + d|²)^s = E(z, s)`. -/
theorem tsum_strip_cpow {s : ℂ} (hs : 1 < s.re) {z : ℍ} (hz : z ∈ generic) :
    ∑' g : W, halfStrip.indicator (fun w : ℍ => ((w.im : ℝ) : ℂ) ^ s) (g • z) = eisensteinE s z := by
  set Φ := Equiv.ofBijective _ (bijective_bot hz) with hΦ
  have hsum := RH.Paths.Scattering.summable_eisensteinE_vendored hs z
  set F : EisensteinSeries.gammaSet 1 1 0 → ℂ := fun v => eisSummandS s z v with hFdef
  have h1 : ∑' v, F v = ∑' p : inStrip z × Bool, F (Φ p) := (Φ.tsum_eq F).symm
  have hF : ∀ p : inStrip z × Bool, F (Φ p) = ((((p.1 : W) • z).im : ℝ) : ℂ) ^ s :=
    fun p => eisSummandS_botW s p.1 p.2 z
  have hsum' : Summable fun p : inStrip z × Bool => F (Φ p) := Φ.summable_iff.2 hsum
  have h2 : ∑' p : inStrip z × Bool, F (Φ p) = 2 * ∑' g : inStrip z, ((((g : W) • z).im : ℝ) : ℂ) ^ s := by
    rw [hsum'.tsum_prod' (fun g => (hasSum_fintype _).summable)]
    simp only [hF, tsum_fintype, Fintype.sum_bool]
    rw [← tsum_mul_left]
    exact tsum_congr fun g => by ring
  have h3 : ∑' g : W, halfStrip.indicator (fun w : ℍ => ((w.im : ℝ) : ℂ) ^ s) (g • z) =
      ∑' g : inStrip z, ((((g : W) • z).im : ℝ) : ℂ) ^ s := by
    rw [tsum_subtype (inStrip z) (fun g : W => (((g • z).im : ℝ) : ℂ) ^ s)]
    refine tsum_congr fun g => ?_
    by_cases h : g • z ∈ halfStrip
    · rw [indicator_of_mem h, indicator_of_mem (show g ∈ inStrip z from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ inStrip z from h)]
  have h4 : eisensteinE s z = (1 / 2) * ∑' v, F v := rfl
  rw [h3, h4, h1, h2]
  ring

/-! ## 2. Bounds and continuity of `E` on the line `Re s = σ > 1` -/

/-- **`E(z, s)` on a vertical strip**, `Re s > 1`. -/
theorem norm_eisensteinE_le {s : ℂ} (hs : 1 < s.re) {A B : ℝ} (hB : 0 < B) {z : ℍ} (hz : z ∈ verticalStrip A B) :
    ‖eisensteinE s z‖ ≤ z.im ^ s.re * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * s.re)) *
      ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(2 * s.re))) := by
  set c : (Fin 2 → ℤ) → ℝ := fun v =>
    z.im ^ s.re * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re))) with hc
  have hS : Summable c :=
    ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).mul_left _).mul_left _
  have hr := (EisensteinSeries.r_pos ⟨⟨A, B⟩, hB⟩).le
  have hc0 : ∀ v, 0 ≤ c v := fun v => by positivity
  have hb : ∀ v : EisensteinSeries.gammaSet 1 1 0, ‖eisSummandS s z v‖ ≤ c v := fun v =>
    RH.Paths.Scattering.norm_eisSummandS_le_of_vendored hs z v
      (EisensteinSeries.summand_bound_of_mem_verticalStrip (z := z) (by linarith) v hB hz)
  have hS' : Summable fun v : EisensteinSeries.gammaSet 1 1 0 => c v := hS.subtype _
  have h1 : ‖∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s z v‖ ≤ ∑' v : Fin 2 → ℤ, c v :=
    (tsum_of_norm_bounded hS'.hasSum hb).trans (Summable.tsum_subtype_le c _ hc0 hS)
  have h2 : ∑' v : Fin 2 → ℤ, c v = z.im ^ s.re * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * s.re)) *
      ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(2 * s.re))) := by
    rw [hc, tsum_mul_left, tsum_mul_left]
  rw [← h2]
  calc ‖eisensteinE s z‖ = (1 / 2) * ‖∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s z v‖ := by
        rw [eisensteinE, norm_mul]; norm_num
    _ ≤ 1 * ∑' v : Fin 2 → ℤ, c v := by
        refine mul_le_mul (by norm_num) h1 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem two_mul_line_re (σ t : ℝ) : (2 * ((σ : ℂ) + t * I)).re = 2 * σ := by simp

theorem line_ne {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ((σ : ℂ) + t * I) ∉ ({0, 1 / 2, 1} : Set ℂ) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg Complex.re h; rw [hre, Complex.zero_re] at this; linarith
  · have h2 : ((σ : ℂ) + t * I).re = ((1 : ℂ) / 2).re := congrArg Complex.re h
    rw [hre, Complex.div_ofNat_re, Complex.one_re] at h2; linarith
  · have := congrArg Complex.re h; rw [hre, Complex.one_re] at this; linarith

/-- **`(z, t) ↦ E(z, σ + it)` is continuous on `ℍ × ℝ`** for `σ > 1`. -/
theorem continuous_eisCont_line {σ : ℝ} (hσ : 1 < σ) :
    Continuous fun p : ℍ × ℝ => RH.WaveSystem.eisCont p.1 ((σ : ℂ) + p.2 * I) := by
  have hmap : Continuous fun p : ℍ × ℝ => (p.1, (σ : ℂ) + p.2 * I) := by fun_prop
  have hmem : ∀ p : ℍ × ℝ, (p.1, (σ : ℂ) + p.2 * I) ∈ (univ : Set ℍ) ×ˢ ({0, 1 / 2, 1} : Set ℂ)ᶜ :=
    fun p => Set.mk_mem_prod (mem_univ _) (line_ne hσ p.2)
  have hstar : Continuous fun p : ℍ × ℝ => eisStar p.1 ((σ : ℂ) + p.2 * I) := by
    have h2 := ContinuousOn.comp_continuous (g := fun q : ℍ × ℂ => eisStar q.1 q.2)
      RH.WaveSystem.TrackA.continuousOn_eisStar₂ hmap hmem
    exact h2
  have hΛ : Continuous fun p : ℍ × ℝ => completedRiemannZeta (2 * ((σ : ℂ) + p.2 * I)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hre := two_mul_line_re σ p.2
    have h0 : 2 * ((σ : ℂ) + p.2 * I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [hre, Complex.zero_re] at this; linarith
    have h1 : 2 * ((σ : ℂ) + p.2 * I) ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hre, Complex.one_re] at this; linarith
    exact ((differentiableAt_completedZeta h0 h1).continuousAt).comp (f := fun p : ℍ × ℝ => 2 * ((σ : ℂ) + p.2 * I))
      (by fun_prop)
  have hne : ∀ p : ℍ × ℝ, completedRiemannZeta (2 * ((σ : ℂ) + p.2 * I)) ≠ 0 := fun p =>
    RH.WaveSystem.completedZeta_ne_zero_of_one_le_re (by rw [two_mul_line_re]; linarith)
  unfold RH.WaveSystem.eisCont
  exact hstar.div hΛ hne

end RH.WaveSystem.TrackD1
