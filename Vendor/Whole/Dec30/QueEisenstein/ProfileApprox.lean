import Vendor.Whole.Dec25.LimitsAreArea.AfterSymSq

/-!
# `ProfileApprox`: smooth profiles squeeze every test profile

`ProfileApprox` (`Vendor/Whole/Dec25/LimitsAreArea/AfterSymSq.lean`) is the wave-free input of `eisCoeff_of_smooth`: every
test profile `h` (continuous, `h ≥ 0`, compact support in `(0, ∞)`) lies between two smooth test profiles `g₁ ≤ h ≤ g₂`
whose means `∫₀^∞ y⁻² g dy` differ by at most `ε`. It was a named Prop; here it is a theorem.

**Hits used by name.**
* `ProfileApprox`, `SmoothProfile`, `profMean`, `profMean_ne_top` (`Vendor/Whole/Dec25/LimitsAreArea/AfterSymSq.lean`);
  `TestProfile` (`Vendor/Whole/Dec25/LimitsAreArea/EisensteinPart.lean`).
* Mathlib: `ContDiffBump.dist_normed_convolution_le` (a mollification moves a function by at most its oscillation on the
  bump's support), `HasCompactSupport.contDiff_convolution_left`, `ContDiffBump.normed`, `nonneg_normed`,
  `HasCompactSupport.uniformContinuous_of_continuous`, `abs_max_sub_max_le_abs`, `lintegral_indicator_const`.

**New.**
* `moll φ u`: `u` mollified by the normalised bump `φ`; `moll_dist`, `moll_smooth`, `moll_nonneg`, `moll_eq_zero`
  (a mollified function vanishes `φ.rOut` away from where `u` vanishes).
* `exists_Icc_of_testProfile`: a test profile vanishes off some `[a, b]`, `a > 0`.
* **`profileApprox : ProfileApprox`**. With `δ` a modulus of uniform continuity of `h` for `η/2`:
  `g₁ = moll φ (h − η)⁺` (below `h`: where `h < η/2` the whole `δ`-ball has `(h − η)⁺ = 0`; elsewhere the mollification adds at
  most `η/2` to `(h − η)⁺ ≤ h − η/2`), and `g₂ = moll φ h + η χ`, `χ` a smooth bump equal to `1` on `[a − δ, b + δ]`. Then
  `g₂ − g₁ ≤ 3η` on `[a/4, b + a]` and both vanish outside it, so the means differ by at most `(16/a²)·3η·(b + a) = ε`.

**What it teaches.** In number theory: the Eisenstein part need only be proved for smooth profiles, whose Mellin transforms
`ĥ(w)` decay faster than any power on vertical lines; that decay is what lets the line be moved to `Re w = ½` in `MellinShift`.
In physics: the coarse-grained density of the billiard's states near the cusp is tested by smooth height windows without loss;
the sharp windows are squeezed between smooth ones with the same mean up to `ε`.

**What is not here.** Nothing: the Prop is closed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Metric RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology ContDiff

/-- `u` mollified by the normalised bump `φ`. -/
def moll (φ : ContDiffBump (0 : ℝ)) (u : ℝ → ℝ) : ℝ → ℝ :=
  convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem moll_dist (φ : ContDiffBump (0 : ℝ)) {u : ℝ → ℝ} (hu : Continuous u) {y η : ℝ}
    (h : ∀ x ∈ ball y φ.rOut, dist (u x) (u y) ≤ η) : dist (moll φ u y) (u y) ≤ η :=
  φ.dist_normed_convolution_le hu.aestronglyMeasurable h

theorem moll_smooth (φ : ContDiffBump (0 : ℝ)) {u : ℝ → ℝ} (hu : Continuous u) : ContDiff ℝ ∞ (moll φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable

theorem moll_nonneg (φ : ContDiffBump (0 : ℝ)) {u : ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (y : ℝ) : 0 ≤ moll φ u y := by
  rw [moll, convolution_def]
  refine integral_nonneg fun t => ?_
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact mul_nonneg (φ.nonneg_normed t) (hu _)

/-- A mollified function vanishes `φ.rOut` away from where the function vanishes. -/
theorem moll_eq_zero (φ : ContDiffBump (0 : ℝ)) {u : ℝ → ℝ} (hu : Continuous u) {c d : ℝ}
    (hz : ∀ y, y ∉ Icc c d → u y = 0) {y : ℝ} (hy : y ∉ Icc (c - φ.rOut) (d + φ.rOut)) : moll φ u y = 0 := by
  have hr := φ.rOut_pos
  have hy0 : u y = 0 := hz y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have h := moll_dist φ hu (y := y) (η := 0) fun x hx => by
    have hx0 : u x = 0 := by
      apply hz x
      intro hxI
      apply hy
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    rw [hx0, hy0, dist_self]
  rw [hy0] at h
  exact dist_le_zero.1 h

/-- A test profile vanishes off some `[a, b]` with `a > 0`. -/
theorem exists_Icc_of_testProfile {h : ℝ → ℝ} (hh : TestProfile h) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ y, y ∉ Icc a b → h y = 0 := by
  rcases (tsupport h).eq_empty_or_nonempty with he | hne
  · refine ⟨1, 1, one_pos, le_rfl, fun y _ => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by rw [he]; exact notMem_empty y)
  · have hK : IsCompact (tsupport h) := hh.compact
    refine ⟨sInf (tsupport h), sSup (tsupport h), hh.pos (hK.sInf_mem hne),
      csInf_le_csSup hne hK.bddBelow hK.bddAbove, fun y hy => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    exact hy ⟨csInf_le hK.bddBelow hy', le_csSup hK.bddAbove hy'⟩

/-- A continuous `g ≥ 0` vanishing off `[c, d]`, `c > 0`, is a test profile. -/
theorem testProfile_of {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ y, 0 ≤ g y) {c d : ℝ} (hc0 : 0 < c)
    (hz : ∀ y, y ∉ Icc c d → g y = 0) : TestProfile g :=
  ⟨hc, h0, HasCompactSupport.intro isCompact_Icc hz,
    (closure_minimal (Function.support_subset_iff'.2 hz) isClosed_Icc).trans fun _ hy => lt_of_lt_of_le hc0 hy.1⟩

/-- **Smooth profiles squeeze every test profile**: the named Prop `ProfileApprox`, proved. -/
theorem profileApprox : ProfileApprox := by
  intro h hh ε hε
  obtain ⟨a, b, ha, hab, hz⟩ := exists_Icc_of_testProfile hh
  set η : ℝ := ε * a ^ 2 / (48 * (b + a)) with hηdef
  have hba : 0 < b + a := by linarith
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuous_iff.1
    (hh.compact.uniformContinuous_of_continuous hh.cont) (η / 2) (half_pos hη)
  set δ : ℝ := min δ₀ (a / 2) with hδdef
  have hδ0 : 0 < δ := lt_min hδ₀ (half_pos ha)
  have hδa : δ ≤ a / 2 := min_le_right _ _
  have hδc : ∀ x y : ℝ, dist x y < δ → dist (h x) (h y) < η / 2 := fun x y hxy =>
    hδ (lt_of_lt_of_le hxy (min_le_left _ _))
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  have hφ : φ.rOut = δ := rfl
  let χ : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 + δ, (b - a) / 2 + δ + a / 4, by linarith, by linarith⟩
  have hχi : χ.rIn = (b - a) / 2 + δ := rfl
  have hχo : χ.rOut = (b - a) / 2 + δ + a / 4 := rfl
  set u₁ : ℝ → ℝ := fun y => max (h y - η) 0 with hu₁
  have hu₁c : Continuous u₁ := (hh.cont.sub continuous_const).max continuous_const
  have hu₁0 : ∀ y, 0 ≤ u₁ y := fun y => le_max_right _ _
  have hu₁z : ∀ y, y ∉ Icc a b → u₁ y = 0 := fun y hy => by
    simp only [hu₁, hz y hy]
    exact max_eq_right (by linarith)
  set g₁ : ℝ → ℝ := moll φ u₁ with hg₁
  set g₂ : ℝ → ℝ := fun y => moll φ h y + η * χ y with hg₂
  -- where they vanish
  have hout : ∀ y, y ∉ Icc (a / 4) (b + a) → y ∉ Icc (a - φ.rOut) (b + φ.rOut) := fun y hy hy' =>
    hy ⟨by rw [hφ] at hy'; linarith [hy'.1], by rw [hφ] at hy'; linarith [hy'.2]⟩
  have hz₁ : ∀ y, y ∉ Icc (a / 4) (b + a) → g₁ y = 0 := fun y hy => moll_eq_zero φ hu₁c hu₁z (hout y hy)
  have hz₂ : ∀ y, y ∉ Icc (a / 4) (b + a) → g₂ y = 0 := by
    intro y hy
    have h1 : moll φ h y = 0 := moll_eq_zero φ hh.cont hz (hout y hy)
    have h2 : χ y = 0 := by
      rw [← Function.notMem_support, χ.support_eq]
      intro hb
      rw [mem_ball, Real.dist_eq, abs_lt, hχo] at hb
      exact hy ⟨by linarith [hb.1], by linarith [hb.2]⟩
    simp only [hg₂, h1, h2, mul_zero, add_zero]
  -- the smooth test profiles
  have hs₁ : SmoothProfile g₁ :=
    ⟨testProfile_of (moll_smooth φ hu₁c).continuous (moll_nonneg φ hu₁0) (by linarith) hz₁, moll_smooth φ hu₁c⟩
  have hsm₂ : ContDiff ℝ ∞ g₂ := (moll_smooth φ hh.cont).add (contDiff_const.mul χ.contDiff)
  have hs₂ : SmoothProfile g₂ :=
    ⟨testProfile_of hsm₂.continuous (fun y => add_nonneg (moll_nonneg φ hh.nonneg y) (mul_nonneg hη.le χ.nonneg))
      (by linarith) hz₂, hsm₂⟩
  -- the two mollifications move by at most `η/2`
  have hmh : ∀ y, |moll φ h y - h y| ≤ η / 2 := fun y => by
    rw [← Real.dist_eq]
    exact moll_dist φ hh.cont fun x hx => (hδc x y (by rwa [hφ] at hx)).le
  have hmu : ∀ y, |g₁ y - u₁ y| ≤ η / 2 := fun y => by
    rw [← Real.dist_eq]
    refine moll_dist φ hu₁c fun x hx => ?_
    have hxy := hδc x y (by rwa [hφ] at hx)
    rw [Real.dist_eq] at hxy ⊢
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show h x - η - (h y - η) = h x - h y by ring]
    exact hxy.le
  -- `g₁ ≤ h`
  have hlow : ∀ y, g₁ y ≤ h y := by
    intro y
    by_cases hy : h y < η / 2
    · have e2 : u₁ y = 0 := max_eq_right (by linarith)
      have h0 : ∀ x ∈ ball y φ.rOut, dist (u₁ x) (u₁ y) ≤ 0 := fun x hx => by
        have hxy := hδc x y (by rwa [hφ] at hx)
        rw [Real.dist_eq, abs_lt] at hxy
        have e1 : u₁ x = 0 := max_eq_right (by linarith)
        rw [e1, e2, dist_self]
      have h3 := moll_dist φ hu₁c h0
      rw [e2] at h3
      rw [hg₁, dist_le_zero.1 h3]
      exact hh.nonneg y
    · push Not at hy
      have hm : u₁ y + η / 2 ≤ h y := by
        simp only [hu₁]
        rcases le_total (h y - η) 0 with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      linarith [(abs_le.1 (hmu y)).2]
  -- `h ≤ g₂`
  have hup : ∀ y, h y ≤ g₂ y := by
    intro y
    by_cases hy : y ∈ Icc a b
    · have hχ : χ y = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le, hχi]
        constructor <;> linarith [hy.1, hy.2])
      simp only [hg₂, hχ, mul_one]
      linarith [(abs_le.1 (hmh y)).1]
    · rw [hz y hy]
      exact add_nonneg (moll_nonneg φ hh.nonneg y) (mul_nonneg hη.le χ.nonneg)
  -- the gap is at most `3η`
  have hgap : ∀ y, g₂ y ≤ g₁ y + 3 * η := by
    intro y
    have h1 := (abs_le.1 (hmh y)).2
    have h2 := (abs_le.1 (hmu y)).1
    have h3 : h y - η ≤ u₁ y := le_max_left _ _
    have h4 : η * χ y ≤ η := mul_le_of_le_one_right hη.le χ.le_one
    simp only [hg₂]
    linarith
  -- the means
  set K : ℝ := 16 / a ^ 2 * (3 * η) with hK
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₂ y) ≤
      ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₁ y) +
        (Icc (a / 4) (b + a)).indicator (fun _ => ENNReal.ofReal K) y := by
    intro y hy0
    by_cases hy : y ∈ Icc (a / 4) (b + a)
    · rw [indicator_of_mem hy]
      have hyp : 0 < y := hy0
      have hya : a / 4 ≤ y := hy.1
      have hinv : (y ^ 2)⁻¹ ≤ 16 / a ^ 2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
        nlinarith
      calc ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₂ y)
          ≤ ENNReal.ofReal (y ^ 2)⁻¹ * (ENNReal.ofReal (g₁ y) + ENNReal.ofReal (3 * η)) := by
            gcongr
            rw [← ENNReal.ofReal_add (hs₁.test.nonneg y) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hgap y)
        _ = ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₁ y) +
              ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (3 * η) := mul_add _ _ _
        _ ≤ ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₁ y) + ENNReal.ofReal K := by
            have hk : ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (3 * η) ≤ ENNReal.ofReal K := by
              rw [hK, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 16 / a ^ 2 by positivity)]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hinv) _
            exact add_le_add le_rfl hk
    · rw [hz₂ y hy, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
  have hle : profMean g₂ ≤ profMean g₁ + ENNReal.ofReal ε := by
    calc profMean g₂ ≤ ∫⁻ y in Ioi (0 : ℝ), (ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (g₁ y) +
          (Icc (a / 4) (b + a)).indicator (fun _ => ENNReal.ofReal K) y) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = profMean g₁ + ∫⁻ y in Ioi (0 : ℝ), (Icc (a / 4) (b + a)).indicator (fun _ => ENNReal.ofReal K) y :=
          lintegral_add_right _ (measurable_const.indicator measurableSet_Icc)
      _ ≤ profMean g₁ + ∫⁻ y, (Icc (a / 4) (b + a)).indicator (fun _ => ENNReal.ofReal K) y := by
          gcongr
          exact Measure.restrict_le_self
      _ = profMean g₁ + ENNReal.ofReal K * ENNReal.ofReal (b + a - a / 4) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      _ ≤ profMean g₁ + ENNReal.ofReal ε := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e : K * (b + a) = ε := by
            rw [hK, hηdef]
            field_simp
            ring
          have hK0 : 0 ≤ K := by positivity
          nlinarith
  refine ⟨g₁, g₂, hs₁, hs₂, hlow, hup, ?_⟩
  have hfin := profMean_ne_top hs₁.test
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
  linarith

end RH.QueEisenstein
