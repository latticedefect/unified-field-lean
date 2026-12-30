import Vendor.Whole.Dec30.WaveSystem.TrackA.JointContinuity
import Vendor.Whole.Dec30.WaveSystem.TrackC1.Continued

/-!
# Layer 1 at the centre `s = ½`: `E*` is jointly continuous there, and `ΔE*(·, ½) = ¼ E*(·, ½)`

Wave system (`dag/plans/2026-12-30_wave_system.md`), the one point layer 1 left open.

**Tree hits used by name.**
* Track A (`RH.WaveSystem.TrackA`): `eisStar_split` (`E* = Λ_ct/2 + Λ_r/2`), `ctPair`, `ctPair_Λ_eq` (`Λ_ct/2` is the two waves
  `ctWaves y s = Λ(2s) y^s + Λ(2s − 1) y^{1−s}` off `0, ½, 1`), `continuous_rPair_Λ₂` (`Λ_r` jointly continuous on `ℍ × ℂ`),
  `integral_eisStar` (`∫₀¹ E*(x + iy, s) dx = Λ_ct(y, s)/2`), `pt`, `pt_im`. Its `continuousOn_eisStar₂` stops at `s = ½`.
* Track C1 (`RH.WaveSystem.TrackC1`): `lap1_eisCont_of_cont`, `lap1_eisStar_of`, `contDiffOn_eisStar_of` (from joint continuity
  of `E*` on `ℍ × U` to the eigen-equation on `U`), `isPreconnected_compl_zero_one`.
* Mathlib: `completedRiemannZeta_eq` (`Λ = Λ₀ − 1/u − 1/(1 − u)`), `differentiable_completedZeta₀`,
  `completedRiemannZeta₀_one_sub`, `WeakFEPair.differentiableAt_Λ`, `integral_exp_mul_complex`,
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `NormedField.nhdsNE_neBot`.

**Here.** Each wave has a pole at `½` (`Λ(2s)` at `2s = 1`, `Λ(2s − 1)` at `2s − 1 = 0`); written with `Λ₀` the two poles combine
into `(y^{1−s} − y^s)/(1 − 2s) = y^s ∫₀¹ log y · e^{τ(1−2s) log y} dτ`, continuous in `(y, s)` through `s = ½`:
* `ctFill y s = Λ₀(2s) y^s + Λ₀(2s − 1) y^{1−s} − y^s/(2s) − y^{1−s}/(2 − 2s) + y^s gapFn(1 − 2s, log y)`, **`ctFill_eq`**: it is
  `ctWaves` off `0, ½, 1`; **`continuousAt_ctFill₂`**: it is jointly continuous off `s = 0, 1`;
* **`ctPair_eq_ctFill`**: `Λ_ct(y, s)/2 = ctFill y s` for every `s ≠ 0, 1`, `½` included (both are continuous at `½`);
* **`continuousOn_eisStar_all`**: `(z, s) ↦ E*(z, s)` is continuous on `ℍ × (ℂ \ {0, 1})`;
* **`lap1_eisStar_all`**, **`lap1_eisCont_all`**, `contDiffOn_eisStar_all`: `ΔE*(·, s) = s(1 − s) E*(·, s)` and the same for the
  continued series, at every `s ≠ 0, 1`;
* **`lap1_eisStar_half`**: `ΔE*(·, ½) = ¼ E*(·, ½)`; **`integral_eisStar_half`**: its constant term is
  `√y (log y + 2Λ₀(1) − 2)`.

**What it teaches.** At the centre of the critical strip the incoming and outgoing waves `y^s`, `y^{1−s}` coincide, and the
Eisenstein series does not vanish into the coincidence: `E*(·, ½)` is a Laplace eigenfunction at `¼`, the bottom of the continuous
spectrum, whose constant term is the degenerate wave `√y log y` (plus `√y`), the resonance of the two exponents. The two poles of
`Λ` at `½` are one pole seen twice; their cancellation is the derivative `d/ds y^s` at the coincidence.

**What is not here.** `eisCont z ½` itself: Lean's `Λ(1)` is not the (infinite) value of `Λ` at its pole, so `eisCont z ½` is a
multiple of `E*(z, ½)`; the eigen-equation holds for it by linearity (`lap1_eisCont_all`), but its normalisation means nothing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex Filter Topology Set RH.Paths.Scattering RH.WaveSystem.TrackA
open UpperHalfPlane hiding I

/-! ## 1. The difference quotient `(e^{wL} − 1)/w`, continuous through `w = 0` -/

/-- `gapFn w L = ∫₀¹ L e^{τ w L} dτ`: `(e^{wL} − 1)/w` for `w ≠ 0`, and `L` at `w = 0`. -/
def gapFn (w : ℂ) (L : ℝ) : ℂ := ∫ τ in (0 : ℝ)..1, (L : ℂ) * cexp (w * L * τ)

theorem continuous_gapFn : Continuous fun q : ℂ × ℝ => gapFn q.1 q.2 := by
  have h : Continuous (Function.uncurry fun (q : ℂ × ℝ) (τ : ℝ) => (q.2 : ℂ) * cexp (q.1 * q.2 * τ)) := by
    unfold Function.uncurry
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

theorem gapFn_eq {w : ℂ} (hw : w ≠ 0) (L : ℝ) : gapFn w L = (cexp (w * L) - 1) / w := by
  unfold gapFn
  by_cases hL : (L : ℂ) = 0
  · simp [hL]
  · have hc : w * L ≠ 0 := mul_ne_zero hw hL
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    field_simp

theorem gapFn_zero (L : ℝ) : gapFn 0 L = L := by
  simp [gapFn]

/-! ## 2. The two waves with their poles combined -/

/-- **The constant term of `E*` with the poles at `½` combined**. -/
def ctFill (y : ℝ) (s : ℂ) : ℂ :=
  completedRiemannZeta₀ (2 * s) * (y : ℂ) ^ s + completedRiemannZeta₀ (2 * s - 1) * (y : ℂ) ^ (1 - s)
    - (y : ℂ) ^ s / (2 * s) - (y : ℂ) ^ (1 - s) / (2 - 2 * s) + (y : ℂ) ^ s * gapFn (1 - 2 * s) (Real.log y)

/-- `y^{1−s} = y^s e^{(1−2s) log y}` for `y > 0`. -/
theorem cpow_one_sub_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ (1 - s) = (y : ℂ) ^ s * cexp ((1 - 2 * s) * Real.log y) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Complex.cpow_def_of_ne_zero hy0, Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_add,
    ← Complex.ofReal_log hy.le]
  ring_nf

/-- **Off `0, ½, 1` the combined form is the two waves.** -/
theorem ctFill_eq {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    ctFill y s = ctWaves y s := by
  have h2s : (2 * s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h0
  have h12' : (1 - 2 * s : ℂ) ≠ 0 := fun h => h12 (by linear_combination -h / 2)
  have h21 : (2 * s - 1 : ℂ) ≠ 0 := fun h => h12 (by linear_combination h / 2)
  have h22 : (2 - 2 * s : ℂ) ≠ 0 := fun h => h1 (by linear_combination -h / 2)
  have h1m : (1 - (2 * s - 1) : ℂ) ≠ 0 := by
    have : (1 - (2 * s - 1) : ℂ) = 2 - 2 * s := by ring
    rw [this]; exact h22
  have key : (y : ℂ) ^ s * gapFn (1 - 2 * s) (Real.log y) = ((y : ℂ) ^ (1 - s) - (y : ℂ) ^ s) / (1 - 2 * s) := by
    rw [gapFn_eq h12', cpow_one_sub_eq hy]
    ring
  unfold ctFill ctWaves
  rw [key, completedRiemannZeta_eq (2 * s), completedRiemannZeta_eq (2 * s - 1)]
  field_simp
  ring

/-- **The combined form is jointly continuous off `s = 0, 1`.** -/
theorem continuousAt_ctFill₂ {q : ℍ × ℂ} (h0 : q.2 ≠ 0) (h1 : q.2 ≠ 1) :
    ContinuousAt (fun w : ℍ × ℂ => ctFill w.1.im w.2) q := by
  have him : Continuous fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_fst)
  have hslit : ((q.1.im : ℝ) : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 q.1.im_pos
  have hc : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ w.2) q :=
    him.continuousAt.cpow continuous_snd.continuousAt hslit
  have hd : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ (1 - w.2)) q :=
    him.continuousAt.cpow (continuous_const.sub continuous_snd).continuousAt hslit
  have ha : Continuous fun w : ℍ × ℂ => completedRiemannZeta₀ (2 * w.2) :=
    differentiable_completedZeta₀.continuous.comp (by fun_prop)
  have hb : Continuous fun w : ℍ × ℂ => completedRiemannZeta₀ (2 * w.2 - 1) :=
    differentiable_completedZeta₀.continuous.comp (by fun_prop)
  have hden1 : (2 * q.2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero h0
  have hden2 : (2 - 2 * q.2 : ℂ) ≠ 0 := fun h => h1 (by linear_combination -h / 2)
  have hlog : ContinuousAt (fun w : ℍ × ℂ => Real.log w.1.im) q :=
    (Real.continuousAt_log q.1.im_pos.ne').comp (f := fun w : ℍ × ℂ => w.1.im)
      (UpperHalfPlane.continuous_im.comp continuous_fst).continuousAt
  have hg : ContinuousAt (fun w : ℍ × ℂ => gapFn (1 - 2 * w.2) (Real.log w.1.im)) q :=
    continuous_gapFn.continuousAt.comp (((continuous_const.sub (continuous_const.mul continuous_snd)).continuousAt).prodMk hlog)
  have e1 : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ w.2 / (2 * w.2)) q :=
    hc.div (continuous_const.mul continuous_snd).continuousAt hden1
  have e2 : ContinuousAt (fun w : ℍ × ℂ => ((w.1.im : ℝ) : ℂ) ^ (1 - w.2) / (2 - 2 * w.2)) q :=
    hd.div (continuous_const.sub (continuous_const.mul continuous_snd)).continuousAt hden2
  exact ((((ha.continuousAt.mul hc).add (hb.continuousAt.mul hd)).sub e1).sub e2).add (hc.mul hg)

/-- At a fixed height the combined form is continuous in `s` off `0, 1`. -/
theorem continuousAt_ctFill {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ContinuousAt (ctFill y) s := by
  have h := continuousAt_ctFill₂ (q := (pt hy 0, s)) h0 h1
  have hf : ContinuousAt (fun w : ℂ => ((pt hy 0, w) : ℍ × ℂ)) s := (continuous_const.prodMk continuous_id).continuousAt
  have hc := ContinuousAt.comp (g := fun w : ℍ × ℂ => ctFill w.1.im w.2) (f := fun w : ℂ => ((pt hy 0, w) : ℍ × ℂ)) h hf
  have e : ((fun w : ℍ × ℂ => ctFill w.1.im w.2) ∘ fun w : ℂ => ((pt hy 0, w) : ℍ × ℂ)) = ctFill y :=
    funext fun w => by simp only [Function.comp, pt_im]
  rwa [e] at hc

/-! ## 3. The constant-term transform equals the combined form, `½` included -/

/-- **`Λ_ct(y, s)/2 = ctFill y s` for every `s ≠ 0, 1`**: off `½` by `ctPair_Λ_eq`, at `½` by continuity of both sides. -/
theorem ctPair_eq_ctFill {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : (ctPair hy).Λ s / 2 = ctFill y s := by
  by_cases h12 : s = 1 / 2
  · subst h12
    have hf : ContinuousAt (fun w => (ctPair hy).Λ w / 2) (1 / 2) :=
      ((ctPair hy).differentiableAt_Λ (Or.inl (by norm_num)) (Or.inl (by simp [ctPair]))).continuousAt.div_const 2
    have hg := continuousAt_ctFill hy (s := 1 / 2) (by norm_num) (by norm_num)
    have hev : (fun w => (ctPair hy).Λ w / 2) =ᶠ[𝓝[≠] (1 / 2 : ℂ)] ctFill y := by
      have hn0 : ∀ᶠ w in 𝓝 (1 / 2 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
      have hn1 : ∀ᶠ w in 𝓝 (1 / 2 : ℂ), w ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hn0, nhdsWithin_le_nhds hn1, self_mem_nhdsWithin] with w hw0 hw1 hw12
      rw [ctPair_Λ_eq hy hw0 hw12 hw1, ctFill_eq hy hw0 hw12 hw1]
    exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hg.tendsto.mono_left nhdsWithin_le_nhds)
  · rw [ctPair_Λ_eq hy h0 h12 h1, ctFill_eq hy h0 h12 h1]

theorem eisStar_eq_fill (z : ℍ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    eisStar z s = ctFill z.im s + (rPair z).Λ s / 2 := by
  rw [eisStar_split, ctPair_eq_ctFill z.im_pos h0 h1]

/-! ## 4. Joint continuity of `E*` on `ℍ × (ℂ \ {0, 1})` and the eigen-equation at every `s ≠ 0, 1` -/

/-- **`(z, s) ↦ E*(z, s)` is continuous on `ℍ × (ℂ \ {0, 1})`**, the centre `s = ½` included. -/
theorem continuousOn_eisStar_all :
    ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ) := by
  have hfill : ContinuousOn (fun q : ℍ × ℂ => ctFill q.1.im q.2) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ) := by
    intro q hq
    have h0 : q.2 ≠ 0 := fun h => hq.2 (by simp [h])
    have h1 : q.2 ≠ 1 := fun h => hq.2 (by simp [h])
    exact (continuousAt_ctFill₂ h0 h1).continuousWithinAt
  refine (hfill.add (continuous_rPair_Λ₂.div_const 2).continuousOn).congr fun q hq => ?_
  have h0 : q.2 ≠ 0 := fun h => hq.2 (by simp [h])
  have h1 : q.2 ≠ 1 := fun h => hq.2 (by simp [h])
  exact eisStar_eq_fill q.1 h0 h1

/-- **`ΔE*(·, s) = s(1 − s) E*(·, s)` at every `s ≠ 0, 1`.** -/
theorem lap1_eisStar_all {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (z : ℍ) :
    RH.GravityLaw.ManyPoints.lap1 (fun w => eisStar w s) z = s * (1 - s) * eisStar z s :=
  RH.WaveSystem.TrackC1.lap1_eisStar_of ((Set.toFinite _).isClosed.isOpen_compl)
    RH.WaveSystem.TrackC1.isPreconnected_compl_zero_one (fun w hw => by simpa [not_or] using hw) (s₀ := 2)
    (by norm_num) (by norm_num) continuousOn_eisStar_all (by simp [h0, h1]) z

/-- **The continued series at every `s ≠ 0, 1`**: `ΔE(·, s) = s(1 − s) E(·, s)`. -/
theorem lap1_eisCont_all {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (z : ℍ) :
    RH.GravityLaw.ManyPoints.lap1 (fun w => eisCont w s) z = s * (1 - s) * eisCont z s :=
  RH.WaveSystem.TrackC1.lap1_eisCont_of_cont continuousOn_eisStar_all h0 h1 z

/-- `E*(·, s)` is smooth on the half plane at every `s ≠ 0, 1`. -/
theorem contDiffOn_eisStar_all {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (n : ℕ) :
    ContDiffOn ℝ n (fun w : ℂ => eisStar (ofComplex w) s) RH.BilliardBound.upper :=
  RH.WaveSystem.TrackC1.contDiffOn_eisStar_of ((Set.toFinite _).isClosed.isOpen_compl)
    RH.WaveSystem.TrackC1.isPreconnected_compl_zero_one (fun w hw => by simpa [not_or] using hw) (s₀ := 2)
    (by norm_num) (by norm_num) continuousOn_eisStar_all (by simp [h0, h1]) n

/-- **At the centre: `ΔE*(·, ½) = ¼ E*(·, ½)`**, an eigenfunction at the bottom of the continuous spectrum. -/
theorem lap1_eisStar_half (z : ℍ) :
    RH.GravityLaw.ManyPoints.lap1 (fun w => eisStar w (1 / 2)) z = (1 / 4) * eisStar z (1 / 2) := by
  rw [lap1_eisStar_all (by norm_num) (by norm_num) z]
  norm_num

/-- **The constant term at the centre**: `∫₀¹ E*(x + iy, ½) dx = √y (log y + 2Λ₀(1) − 2)`. -/
theorem integral_eisStar_half {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, eisStar (pt hy x) (1 / 2) =
      (y : ℂ) ^ (1 / 2 : ℂ) * (Real.log y + 2 * completedRiemannZeta₀ 1 - 2) := by
  rw [integral_eisStar hy, ctPair_eq_ctFill hy (by norm_num) (by norm_num), ctFill]
  have e0 : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
    simpa using completedRiemannZeta₀_one_sub 1
  have e1 : (1 - 2 * (1 / 2 : ℂ)) = 0 := by ring
  have e2 : (1 - (1 / 2 : ℂ)) = 1 / 2 := by ring
  rw [e1, e2, gapFn_zero]
  norm_num
  rw [e0]
  ring

end RH.WaveSystem
