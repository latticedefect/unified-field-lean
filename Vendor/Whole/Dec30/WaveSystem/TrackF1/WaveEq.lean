import Vendor.Whole.Dec30.WaveSystem.TrackF1.HalfWave

/-!
# Layer L3, Track F1, module 5: the wave equation `u'' = −(Δ − ¼)u` for dense data

**Tree hits used by name.**
* `WaveSystem/ContinuousSpectrum.lean`: **`eisHalf_lap`** (`eisHalf (QcL P.lap) = (¼ + t²) eisHalf (QcL P)` a.e. on `t > 0`).
* `TrackE1/HalfLine.lean`: `eisHalf`, `L2p`. `TrackE1/Transform.lean`: `Hc`, `QcL`.
* `Vendor/Whole/Dec24/GravityLaw/Evolution/Diagonal.lean`: `hasDerivAt_flow` (the derivative of a diagonal group on its
  generator's domain): the statement shape; here the domain is the dense family `Ψ_P − c_P·1`, on which `t² eisHalf ∈ L²`.
* Module 3: **`hasDerivAt_of_ae`**. Module 4: `cosS`, `sinS`, `cosL`, `sinL`, `cosL_ae`, `sinL_ae`, `cosWave`, `sinWave`,
  `eisHalf_cosWave`, `eisHalf_sinWave`, `norm_cosS_le`.
* Mathlib: `HasDerivAt.sin`, `HasDerivAt.cos`, `hasDerivAt_mul_const`, `HasDerivAt.ofReal_comp`,
  `ContinuousLinearMap.hasFDerivAt`, `HasFDerivAt.comp_hasDerivAt`, `Real.abs_cos_sub_cos_le`, `Real.abs_sin_sub_sin_le`.

**Here.**
* **`Aqc P = (Ψ_{P.lap} − 0) − ¼(Ψ_P − c_P·1)`**, the action of `Δ − ¼` on the dense family, and **`eisHalf_Aqc`**: spectrally
  it is multiplication by `t²`. `memLp_abs_mul`: `|t| eisHalf(Ψ_P − c_P·1) ∈ L²`.
* **`hasDerivAt_cosWave`**: `d/dτ cos(τ√(Δ−¼))(Ψ_P − c_P·1) = −sin(τ√(Δ−¼))/√(Δ−¼) · (Δ − ¼)(Ψ_P − c_P·1)`.
* **`hasDerivAt_sinWave`**: `d/dτ sin(τ√(Δ−¼))/√(Δ−¼) x = cos(τ√(Δ−¼)) x` for every `x ∈ Hc`.
* `continuous_cosWave`, `continuous_sinWave`: both families are strongly continuous.
* For `u(τ) = cosWave τ u₀ + sinWave τ v₀` (`wave P R`), `u₀ = Ψ_P − c_P·1`, `v₀ = Ψ_R − c_R·1`: `wave_zero`, `waveVel_zero`
  (the data), **`hasDerivAt_wave`** (`u′ = waveVel`), **`hasDerivAt_waveVel`** (`u″ = −cosWave τ (A u₀) − sinWave τ (A v₀)`),
  and **`wave_equation`**: `eisHalf(u″(τ)) = −t² eisHalf(u(τ))`, i.e. `u″ = −(Δ − ¼)u` in the spectral variable.

**What is not here.** The conserved energy (module 6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set Filter
open RH.WaveSystem (Profile)
open RH.WaveSystem.TrackE1 (Hc QcL L2p eisHalf)
open scoped Real Topology

/-! ## 1. `Δ − ¼` on the dense family -/

/-- **`(Δ − ¼)(Ψ_P − c_P·1) = Ψ_{P.lap} − ¼(Ψ_P − c_P·1)`** (`Ψ_{P.lap}` has no constant part, `cconst_lap`). -/
def Aqc (P : Profile) : Hc := QcL P.lap - (1 / 4 : ℂ) • QcL P

/-- **Spectrally, `Δ − ¼` is multiplication by `t²`.** -/
theorem eisHalf_Aqc (P : Profile) :
    (eisHalf (Aqc P) : ℝ → ℂ) =ᵐ[μp] fun t => ((t ^ 2 : ℝ) : ℂ) * eisHalf (QcL P) t := by
  rw [Aqc, map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (eisHalf (QcL P.lap)) ((1 / 4 : ℂ) • eisHalf (QcL P)),
    Lp.coeFn_smul (1 / 4 : ℂ) (eisHalf (QcL P)), RH.WaveSystem.eisHalf_lap P] with t h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
  push_cast
  ring

theorem abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]

/-- **`|t| eisHalf(Ψ_P − c_P·1)` is square integrable**: it is at most `|F| + t²|F|`. -/
theorem memLp_abs_mul (P : Profile) : MemLp (fun t => |t| * ‖eisHalf (QcL P) t‖) 2 μp := by
  refine MemLp.of_le ((Lp.memLp (eisHalf (QcL P))).norm.add (Lp.memLp (eisHalf (Aqc P))).norm)
    ((continuous_abs.aestronglyMeasurable).mul (Lp.aestronglyMeasurable (eisHalf (QcL P))).norm) ?_
  filter_upwards [eisHalf_Aqc P] with t ht
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
  rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ht, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  nlinarith [abs_le_one_add_sq t, norm_nonneg (eisHalf (QcL P) t)]

/-! ## 2. Derivatives in `L2p` -/

theorem hasDerivAt_cosL (P : Profile) (τ : ℝ) :
    HasDerivAt (fun s => cosL s (eisHalf (QcL P))) (-(sinL τ (eisHalf (Aqc P)))) τ := by
  refine hasDerivAt_of_ae (g := fun s t => cosS s t * eisHalf (QcL P) t)
    (d := fun t => -(((t * Real.sin (τ * t) : ℝ) : ℂ) * eisHalf (QcL P) t))
    (fun s => cosL_ae s _) ?_ (memLp_abs_mul P) (fun s => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · filter_upwards [Lp.coeFn_neg (sinL τ (eisHalf (Aqc P))), sinL_ae τ (eisHalf (Aqc P)), eisHalf_Aqc P,
      ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3 h4
    have ht : t ≠ 0 := ne_of_gt h4
    rw [h1, Pi.neg_apply, h2, h3, sinS, ← mul_assoc, ← Complex.ofReal_mul]
    congr 3
    field_simp
  · rw [← sub_mul, norm_mul, cosS, cosS, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.cos (s * t) - Real.cos (τ * t)| * ‖eisHalf (QcL P) t‖
        ≤ |s * t - τ * t| * ‖eisHalf (QcL P) t‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (norm_nonneg _)
      _ = |s - τ| * (|t| * ‖eisHalf (QcL P) t‖) := by rw [← sub_mul, abs_mul, mul_assoc]
  · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |t| * |Real.sin (τ * t)| * ‖eisHalf (QcL P) t‖ ≤ |t| * 1 * ‖eisHalf (QcL P) t‖ := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = |t| * ‖eisHalf (QcL P) t‖ := by rw [mul_one]
  · have h1 : HasDerivAt (fun s => Real.cos (s * t)) (-Real.sin (τ * t) * t) τ := (hasDerivAt_mul_const t).cos
    have h2 := (h1.ofReal_comp).mul_const (eisHalf (QcL P) t)
    have h3 : -(((t * Real.sin (τ * t) : ℝ) : ℂ) * eisHalf (QcL P) t) =
        ((-Real.sin (τ * t) * t : ℝ) : ℂ) * eisHalf (QcL P) t := by
      push_cast
      ring
    rw [h3]
    exact h2

theorem hasDerivAt_sinL (F : L2p) (τ : ℝ) : HasDerivAt (fun s => sinL s F) (cosL τ F) τ := by
  refine hasDerivAt_of_ae (g := fun s t => sinS s t * F t) (d := fun t => cosS τ t * F t)
    (fun s => sinL_ae s F) (cosL_ae τ F) (Lp.memLp F).norm (fun s => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_) ?_
  · rw [← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [sinS, sinS, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div]
    rcases eq_or_ne t 0 with ht | ht
    · simp [ht]
    · rw [abs_div, div_le_iff₀ (abs_pos.2 ht)]
      calc |Real.sin (s * t) - Real.sin (τ * t)| ≤ |s * t - τ * t| := Real.abs_sin_sub_sin_le _ _
        _ = |s - τ| * |t| := by rw [← sub_mul, abs_mul]
  · rw [norm_mul]
    calc ‖cosS τ t‖ * ‖F t‖ ≤ 1 * ‖F t‖ := mul_le_mul_of_nonneg_right (norm_cosS_le _ _) (norm_nonneg _)
      _ = ‖F t‖ := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun s => Real.sin (s * t) / t) (Real.cos (τ * t) * t / t) τ :=
      (hasDerivAt_mul_const t).sin.div_const t
    rw [mul_div_assoc, div_self htne, mul_one] at h1
    exact (h1.ofReal_comp).mul_const (F t)

/-! ## 3. Derivatives on `Hc` -/

theorem hasDerivAt_eisHalf_symm {G : ℝ → L2p} {D : L2p} {τ : ℝ} (h : HasDerivAt G D τ) :
    HasDerivAt (fun s => eisHalf.symm (G s)) (eisHalf.symm D) τ :=
  ((eisHalf.symm.toContinuousLinearEquiv : L2p →L[ℂ] Hc).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ h

/-- **`d/dτ cos(τ√(Δ−¼)) u₀ = −sin(τ√(Δ−¼))/√(Δ−¼) · (Δ − ¼) u₀`** for `u₀ = Ψ_P − c_P·1`. -/
theorem hasDerivAt_cosWave (P : Profile) (τ : ℝ) :
    HasDerivAt (fun s => cosWave s (QcL P)) (-(sinWave τ (Aqc P))) τ := by
  have h := hasDerivAt_eisHalf_symm (hasDerivAt_cosL P τ)
  rw [map_neg] at h
  exact h

/-- **`d/dτ sin(τ√(Δ−¼))/√(Δ−¼) x = cos(τ√(Δ−¼)) x`** for every `x ∈ Hc`. -/
theorem hasDerivAt_sinWave (x : Hc) (τ : ℝ) : HasDerivAt (fun s => sinWave s x) (cosWave τ x) τ :=
  hasDerivAt_eisHalf_symm (hasDerivAt_sinL (eisHalf x) τ)

theorem continuous_sinWave (x : Hc) : Continuous fun s => sinWave s x :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_sinWave x τ).continuousAt

theorem continuous_cosWave (x : Hc) : Continuous fun s => cosWave s x := by
  have e : (fun s => cosWave s x) = fun s => (1 / 2 : ℂ) • (halfWave s x + halfWave (-s) x) :=
    funext fun s => cosWave_eq s x
  rw [e]
  exact ((continuous_halfWave x).add ((continuous_halfWave x).comp continuous_neg)).const_smul (1 / 2 : ℂ)

/-! ## 4. The wave equation -/

/-- **The wave** with data `u(0) = Ψ_P − c_P·1`, `u′(0) = Ψ_R − c_R·1`. -/
def wave (P R : Profile) (τ : ℝ) : Hc := cosWave τ (QcL P) + sinWave τ (QcL R)

/-- Its velocity. -/
def waveVel (P R : Profile) (τ : ℝ) : Hc := -(sinWave τ (Aqc P)) + cosWave τ (QcL R)

/-- Its acceleration. -/
def waveAcc (P R : Profile) (τ : ℝ) : Hc := -(cosWave τ (Aqc P)) - sinWave τ (Aqc R)

theorem cosWave_zero (x : Hc) : cosWave 0 x = x := by
  apply eisHalf.injective
  rw [eisHalf_cosWave]
  refine Lp.ext ?_
  filter_upwards [cosL_ae 0 (eisHalf x)] with t h1
  rw [h1, cosS, zero_mul, Real.cos_zero, Complex.ofReal_one, one_mul]

theorem sinWave_zero (x : Hc) : sinWave 0 x = 0 := by
  apply eisHalf.injective
  rw [eisHalf_sinWave, map_zero]
  refine Lp.ext ?_
  filter_upwards [sinL_ae 0 (eisHalf x), Lp.coeFn_zero ℂ 2 μp] with t h1 h2
  rw [h1, h2, sinS, zero_mul, Real.sin_zero, zero_div, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

theorem wave_zero (P R : Profile) : wave P R 0 = QcL P := by
  rw [wave, cosWave_zero, sinWave_zero, add_zero]

theorem waveVel_zero (P R : Profile) : waveVel P R 0 = QcL R := by
  rw [waveVel, cosWave_zero, sinWave_zero, neg_zero, zero_add]

/-- **`u′(τ) = −sinWave τ (A u₀) + cosWave τ v₀`.** -/
theorem hasDerivAt_wave (P R : Profile) (τ : ℝ) : HasDerivAt (wave P R) (waveVel P R τ) τ :=
  (hasDerivAt_cosWave P τ).add (hasDerivAt_sinWave (QcL R) τ)

/-- **`u″(τ) = −cosWave τ (A u₀) − sinWave τ (A v₀)`.** -/
theorem hasDerivAt_waveVel (P R : Profile) (τ : ℝ) : HasDerivAt (waveVel P R) (waveAcc P R τ) τ := by
  have h := (hasDerivAt_sinWave (Aqc P) τ).neg.add (hasDerivAt_cosWave R τ)
  rw [waveAcc, sub_eq_add_neg]
  exact h

/-- **The wave equation `u″ = −(Δ − ¼)u`, spectrally**: `eisHalf(u″(τ))(t) = −t² eisHalf(u(τ))(t)` for a.e. `t > 0`. -/
theorem wave_equation (P R : Profile) (τ : ℝ) :
    (eisHalf (waveAcc P R τ) : ℝ → ℂ) =ᵐ[μp] fun t => -((t ^ 2 : ℝ) : ℂ) * eisHalf (wave P R τ) t := by
  rw [waveAcc, wave, map_sub, map_neg, map_add, eisHalf_cosWave, eisHalf_sinWave, eisHalf_cosWave, eisHalf_sinWave]
  filter_upwards [Lp.coeFn_sub (-(cosL τ (eisHalf (Aqc P)))) (sinL τ (eisHalf (Aqc R))),
    Lp.coeFn_neg (cosL τ (eisHalf (Aqc P))), Lp.coeFn_add (cosL τ (eisHalf (QcL P))) (sinL τ (eisHalf (QcL R))),
    cosL_ae τ (eisHalf (Aqc P)), sinL_ae τ (eisHalf (Aqc R)), cosL_ae τ (eisHalf (QcL P)),
    sinL_ae τ (eisHalf (QcL R)), eisHalf_Aqc P, eisHalf_Aqc R] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h4, h5, h8, h9, h3, Pi.add_apply, h6, h7]
  ring

end RH.WaveSystem.TrackF1
