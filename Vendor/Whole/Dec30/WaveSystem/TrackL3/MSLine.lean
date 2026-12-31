import Vendor.Whole.Dec30.WaveSystem.TrackL3.Uniform
import Theorems.Thm_RH_Paths_Scattering_phi_conj

/-!
# Track L3, module 2: Maass–Selberg on the critical line

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here.** `TrackC2.ms_abstract`, `TrackC2.wr_ctE`, `TrackC2.dens`, `TrackC2.integrableOn_dens`,
`TrackC2.integrableOn_inv_sq`, `TrackC2.truncC`, `TrackC2.truncC_pt`, `TrackC2.memLp_truncC`;
`RH.EisensteinRung.msKernel_diag_vendored`, `phi_differentiableAt_line_vendored`, `normSq_phi_line_vendored` (the proof of
`ms_line_nonneg_vendored` is followed for the limit of the kernel, here kept as an equality);
`RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re`; `RH.Paths.Scattering.phi_conj`;
`RH.BilliardBound.inner_eq`; `RH.GravityLaw.WaveBasis.integral_tile`; `RH.WaveSystem.continuousOn_eisStar_all`;
module 1: `uniform_lamT`, `wave_half_le`, `fv_Es`, `completedZeta_two_mul_ne_zero`.

**Here.** Fix a height `a ≥ 1` and `t ≠ 0`.
* `integral_dens_diag`: for `Re s > ½`, `Im s ≠ 0`: `∫_table y⁻² |Λ^a E(·, s)|² = ½ msKernel a s s` (the diagonal of
  `ms_abstract`, both signs of `Im s`).
* `tendsto_msKernel_diag`: `msKernel a (σ + it) (σ + it) → msLine a t` as `σ → ½⁺`, where
  `msLine a t = 2 log a + 4 Re Λ′/Λ(1 + 2it) + osc a t`, `osc a t = (φ̄ a^{2it} − φ a^{−2it})/(2it)`, `φ = φ(½ + it)`.
* `tendsto_integral_dens`: `∫_table y⁻² |Λ^a E(·, σ + it)|² → ∫_table y⁻² |Λ^a E(·, ½ + it)|²` (dominated convergence, with
  the bound of module 1).
* **`truncLine a t : H`**, the truncated Eisenstein series `Λ^a E(·, ½ + it)` in `L²(tile)`, and
  **`norm_truncLine_sq`**: `‖Λ^a E(·, ½ + it)‖² = ½ (2 log a − φ′/φ(½ + it) + (φ(½ − it) a^{2it} − φ(½ + it) a^{−2it})/(2it))`,
  `norm_truncLine_sq_real`: `= log a + 2 Re Λ′/Λ(1 + 2it) + ½ Re osc`, and `norm_osc_le`: `|osc a t| ≤ 1/|t|`.

**The factor of the tile is `½`.** `H = L²(tile)`, the tile is half of the `SL₂(ℤ)` domain, and the bracket is the classical
value of `‖Λ^a E(·, ½ + it)‖²` over the whole `SL₂(ℤ)` domain (Iwaniec, *Spectral Methods*, (6.35) with `s = ½ + it`).

**What it teaches.** On the line the truncated Eisenstein series has a finite norm made of three pieces: the height `2 log a`
(the part of the cusp kept), the winding rate `−φ′/φ` of the scattering phase, and a bounded oscillation. Only the winding
grows with `t`, and it is the arithmetic of `ζ` on `Re s = 1` (`4 Re Λ′/Λ(1 + 2it)`): the continuous spectrum's weight per unit
`t` is the prime side of the line `Re s = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate
open RH.BilliardBound (H tile table inner_eq measurableSet_table)
open RH.WaveSystem.TrackC2 (Es ctE ctE' lamT Wave fv dens truncC truncC_pt memLp_truncC above)
open RH.Paths.Scattering (eisStar)

/-! ## 1. The diagonal off the line -/

/-- The density `y⁻² |Λ^a E(·, s)|²` on the table. -/
def densE (a : ℝ) (s : ℂ) : ℝ × ℝ → ℂ := dens a (Es s) (Es s) (ctE s) (ctE s)

theorem ne_of_im_ne {s : ℂ} (him : s.im ≠ 0) : s ≠ 1 / 2 ∧ s ≠ 1 :=
  ⟨fun h => him (by rw [h]; simp), fun h => him (by rw [h]; simp)⟩

/-- **The diagonal of Maass–Selberg off the line**, either sign of `Im s`. -/
theorem integral_dens_diag {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hre : 1 / 2 < s.re) (him : s.im ≠ 0) :
    ∫ p in table, densE a s p = (1 / 2) * RH.EisensteinRung.msKernel a s s := by
  have hw := wave_half_le hre.le (ne_of_im_ne him).1 (ne_of_im_ne him).2
  have h1 : s - conj s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at this
    exact him (by linarith)
  have h2 : s + conj s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hne : s * (1 - s) - conj (s * (1 - s)) ≠ 0 := by
    have e : s * (1 - s) - conj (s * (1 - s)) = -((s - conj s) * (s + conj s - 1)) := by
      simp only [map_mul, map_sub, map_one]; ring
    rw [e, neg_ne_zero]
    exact mul_ne_zero h1 h2
  have hms := RH.WaveSystem.TrackC2.ms_abstract hw hw ha
  rw [RH.WaveSystem.TrackC2.wr_ctE (by linarith) h1 h2] at hms
  exact mul_left_cancel₀ hne hms

/-! ## 2. The kernel as `σ → ½⁺` -/

open RH.TriangleGeometric.Scattering (Lam phi)

/-- The oscillating term `(φ̄ T^{2it} − φ T^{−2it})/(2it)`, `φ = φ(½ + it)`. -/
def osc (T t : ℝ) : ℂ :=
  (conj (phi ((1 / 2 : ℂ) + t * I)) * (T : ℂ) ^ (2 * t * I) - phi ((1 / 2 : ℂ) + t * I) * (T : ℂ) ^ (-(2 * t * I))) /
    (2 * t * I)

/-- The classical value of `‖Λ^T E(·, ½ + it)‖²` on the `SL₂(ℤ)` domain: `2 log T + 4 Re Λ′/Λ(1 + 2it) + osc T t`. -/
def msLine (T t : ℝ) : ℂ := ((2 * Real.log T + 4 * (logDeriv Lam (1 + 2 * t * I)).re : ℝ) : ℂ) + osc T t

/-- **The Maass–Selberg kernel on the diagonal tends to its value on the line** as `σ → ½⁺` (the computation of
`ms_line_nonneg_vendored`, kept as an equality). -/
theorem tendsto_msKernel_diag {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun σ : ℝ => RH.EisensteinRung.msKernel T ((σ : ℂ) + r * I) ((σ : ℂ) + r * I)) (𝓝[>] (1 / 2))
      (𝓝 (msLine T r)) := by
  set φ0 := phi ((1 / 2 : ℂ) + r * I) with hφ0
  set φ1 := deriv phi ((1 / 2 : ℂ) + r * I) with hφ1
  have hhalf : (((1 / 2 : ℝ)) : ℂ) + r * I = (1 / 2 : ℂ) + r * I := by push_cast; ring
  set g : ℝ → ℂ := fun σ => phi ((σ : ℂ) + r * I) with hgdef
  have hg0 : g (1 / 2) = φ0 := by rw [hφ0]; simp only [hgdef, hhalf]
  have hg : HasDerivAt g φ1 (1 / 2) := by
    have h0 : HasDerivAt phi φ1 (((1 / 2 : ℝ) : ℂ) + r * I) := by
      rw [hhalf]; exact (RH.EisensteinRung.phi_differentiableAt_line_vendored hr).hasDerivAt
    exact (HasDerivAt.comp_add_const (((1 / 2 : ℝ)) : ℂ) (r * I) h0).comp_ofReal
  set D := inner ℝ φ0 φ1 with hD
  set f : ℝ → ℝ := fun σ => T ^ (2 * σ - 1) - ‖g σ‖ ^ 2 * T ^ (1 - 2 * σ) with hfdef
  have hnorm0 : ‖φ0‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact RH.EisensteinRung.normSq_phi_line_vendored r
  have hf0 : f (1 / 2) = 0 := by
    simp only [hfdef, hg0, hnorm0]; norm_num
  have hfd : HasDerivAt f (4 * Real.log T - 2 * D) (1 / 2) := by
    have ha := (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 2).sub_const 1).const_rpow hT
    have hb := (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 2).const_sub 1).const_rpow hT
    have hn : HasDerivAt (fun σ => ‖g σ‖ ^ 2) (2 * inner ℝ (g (1 / 2)) φ1) (1 / 2) := hg.norm_sq
    have h2 := ha.sub (hn.mul hb)
    have hval : Real.log T * (2 * 1) * T ^ (2 * (1 / 2 : ℝ) - 1) -
        (2 * inner ℝ (g (1 / 2)) φ1 * T ^ (1 - 2 * (1 / 2 : ℝ)) +
          ‖g (1 / 2)‖ ^ 2 * (Real.log T * -(2 * 1) * T ^ (1 - 2 * (1 / 2 : ℝ)))) = 4 * Real.log T - 2 * D := by
      rw [hg0, hnorm0, hD]
      norm_num
      ring
    rw [hval] at h2
    exact h2
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
    (nhdsWithin_mono _ (fun x (hx : x ∈ Set.Ioi (1 / 2 : ℝ)) => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
  have hlim1 : Tendsto (fun σ => f σ / (2 * σ - 1)) (𝓝[>] (1 / 2)) (𝓝 ((4 * Real.log T - 2 * D) / 2)) := by
    refine (hslope.div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have h1 : σ - 1 / 2 ≠ 0 := by have : (1 / 2 : ℝ) < σ := hσ; linarith
    have h2 : 2 * σ - 1 ≠ 0 := by have : (1 / 2 : ℝ) < σ := hσ; linarith
    rw [slope_def_field, hf0]
    field_simp
    ring
  set oscf : ℝ → ℂ := fun σ => (conj (g σ) * (T : ℂ) ^ (2 * r * I) - g σ * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I)
    with hoscdef
  have hosc : Tendsto oscf (𝓝[>] (1 / 2)) (𝓝 (oscf (1 / 2))) := by
    have hc : ContinuousAt g (1 / 2) := hg.continuousAt
    have h1 : ContinuousAt (fun σ => conj (g σ)) (1 / 2) := Complex.continuous_conj.continuousAt.comp hc
    exact (((h1.mul continuousAt_const).sub (hc.mul continuousAt_const)).div_const _).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hlim1).add hosc
  have hφ0ne : φ0 ≠ 0 := by
    intro h0
    have := RH.EisensteinRung.normSq_phi_line_vendored r
    rw [← hφ0, h0, map_zero] at this
    exact zero_ne_one this
  have hlog : logDeriv phi ((1 / 2 : ℂ) + r * I) = -4 * ((logDeriv Lam (1 + 2 * r * I)).re : ℂ) :=
    RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re hr
  rw [logDeriv_apply] at hlog
  have hDval : D = -4 * (logDeriv Lam (1 + 2 * r * I)).re := by
    have hns : Complex.normSq φ0 = 1 := RH.EisensteinRung.normSq_phi_line_vendored r
    have hprod : φ1 * conj φ0 = φ1 / φ0 := by
      rw [div_eq_mul_inv, Complex.inv_def, hns]
      simp
    rw [hD, Complex.inner, hprod, ← hφ1, ← hφ0] at *
    rw [hlog]
    simp
  have hval : (((4 * Real.log T - 2 * D) / 2 : ℝ) : ℂ) + oscf (1 / 2) = msLine T r := by
    rw [hDval]
    simp only [msLine, osc, hoscdef, hg0, hφ0]
    push_cast
    ring
  rw [← hval]
  refine hlim.congr' (Eventually.of_forall fun σ => ?_)
  simp only [Function.comp_apply]
  rw [RH.EisensteinRung.msKernel_diag_vendored T σ r hT, Complex.normSq_eq_norm_sq]

/-! ## 3. The integral as `σ → ½⁺`: dominated convergence -/

theorem continuousAt_lamT_param {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.2) {s₀ : ℂ} (hre : 1 / 2 ≤ s₀.re)
    (h12 : s₀ ≠ 1 / 2) (h1 : s₀ ≠ 1) (hφ : ContinuousAt RH.Paths.Scattering.phi s₀) :
    ContinuousAt (fun s : ℂ => lamT a (Es s) (ctE s) p) s₀ := by
  obtain ⟨h0', h1'⟩ := two_mul_ne_zero_one hre h12
  have h0 : s₀ ≠ 0 := fun h => h0' (by rw [h, mul_zero])
  have hE : ContinuousAt (fun s : ℂ => fv (Es s) p) s₀ := by
    simp only [fv_Es]
    refine ContinuousAt.mul ?_ ?_
    · have hmem : univ ×ˢ ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 (ofComplex ((p.1 : ℂ) + p.2 * I), s₀) :=
        prod_mem_nhds univ_mem ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp [h0, h1]))
      exact (RH.WaveSystem.continuousOn_eisStar_all.continuousAt hmem).comp
        (continuous_const.prodMk continuous_id).continuousAt
    · exact ((differentiableAt_completedZeta h0' h1').continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt).inv₀ (completedZeta_two_mul_ne_zero hre)
  have hy : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have hc : ContinuousAt (fun s : ℂ => ctE s p.2) s₀ := by
    unfold ctE
    exact (continuousAt_const_cpow hy).add
      (hφ.mul ((continuousAt_const_cpow hy).comp (continuous_const.sub continuous_id).continuousAt))
  unfold lamT
  by_cases hpa : p ∈ above a
  · simp only [indicator_of_mem hpa]
    exact hE.sub hc
  · simp only [indicator_of_notMem hpa, sub_zero]
    exact hE

theorem line_ne {r : ℝ} (hr : r ≠ 0) (σ : ℝ) : (σ : ℂ) + r * I ≠ 1 / 2 ∧ (σ : ℂ) + r * I ≠ 1 :=
  ne_of_im_ne (by simpa using hr)

/-- **The integral of `y⁻² |Λ^a E(·, σ + it)|²` is continuous as `σ → ½⁺`.** -/
theorem tendsto_integral_dens {a : ℝ} (ha : 1 ≤ a) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun σ : ℝ => ∫ p in table, densE a ((σ : ℂ) + r * I) p) (𝓝[>] (1 / 2))
      (𝓝 (∫ p in table, densE a ((1 / 2 : ℂ) + r * I) p)) := by
  set S : Set ℂ := (fun σ : ℝ => (σ : ℂ) + r * I) '' Icc (1 / 2) 1 with hSdef
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSre : ∀ s ∈ S, 1 / 2 ≤ s.re ∧ s.re ≤ 1 := by
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ
  have hS1 : (1 : ℂ) ∉ S := by
    rintro ⟨σ, -, h⟩
    exact (line_ne hr σ).2 h
  obtain ⟨B, hB⟩ := uniform_lamT hS hSre hS1 ha
  have hwave : ∀ σ : ℝ, 1 / 2 ≤ σ → Wave (Es ((σ : ℂ) + r * I)) (((σ : ℂ) + r * I) * (1 - ((σ : ℂ) + r * I)))
      (ctE ((σ : ℂ) + r * I)) (ctE' ((σ : ℂ) + r * I)) :=
    fun σ hσ => wave_half_le (by simpa using hσ) (line_ne hr σ).1 (line_ne hr σ).2
  have hhalf : (((1 / 2 : ℝ)) : ℂ) + r * I = (1 / 2 : ℂ) + r * I := by push_cast; ring
  rw [← hhalf]
  refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => B * B * ((p.2 ^ 2)⁻¹ : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : 1 / 2 ≤ σ := le_of_lt hσ
    exact (RH.WaveSystem.TrackC2.integrableOn_dens (hwave σ hσ') (hwave σ hσ') ha).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    have hl := hB _ ⟨σ, ⟨hσ.1.le, hσ.2.le⟩, rfl⟩ (line_ne hr σ).1 p hp
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hl
    unfold densE dens
    rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_of_nonneg (by positivity)]
    calc (p.2 ^ 2)⁻¹ * (‖lamT a (Es ((σ : ℂ) + r * I)) (ctE ((σ : ℂ) + r * I)) p‖ *
          ‖lamT a (Es ((σ : ℂ) + r * I)) (ctE ((σ : ℂ) + r * I)) p‖) ≤ (p.2 ^ 2)⁻¹ * (B * B) := by
          gcongr
      _ = B * B * (p.2 ^ 2)⁻¹ := by ring
  · exact RH.WaveSystem.TrackC2.integrableOn_inv_sq.const_mul (B * B)
  · filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    have hp2 : 0 < p.2 := hp.2.2.1
    have hφ : ContinuousAt RH.Paths.Scattering.phi ((((1 / 2 : ℝ)) : ℂ) + r * I) := by
      rw [hhalf]
      exact (RH.EisensteinRung.phi_differentiableAt_line_vendored hr).continuousAt
    have hL : ContinuousAt (fun s : ℂ => lamT a (Es s) (ctE s) p) ((((1 / 2 : ℝ)) : ℂ) + r * I) :=
      continuousAt_lamT_param hp2 (by simp) (line_ne hr _).1 (line_ne hr _).2 hφ
    have hf : ContinuousAt (fun σ : ℝ => (σ : ℂ) + r * I) (1 / 2) := by fun_prop
    set L : ℝ → ℂ := fun σ => lamT a (Es ((σ : ℂ) + r * I)) (ctE ((σ : ℂ) + r * I)) p with hLdef
    have hLσ : ContinuousAt L (1 / 2) := ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + r * I) hL hf
    have hd : ContinuousAt (fun σ : ℝ => densE a ((σ : ℂ) + r * I) p) (1 / 2) := by
      unfold densE dens
      refine ContinuousAt.smul (f := fun _ : ℝ => ((p.2 ^ 2)⁻¹ : ℝ)) (g := fun σ => L σ * conj (L σ))
        continuousAt_const ?_
      exact hLσ.mul (Complex.continuous_conj.continuousAt.comp hLσ)
    exact hd.tendsto.mono_left nhdsWithin_le_nhds

/-- **The integral on the line**: `∫_table y⁻² |Λ^a E(·, ½ + it)|² = ½ msLine a t`. -/
theorem integral_dens_line {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    ∫ p in table, densE a ((1 / 2 : ℂ) + t * I) p = (1 / 2) * msLine a t := by
  have h1 := tendsto_integral_dens ha ht
  have h2 : Tendsto (fun σ : ℝ => ∫ p in table, densE a ((σ : ℂ) + t * I) p) (𝓝[>] (1 / 2))
      (𝓝 ((1 / 2) * msLine a t)) := by
    refine ((tendsto_msKernel_diag (by linarith) ht).const_mul (1 / 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 / 2 : ℝ) < σ := hσ
    exact (integral_dens_diag ha (by simpa using hσ') (by simpa using ht)).symm
  exact tendsto_nhds_unique h1 h2

/-! ## 4. The vector `Λ^a E(·, ½ + it)` in `L²(tile)` and its norm -/

theorem wave_line {t : ℝ} (ht : t ≠ 0) :
    Wave (Es ((1 / 2 : ℂ) + t * I)) (((1 / 2 : ℂ) + t * I) * (1 - ((1 / 2 : ℂ) + t * I)))
      (ctE ((1 / 2 : ℂ) + t * I)) (ctE' ((1 / 2 : ℂ) + t * I)) :=
  wave_half_le (by simp) (ne_of_im_ne (by simpa using ht)).1 (ne_of_im_ne (by simpa using ht)).2

open Classical in
/-- **The truncated Eisenstein series on the critical line**, `Λ^a E(·, ½ + it) ∈ L²(tile)`, for `a ≥ 1`, `t ≠ 0` (`0`
elsewhere). -/
def truncLine (a t : ℝ) : H :=
  if h : 1 ≤ a ∧ t ≠ 0 then (memLp_truncC (wave_line h.2) h.1).toLp _ else 0

theorem truncLine_ae {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    (truncLine a t : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => truncC a ((1 / 2 : ℂ) + t * I) z := by
  rw [truncLine, dif_pos ⟨ha, ht⟩]
  exact MemLp.coeFn_toLp _

theorem truncLine_zero (a : ℝ) : truncLine a 0 = 0 := by
  rw [truncLine, dif_neg (fun h => h.2 rfl)]

theorem inner_self_truncLine {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    inner ℂ (truncLine a t) (truncLine a t) = ∫ p in table, densE a ((1 / 2 : ℂ) + t * I) p := by
  rw [inner_eq _ _ (truncLine_ae ha ht) (truncLine_ae ha ht),
    RH.GravityLaw.WaveBasis.integral_tile
      (fun w => truncC a ((1 / 2 : ℂ) + t * I) w * conj (truncC a ((1 / 2 : ℂ) + t * I) w))]
  simp_rw [truncC_pt]
  rfl

/-- `‖Λ^a E(·, ½ + it)‖² = ½ msLine a t`, as complex numbers. -/
theorem norm_truncLine_sq_msLine {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    ((‖truncLine a t‖ ^ 2 : ℝ) : ℂ) = (1 / 2) * msLine a t := by
  rw [← integral_dens_line ha ht, ← inner_self_truncLine ha ht, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- `conj φ(½ + it) = φ(½ − it)`. -/
theorem conj_phi_line (t : ℝ) : conj (phi ((1 / 2 : ℂ) + t * I)) = phi ((1 / 2 : ℂ) - t * I) := by
  have h := RH.Paths.Scattering.phi_conj ((1 / 2 : ℂ) + t * I)
  have e : conj ((1 / 2 : ℂ) + t * I) = (1 / 2 : ℂ) - t * I := by
    apply Complex.ext <;> simp
  rw [e] at h
  exact h.symm

/-- `conj (T^{−2it}) = T^{2it}` for `T > 0`. -/
theorem conj_cpow_line {T : ℝ} (hT : 0 < T) (t : ℝ) : conj ((T : ℂ) ^ (-(2 * t * I))) = (T : ℂ) ^ (2 * t * I) := by
  rw [RH.WaveSystem.TrackC2.conj_cpow_ofReal hT]
  congr 1
  apply Complex.ext <;> simp

theorem norm_cpow_line {T : ℝ} (hT : 0 < T) (t : ℝ) : ‖(T : ℂ) ^ (-(2 * t * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hT]
  simp

/-- The oscillation is real: `osc T t = −Im(φ(½ + it) T^{−2it})/t`. -/
theorem osc_eq {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ≠ 0) :
    osc T t = ((-(phi ((1 / 2 : ℂ) + t * I) * (T : ℂ) ^ (-(2 * t * I))).im / t : ℝ) : ℂ) := by
  set w := phi ((1 / 2 : ℂ) + t * I) * (T : ℂ) ^ (-(2 * t * I)) with hw
  have hcw : conj (phi ((1 / 2 : ℂ) + t * I)) * (T : ℂ) ^ (2 * t * I) = conj w := by
    rw [hw, map_mul, conj_cpow_line hT]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  rw [osc, hcw, ← hw]
  have e : conj w - w = -(2 * I * (w.im : ℂ)) := by
    apply Complex.ext <;> simp
    ring
  rw [e]
  push_cast
  field_simp

/-- **`|osc T t| ≤ 1/|t|`** (`|φ| = 1` on the line). -/
theorem norm_osc_le {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ≠ 0) : ‖osc T t‖ ≤ 1 / |t| := by
  rw [osc_eq hT ht, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg]
  gcongr
  calc |(phi ((1 / 2 : ℂ) + t * I) * (T : ℂ) ^ (-(2 * t * I))).im|
      ≤ ‖phi ((1 / 2 : ℂ) + t * I) * (T : ℂ) ^ (-(2 * t * I))‖ := Complex.abs_im_le_norm _
    _ = 1 := by
        rw [norm_mul, norm_cpow_line hT, mul_one]
        exact RH.Paths.Scattering.norm_phi_critical t

/-- **Maass–Selberg on the critical line.** For a height `a ≥ 1` and `t ≠ 0`, in `H = L²(tile)`:
`‖Λ^a E(·, ½ + it)‖² = ½ (2 log a − φ′/φ(½ + it) + (φ(½ − it) a^{2it} − φ(½ + it) a^{−2it})/(2it))`. The bracket is the classical
value over the `SL₂(ℤ)` domain; the factor `½` is the tile. -/
theorem norm_truncLine_sq {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    ((‖truncLine a t‖ ^ 2 : ℝ) : ℂ) = (1 / 2) * (2 * Real.log a - logDeriv phi ((1 / 2 : ℂ) + t * I) +
      (phi ((1 / 2 : ℂ) - t * I) * (a : ℂ) ^ (2 * t * I) - phi ((1 / 2 : ℂ) + t * I) * (a : ℂ) ^ (-(2 * t * I))) /
        (2 * t * I)) := by
  rw [norm_truncLine_sq_msLine ha ht, msLine, osc, conj_phi_line,
    RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re ht]
  push_cast
  ring

/-- **Maass–Selberg on the critical line, real form**: `‖Λ^a E(·, ½ + it)‖² = log a + 2 Re Λ′/Λ(1 + 2it) + ½ Re osc`. -/
theorem norm_truncLine_sq_real {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    ‖truncLine a t‖ ^ 2 = Real.log a + 2 * (logDeriv Lam (1 + 2 * t * I)).re + (1 / 2) * (osc a t).re := by
  have h := congrArg Complex.re (norm_truncLine_sq_msLine ha ht)
  rw [Complex.ofReal_re] at h
  rw [h, msLine]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re]
  norm_num
  ring

end RH.WaveSystem.TrackL3
