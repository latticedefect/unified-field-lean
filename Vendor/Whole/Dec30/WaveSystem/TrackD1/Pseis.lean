import Vendor.Whole.Dec30.WaveSystem.Profile
import Vendor.Whole.Dec22.HartnollAdelic.ShimuraMellin
import Vendor.Whole.Dec25.LimitsAreArea.AfterEisenstein
import Vendor.Whole.Dec30.WaveSystem.TrackC2.EvenExt

/-!
# Layer 2c, Track D1: the pseudo-Eisenstein series of a profile

Track D1 of layer 2c of the wave system (`dag/plans/2026-12-30_wave_system.md`, section "2c: the Eisenstein transform",
step 1): `Ψ_P(z) = Σ_{W_∞ \ W} h(Im gz)`, written as `Σ_{g ∈ W} 1_{strip}(gz) h(Im gz)`, is `W`-invariant, summable at every
point, zero high in the cusp, bounded on the tile, and so an element of `L²(tile)`.

## Found table (tree hits, read before any Lean; Track D1 as a whole)

| file | name | statement | how used |
|---|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean` | `W`, `tile`, `isFundamentalDomain_tile`, `measurableSet_tile`, `rho`, `W_smul` | the table `0 < x < ½, |z| > 1` is a fundamental domain of `W = GL₂(ℤ)/±1` | by name: unfolding (`Unfold.lean`) |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `inner_eq` | `H = L²(tile)`, `⟪f, g⟫ = ∫_tile G F̄` | by name: the element `pseisH`, every inner product |
| `Vendor/Whole/Dec21/BilliardBound/HeckeCount.lean`, `HeckeCoset.lean`, `HeckeReindex.lean` | `rep`, `rho_rep`, `rep_smul`, `rho_eq_rho`, `wel` | a representative matrix of `g ∈ W` | by name, here |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean` | `halfStrip`, `measurableSet_halfStrip`, `eisW`, `lintegral_tile_eisW`, `halfStripR`, `lintegral_halfStrip_coord`, `lintegral_halfStripR` | the half strip; `eisW σ = Σ_W 1_{strip}(gz)(Im gz)^σ`; unfolding and coordinates in `ℝ≥0∞` | by name, here and `Unfold.lean` |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean` | `im_rho`, `isCoprime_bottom`, `botW`, `latS`, `latS_botW`, `inStrip`, `eq_of_rep_bottom`, `generic`, `ae_generic`, `bijective_bot`, `eisW_eq_eisensteinE` | `Im(ρ(A)z) = Im z/|cz+d|²`; at a generic point `(g, ±) ↦ ±(c, d)` is a bijection from `inStrip z × Bool` onto the coprime pairs; for real `σ > 1`, `eisW σ = eisensteinE σ` | by name: the bound `eisW_le` (injectivity), `LatticeSum.lean` (the complex version, by `bijective_bot`) |
| `Vendor/Whole/Dec25/LimitsAreArea/EisensteinPart.lean` | `incEis`, `lintegral_tile_incEis`, `lintegral_tile_incEis_coord`, `lintegral_tile_incEis_one` | `incEis H z = Σ_W 1_{strip}(gz) H(Im gz)`; `∫⁻_tile G·incEis H = ∫⁻_strip G·H(Im)` for `W`-invariant `G ≥ 0` | by name: `‖Ψ_P‖` is dominated by `incEis ‖h‖`; integrability in `Unfold.lean` |
| `Vendor/Whole/Dec25/LimitsAreArea/AfterEisenstein.lean` | `measurable_incEis`, `TestProfile.bounds`, `lintegral_incEis_lt_top` | measurability; finiteness of the mean | `measurable_incEis` by name. Its docstring says `incEis` is bounded on the tile; that is not stated in Lean there, so it is proved here (`incEis_le_tile`) |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean` | `area_tile` | `vol(tile) = π/6` | via `TrackC2.volume_tile_ne_top` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean`, `Vendor/Whole/Dec21/BilliardBound/Parts.lean` | `integral_tile`, `integral_halfPlane` | `∫_tile G = ∫_table y⁻² G(x+iy)` | read; the half strip version is built from `lintegral_halfStrip_coord` in `Unfold.lean` |
| `Definitions/Def_RH_Triangle_Scattering.lean` | `eisensteinE`, `eisSummandS`, `phi`, `hypLap` | `E(z,s) = ½ Σ_{(c,d)=1} (y/|cz+d|²)^s`; `φ = Λ(2s−1)/Λ(2s)` | by name |
| `Vendor/Nov01/Scattering.lean`, `Theorems/Thm_RH_Paths_Scattering_*.lean` | `summable_eisensteinE_vendored`, `norm_eisSummandS_le_of_vendored`, `eisensteinE_constantTerm_vendored`, `phi_conj_vendored` | summability for `Re s > 1`; `∫₀¹ E = y^s + φ y^{1−s}`; `φ(s̄) = conj φ(s)` | by name: `LatticeSum.lean`, `Inner.lean` |
| `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `eisCont`, `eisCont_eq`, `lambda_line_ne`, `completedZeta_ne_zero_of_one_le_re` | `E = E*/Λ(2s)`, the lattice sum for `Re s > 1`; `Λ(1 + 2it) ≠ 0` | by name: `Inner.lean`, `Mellin.lean` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ConstantTerm.lean`, `ThetaSplit.lean`, `JointContinuity.lean` | `integral_eisStar_div_eq`, `pt`, `continuousOn_eisStar₂` | `∫₀¹ E(x+iy,s) dx = y^s + φ(s)y^{1−s}` off `0, ½, 1`; joint continuity of `E*` | through `TrackC2.wave_Es` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC2/EvenExt.lean` | `extE`, `EvenF`, `ext_even`, `measurable_extE`, `EE`, `EE_tile`, `coe_ae_EE`, `local_L1E` | the even extension of `f ∈ H` | by name: `Unfold.lean`, `Orthogonal.lean` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC2/Symmetry.lean` | `Es`, `Es_coe`, `sym_Es`, `Sym`, `integral_half` | `E` is `W`-invariant; `∫₀^{½} F = ½∫₀¹ F` for `Sym F` | by name: `Inner.lean` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC2/EisWave.lean`, `Realisation.lean` | `ctE`, `wave_Es`, `region_ne`, `volume_tile_ne_top` | `E(·,s)` is a wave with constant term `ctE s` off `0, ½, 1` with `Λ(2s) ≠ 0` | by name: `Inner.lean` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC1/` | `hypLap_of_opk`, `lap1_eisCont` | `ΔE = s(1−s)E` | read; the stretch `ΔΨ = Ψ_lap` is not done |
| `Vendor/Whole/Dec30/WaveSystem/Profile.lean`, `PhiBound.lean` | `Profile`, `Profile.h`, `Profile.lap`, `hhat`, `ipLine`, `eisT`, `norm_phi_le_two_mul` | the shared conventions of 2c | by name throughout |
| Mathlib | `IsFundamentalDomain.integral_eq_tsum''`, `integral_tsum`, `EisensteinSeries.summand_bound_of_mem_verticalStrip`, `summable_one_div_norm_rpow`, `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `measurable_of_tendsto_metrizable'` | unfolding, `ℤ²` bounds, the fundamental lemma | by name |

Searched (`rg --no-ignore` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/ym_gap` for `pseudo.?Eisenstein`,
`incEis`, `pseis`, `Ψ_P`, `incomplete Eisenstein`, `ct_pseis`, `Roelcke`, `eisW.*bound`, `incEis.*le`, `verticalStrip`): no
complex pseudo-Eisenstein series, no bound for `incEis` or `eisW` on the tile, no complex identification of the `W`-sum with
`eisensteinE`. The ENNReal unfolding (`lintegral_tile_incEis`) is the tree's; the complex one is built on it here.

## Here (step 1)

* `exists_support`, `exists_bound`, `h_low`, `h_high`, `enorm_window`: a profile vanishes on heights outside
  `[e^{−R}, e^R]` and is bounded.
* `im_smul_cases`: for every `g ∈ W`, `Im(gz) = Im z` or `Im(gz) ≤ 1/Im z`.
* `eisW_le`: on a vertical strip, `eisW σ z ≤ (Im z)^σ r^{−2σ} Σ_{v ∈ ℤ²} ‖v‖^{−2σ}` (injectivity of the bottom row on
  `inStrip z`, no genericity needed).
* `incEis_eq_zero`, `incEis_le_eisW`, **`incEis_le_tile`**: an incomplete Eisenstein series of a bounded profile vanishing
  on `(0, a)` and `(Y, ∞)` is zero above `max Y a⁻¹` and bounded on the tile.
* **`pseis`**, `pseis_smul` (`W`-invariance), `summable_pseis`, **`pseis_eq_zero_of_im`** (zero for `Im z > e^R`),
  `measurable_pseis`, **`norm_pseis_le_tile`**, `memLp_pseis`, **`pseisH : H`**.

## What is not here

The unfolding (`Unfold.lean`), the inner products (`Inner.lean`, `InnerLine.lean`), the orthogonal complement
(`Orthogonal.lean`), the lattice-sum identification (`LatticeSum.lean`) and Mellin inversion (`Mellin.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip measurableSet_halfStrip eisW latS botW inStrip rep rho_rep rep_smul im_rho
  isCoprime_bottom eq_of_rep_bottom latS_botW)
open RH.GravityLaw.LimitsAreAreaProof (incEis measurable_incEis)
open RH.WaveSystem (Profile hhat)
open scoped ENNReal Topology ComplexConjugate

/-! ## 1. The window of a profile -/

theorem exists_support (P : Profile) : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → P.k u = 0 := by
  obtain ⟨R, hR⟩ := P.compact.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  linarith [le_max_left R 0]

theorem exists_bound (P : Profile) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖P.k u‖ ≤ M := by
  obtain ⟨M, hM⟩ := P.compact.exists_bound_of_continuous P.smooth.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- On heights, a profile vanishing for `|u| > R` vanishes off `[e^{−R}, e^R]`. -/
theorem h_low (P : Profile) {R : ℝ} (hR : ∀ u : ℝ, R < |u| → P.k u = 0) {y : ℝ} (hy : 0 < y)
    (hlt : y < Real.exp (-R)) : P.h y = 0 := by
  refine hR _ ?_
  have h1 := (Real.log_lt_iff_lt_exp hy).2 hlt
  linarith [neg_le_abs (Real.log y)]

theorem h_high (P : Profile) {R : ℝ} (hR : ∀ u : ℝ, R < |u| → P.k u = 0) {y : ℝ} (hlt : Real.exp R < y) :
    P.h y = 0 := by
  refine hR _ ?_
  have hy : 0 < y := lt_trans (Real.exp_pos R) hlt
  have := (Real.lt_log_iff_exp_lt hy).2 hlt
  exact lt_of_lt_of_le this (le_abs_self _)

/-! ## 2. Heights under the reflection group -/

/-- **Every image of `z` is either at the height of `z` or below `1/Im z`.** -/
theorem im_smul_cases (g : W) (z : ℍ) : (g • z).im = z.im ∨ (g • z).im ≤ 1 / z.im := by
  rw [← rep_smul, im_rho]
  have hy := z.im_pos
  have hn : Complex.normSq ((((rep g).val 1 0 : ℤ) : ℂ) * (z : ℂ) + (((rep g).val 1 1 : ℤ) : ℂ)) =
      (((rep g).val 1 0 : ℝ) * z.re + ((rep g).val 1 1 : ℝ)) ^ 2 + (((rep g).val 1 0 : ℝ) * z.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hn]
  by_cases hc : (rep g).val 1 0 = 0
  · left
    have hcop := isCoprime_bottom (rep g)
    rw [hc, isCoprime_zero_left] at hcop
    rcases Int.isUnit_iff.1 hcop with hd | hd <;> simp [hc, hd]
  · right
    have hc1 : (1 : ℝ) ≤ ((rep g).val 1 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ ((rep g).val 1 0) ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs ((rep g).val 1 0), abs_nonneg ((rep g).val 1 0)]
      exact_mod_cast h1
    have hpos : 0 < (((rep g).val 1 0 : ℝ) * z.re + ((rep g).val 1 1 : ℝ)) ^ 2 +
        (((rep g).val 1 0 : ℝ) * z.im) ^ 2 := by
      have : z.im ^ 2 ≤ (((rep g).val 1 0 : ℝ) * z.im) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg z.im]
      positivity
    rw [div_le_div_iff₀ hpos hy]
    nlinarith [sq_nonneg (((rep g).val 1 0 : ℝ) * z.re + ((rep g).val 1 1 : ℝ)), sq_nonneg z.im,
      mul_pow ((rep g).val 1 0 : ℝ) z.im 2]

/-! ## 3. The Eisenstein series `eisW` on a vertical strip -/

theorem eisW_eq_tsum_inStrip (σ : ℝ) (z : ℍ) :
    eisW σ z = ∑' g : inStrip z, ENNReal.ofReal (((g : W) • z).im ^ σ) := by
  rw [eisW, tsum_subtype (inStrip z) (fun g : W => ENNReal.ofReal ((g • z).im ^ σ))]
  refine tsum_congr fun g => ?_
  by_cases h : g • z ∈ halfStrip
  · rw [indicator_of_mem h, indicator_of_mem (show g ∈ inStrip z from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ inStrip z from h)]

/-- **The bottom row is injective on the elements moving `z` into the strip**, at every point. -/
theorem injective_botW (z : ℍ) : Function.Injective fun g : inStrip z => botW (g : W) true := by
  rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [botW, if_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Subtype.ext (eq_of_rep_bottom (g := g') (g' := g) hg' hg (rho_rep g) h0 h1)

theorem latS_le {σ : ℝ} (hσ : 0 < σ) {A B : ℝ} (hB : 0 < B) {z : ℍ} (hz : z ∈ verticalStrip A B)
    (v : Fin 2 → ℤ) :
    latS σ z v ≤ ENNReal.ofReal (z.im ^ σ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) * ‖v‖ ^ (-(2 * σ)))) := by
  rw [latS]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (z := z) (k := 2 * σ) (by linarith) v hB hz
  have e : (z.im / Complex.normSq (((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ))) ^ σ =
      z.im ^ σ * ‖((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ)‖ ^ (-(2 * σ)) := by
    rw [Real.div_rpow z.im_pos.le (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg z.im_pos.le _)

/-- **The Eisenstein series on a vertical strip**: `eisW σ z ≤ (Im z)^σ r^{−2σ} Σ_{v ∈ ℤ²} ‖v‖^{−2σ}` for `σ > 1`. -/
theorem eisW_le {σ : ℝ} (hσ : 1 < σ) {A B : ℝ} (hB : 0 < B) {z : ℍ} (hz : z ∈ verticalStrip A B) :
    eisW σ z ≤ ENNReal.ofReal (z.im ^ σ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) *
      ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(2 * σ)))) := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  have hr := (EisensteinSeries.r_pos ⟨⟨A, B⟩, hB⟩).le
  rw [eisW_eq_tsum_inStrip]
  calc ∑' g : inStrip z, ENNReal.ofReal (((g : W) • z).im ^ σ)
      = ∑' g : inStrip z, latS σ z (botW (g : W) true) := tsum_congr fun g => (latS_botW σ g true z).symm
    _ ≤ ∑' v : Fin 2 → ℤ, latS σ z v := ENNReal.tsum_comp_le_tsum_of_injective (injective_botW z) _
    _ ≤ ∑' v : Fin 2 → ℤ, ENNReal.ofReal (z.im ^ σ *
          (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) * ‖v‖ ^ (-(2 * σ)))) :=
        ENNReal.tsum_le_tsum fun v => latS_le (by linarith) hB hz v
    _ = ENNReal.ofReal (∑' v : Fin 2 → ℤ, z.im ^ σ *
          (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) * ‖v‖ ^ (-(2 * σ)))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun v => by positivity) ((hs.mul_left _).mul_left _)).symm
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]

theorem mem_verticalStrip_self (z : ℍ) : z ∈ verticalStrip |z.re| z.im := ⟨le_rfl, le_rfl⟩

theorem eisW_lt_top {σ : ℝ} (hσ : 1 < σ) (z : ℍ) : eisW σ z < ⊤ :=
  lt_of_le_of_lt (eisW_le hσ z.im_pos (mem_verticalStrip_self z)) ENNReal.ofReal_lt_top

/-- The tile lies in the vertical strip `|x| ≤ ½`, `y ≥ ½`. -/
theorem tile_verticalStrip {z : ℍ} (hz : z ∈ tile) : z ∈ verticalStrip (1 / 2) (1 / 2) := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply] at h3
  have e1 : (z : ℂ).re = z.re := rfl
  have e2 : (z : ℂ).im = z.im := rfl
  rw [e1, e2] at h3
  refine ⟨by rw [abs_of_pos h1]; exact h2.le, ?_⟩
  nlinarith [z.im_pos]

/-! ## 4. Incomplete Eisenstein series of a bounded profile with a window -/

/-- **An incomplete Eisenstein series vanishes high in the cusp**, if its profile vanishes on `(0, a)` and `(Y, ∞)`. -/
theorem incEis_eq_zero {H' : ℝ → ℝ≥0∞} {a Y : ℝ} (ha : 0 < a) (hlow : ∀ y, 0 < y → y < a → H' y = 0)
    (hhigh : ∀ y, Y < y → H' y = 0) {z : ℍ} (hz : max Y a⁻¹ < z.im) : incEis H' z = 0 := by
  rw [incEis]
  refine ENNReal.tsum_eq_zero.2 fun g => ?_
  by_cases hg : g • z ∈ halfStrip
  · rw [indicator_of_mem hg]
    rcases im_smul_cases g z with h | h
    · exact hhigh _ (by rw [h]; exact lt_of_le_of_lt (le_max_left _ _) hz)
    · refine hlow _ (g • z).im_pos (lt_of_le_of_lt h ?_)
      have h1 : a⁻¹ < z.im := lt_of_le_of_lt (le_max_right _ _) hz
      rw [one_div]
      exact inv_lt_of_inv_lt₀ ha h1
  · rw [indicator_of_notMem hg]

/-- An incomplete Eisenstein series of a profile `≤ M`, vanishing on `(0, a)`, is at most `M a⁻² eisW 2`. -/
theorem incEis_le_eisW {H' : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) (hlow : ∀ y, 0 < y → y < a → H' y = 0) {M : ℝ≥0∞}
    (hM : ∀ y, H' y ≤ M) (z : ℍ) : incEis H' z ≤ M * ENNReal.ofReal ((a ^ 2)⁻¹) * eisW 2 z := by
  rw [incEis, eisW, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases hg : g • z ∈ halfStrip
  · rw [indicator_of_mem hg, indicator_of_mem hg]
    by_cases hy : (g • z).im < a
    · rw [hlow _ (g • z).im_pos hy]; exact zero_le
    · push Not at hy
      calc H' (g • z).im ≤ M := hM _
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ENNReal.ofReal ((a ^ 2)⁻¹) * ENNReal.ofReal ((g • z).im ^ (2 : ℝ)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [ENNReal.one_le_ofReal, Real.rpow_two, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_left₀ ha.le hy 2
  · rw [indicator_of_notMem hg, indicator_of_notMem hg, mul_zero]

/-- **An incomplete Eisenstein series of a bounded profile with a window is bounded on the tile.** -/
theorem incEis_le_tile {H' : ℝ → ℝ≥0∞} {a Y : ℝ} (ha : 0 < a) (hlow : ∀ y, 0 < y → y < a → H' y = 0)
    (hhigh : ∀ y, Y < y → H' y = 0) {M : ℝ≥0∞} (hM : ∀ y, H' y ≤ M) (hMt : M ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z ∈ tile, incEis H' z ≤ C := by
  set T : ℝ := max Y a⁻¹ with hT
  have hT0 : 0 < T := lt_of_lt_of_le (inv_pos.2 ha) (le_max_right _ _)
  set K : ℝ := EisensteinSeries.r ⟨⟨1 / 2, 1 / 2⟩, by norm_num⟩ ^ (-(2 * (2 : ℝ))) *
    ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(2 * (2 : ℝ))) with hK
  have hK0 : 0 ≤ K := by
    have := (EisensteinSeries.r_pos ⟨⟨(1 : ℝ) / 2, 1 / 2⟩, by norm_num⟩).le
    exact mul_nonneg (Real.rpow_nonneg this _) (tsum_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨M * ENNReal.ofReal ((a ^ 2)⁻¹) * ENNReal.ofReal (T ^ (2 : ℝ) * K), by finiteness, fun z hz => ?_⟩
  by_cases hzT : T < z.im
  · rw [incEis_eq_zero ha hlow hhigh hzT]; exact zero_le
  · push Not at hzT
    refine (incEis_le_eisW ha hlow hM z).trans ?_
    gcongr
    refine (eisW_le (by norm_num) (by norm_num) (tile_verticalStrip hz)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK0)
    exact Real.rpow_le_rpow z.im_pos.le hzT (by norm_num)

/-! ## 5. The pseudo-Eisenstein series -/

/-- **The pseudo-Eisenstein series of a profile**: `Ψ_P(z) = Σ_{W_∞ \ W} h(Im gz) = Σ_{g ∈ W} 1_{strip}(gz) h(Im gz)`. -/
def pseis (P : Profile) (z : ℍ) : ℂ := ∑' g : W, halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z)

/-- **`Ψ_P` is `W`-invariant.** -/
theorem pseis_smul (P : Profile) (g : W) (z : ℍ) : pseis P (g • z) = pseis P z := by
  unfold pseis
  simp_rw [smul_smul]
  exact (Equiv.mulRight g).tsum_eq (fun g' => halfStrip.indicator (fun w : ℍ => P.h w.im) (g' • z))

theorem even_pseis (P : Profile) : RH.WaveSystem.TrackC2.EvenF (pseis P) := pseis_smul P

theorem measurable_h (P : Profile) : Measurable P.h :=
  P.smooth.continuous.measurable.comp Real.measurable_log

theorem measurable_term (P : Profile) (g : W) :
    Measurable fun z : ℍ => halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z) :=
  (((measurable_h P).comp UpperHalfPlane.continuous_im.measurable).indicator measurableSet_halfStrip).comp
    (measurable_const_smul g)

/-- The enorm of the series is dominated by the incomplete Eisenstein series of `‖h‖`. -/
theorem tsum_enorm_term (P : Profile) (z : ℍ) :
    ∑' g : W, ‖halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z)‖ₑ = incEis (fun y => ‖P.h y‖ₑ) z := by
  rw [incEis]
  exact tsum_congr fun g => enorm_indicator_eq_indicator_enorm _ _

/-- The window of `‖h‖ₑ`. -/
theorem enorm_window (P : Profile) : ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧
    (∀ y, 0 < y → y < Real.exp (-R) → ‖P.h y‖ₑ = 0) ∧ (∀ y, Real.exp R < y → ‖P.h y‖ₑ = 0) ∧
    (∀ y, ‖P.h y‖ₑ ≤ ENNReal.ofReal M) ∧ ∀ u : ℝ, R < |u| → P.k u = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_support P
  obtain ⟨M, hM0, hM⟩ := exists_bound P
  refine ⟨R, M, hR0, hM0, fun y hy hlt => by rw [h_low P hR hy hlt, enorm_zero],
    fun y hlt => by rw [h_high P hR hlt, enorm_zero], fun y => ?_, hR⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM _)

theorem incEis_enorm_lt_top (P : Profile) (z : ℍ) : incEis (fun y => ‖P.h y‖ₑ) z < ⊤ := by
  obtain ⟨R, M, -, -, hlow, -, hM, -⟩ := enorm_window P
  refine lt_of_le_of_lt (incEis_le_eisW (Real.exp_pos (-R)) hlow hM z) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (eisW_lt_top (by norm_num) z)

/-- **The series converges absolutely at every point.** -/
theorem summable_pseis (P : Profile) (z : ℍ) :
    Summable fun g : W => halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z) := by
  refine Summable.of_norm ?_
  have h := ENNReal.summable_toReal (f := fun g : W => ‖halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z)‖ₑ)
    (by rw [tsum_enorm_term]; exact (incEis_enorm_lt_top P z).ne)
  simpa only [toReal_enorm] using h

/-- **`Ψ_P` vanishes high in the cusp**: if `k = 0` for `|u| > R`, then `Ψ_P(z) = 0` for `Im z > e^R`, at every point. -/
theorem pseis_eq_zero_of_im (P : Profile) {R : ℝ} (hR : ∀ u : ℝ, R < |u| → P.k u = 0) {z : ℍ}
    (hz : Real.exp R < z.im) : pseis P z = 0 := by
  unfold pseis
  have h0 : ∀ g : W, halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z) = 0 := by
    intro g
    by_cases hg : g • z ∈ halfStrip
    · rw [indicator_of_mem hg]
      rcases im_smul_cases g z with h | h
      · exact h_high P hR (by rw [h]; exact hz)
      · refine h_low P hR (g • z).im_pos (lt_of_le_of_lt h ?_)
        rw [one_div, Real.exp_neg]
        exact (inv_lt_inv₀ z.im_pos (Real.exp_pos R)).2 hz
    · rw [indicator_of_notMem hg]
  simp only [h0, tsum_zero]

theorem exists_pseis_eq_zero (P : Profile) : ∃ Y : ℝ, ∀ z : ℍ, Y < z.im → pseis P z = 0 := by
  obtain ⟨R, -, hR⟩ := exists_support P
  exact ⟨Real.exp R, fun z hz => pseis_eq_zero_of_im P hR hz⟩

theorem measurable_pseis (P : Profile) : Measurable (pseis P) := by
  refine measurable_of_tendsto_metrizable' (u := (atTop : Filter (Finset W)))
    (f := fun s z => ∑ g ∈ s, halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z))
    (fun s => Finset.measurable_sum s fun g _ => measurable_term P g) ?_
  refine tendsto_pi_nhds.2 fun z => ?_
  have := (summable_pseis P z).hasSum
  exact this

/-- **`Ψ_P` is bounded on the tile.** -/
theorem norm_pseis_le_tile (P : Profile) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ tile, ‖pseis P z‖ ≤ C := by
  obtain ⟨R, M, -, -, hlow, hhigh, hM, -⟩ := enorm_window P
  obtain ⟨C, hC, hle⟩ := incEis_le_tile (Real.exp_pos (-R)) hlow hhigh hM ENNReal.ofReal_ne_top
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun z hz => ?_⟩
  have h1 : ‖pseis P z‖ₑ ≤ C := by
    refine (enorm_tsum_le_tsum_enorm).trans ?_
    rw [tsum_enorm_term]
    exact hle z hz
  have h2 := ENNReal.toReal_mono hC h1
  rwa [toReal_enorm] at h2

instance : IsFiniteMeasure ((volume : Measure ℍ).restrict tile) :=
  isFiniteMeasure_restrict.2 RH.WaveSystem.TrackC2.volume_tile_ne_top

theorem memLp_pseis (P : Profile) : MemLp (pseis P) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, -, hC⟩ := norm_pseis_le_tile P
  refine MemLp.of_bound (measurable_pseis P).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem RH.BilliardBound.measurableSet_tile] with z hz
  exact hC z hz

/-- **The pseudo-Eisenstein series as an element of `L²(tile)`.** -/
def pseisH (P : Profile) : H := (memLp_pseis P).toLp _

theorem pseisH_ae (P : Profile) : (pseisH P : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] pseis P :=
  (memLp_pseis P).coeFn_toLp

end RH.WaveSystem.TrackD1
