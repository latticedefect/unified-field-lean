import Vendor.Whole.Dec30.WaveSystem.TrackA.CuspDecay
import Vendor.Whole.Dec30.WaveSystem.HalfPoint
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Truncation
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Waves
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Area
import Vendor.P2M.Theorems.Thm_Zeta23_paperFT_ofReal_eq_fourier

/-!
# Track L2 (L6b), module 1: wave packets of Eisenstein series on the critical line are square-integrable

Wave plan `dag/plans/2026-12-30_wave_system.md`, section "L6: Selberg's even count", step L6b. Tom, 2026-12-30: "Build it:
Truncated Laplacian on the even sector, box bracketing, minus φ's winding: infinitely many even cusp forms".

## Found table (Track L2 as a whole; searched before any Lean)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake .lake/ym_gap` by the objects: `eisTransform`,
`eisCoeff`, `eisT`, `Hc`, `cusp`, `pseis`, `pseisS`, `plancherel_pseis`, `inner_Es_pseis`, `wave packet`, `packet`,
`∫ t, g t * E`, `incomplete Eisenstein`, `Roelcke`, `green_test`, `cut_parts`, `Neu`, `green2_trunc`, `lap_pseisS`,
`eisTransform_lap`, `paperFT`, `fourierTransformₗᵢ`, `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `cusp_bound_eis`,
`continuousOn_eisStar_all`, `mp_xy`, `integral_tile`, `lintegral_tile`.

| file | name | statement | how used |
|---|---|---|---|
| `WaveSystem/TrackE1/Transform.lean` | `Hc`, `L2`, **`eisTransform : Hc →ₗᵢ L2`**, `eisTransform_pseis`, `eisTransform_pseis_ae`, `QcL`, `coe_QcL`, `Qv`, `cconst`, **`denseRange_QcL`**, `kap` | the Eisenstein transform, `Ψ_P − c_P·1 ↦ (8π)^{−½} eisT P` | modules 3, 4, 6, 7 |
| `WaveSystem/TrackE1/Decomp.lean` | `Hc`, `mem_Hc`, **`Hc_orth_cusp`**, `Kc` | `L² = ℂ1 ⊕ Hc ⊕ cusp`, pairwise orthogonal | module 3 (the cusp part of a packet pairs to zero) |
| `WaveSystem/TrackE1/Constants.lean` | `Qv`, `cconst`, `inner_oneH_Qv`, **`norm_sq_Qv_le`** (`‖Q P‖² ≤ ∫ ‖k‖² e^{−u}`), `wt`, `shift`, `hhat_shift_one`, `wt_shift` | the mean-free pseudo-Eisenstein vectors and the weight bound | module 6 |
| `WaveSystem/TrackE1/Range.lean` | `range_eisTransform`, `Sym`, `Jop`, `eisT_neg` | the range is the symmetric subspace | read; the density in module 6 is proved inside `Hc` instead |
| `WaveSystem/TrackE2/Join.lean`, `Smooth.lean`, `Lattice.lean` | `pseisS`, `C2_pseisS`, **`lap_pseisS`**, `pseisS_smul`, `pseisH_ae_pseisS`, `toLp_lap_pseisS` | `ΔΨ_P = Ψ_{P.lap}` pointwise and in `L²` | module 7 (Green against `Ψ_P`) |
| `WaveSystem/ContinuousSpectrum.lean` | **`eisTransform_lap`**, `cconst_lap`, `Qv_lap`, `QcL_eq` | `𝓔(ΔΨ_P) = (¼ + t²) 𝓔(Ψ_P − c_P)` | module 7 |
| `WaveSystem/TrackE2/Transform.lean` | `eisT_lap`, `hhat_lap_one`, **`plancherel_lap`** | `⟪Ψ_g, Ψ_{h.lap}⟫ = (1/8π) ∫ (¼ + t²) eisT_h conj eisT_g` | module 7 |
| `WaveSystem/Plancherel.lean` | `plancherel_pseis`, `eisCoeff`, `eisCoeff_eq`, **`cusp`** | `κ`: `‖Ψ_P − c_P‖² = (1/8π) ∫ ‖eisT P‖² = (1/2π) ∫ ‖eisCoeff P‖²` | normalisation of `F` (module 4) |
| `WaveSystem/TrackD1/Inner.lean` | **`inner_Es_pseis`** (`∫_tile conj E(·, ½ + it) Ψ_P = ½ eisT P t`, `t ≠ 0`), `oneH`, `inner_one_pseis` | the transform of `Ψ_P` as a pairing | module 2 |
| `WaveSystem/TrackD1/Pseis.lean` | `pseis`, `pseisH`, `pseisH_ae`, `measurable_pseis`, **`norm_pseis_le_tile`**, **`exists_pseis_eq_zero`** | `Ψ_P` bounded on the tile, zero high in the cusp | module 2 (Fubini) |
| `WaveSystem/TrackA/CuspDecay.lean` | **`cusp_bound_eis`** | `‖E(z, s) − y^s − φ(s) y^{1−s}‖ ≤ C √y e^{−2πy}/‖Λ(2s)‖`, `y ≥ 1`, uniform on strips | here: the packet's cusp expansion |
| `WaveSystem/HalfPoint.lean` | **`continuousOn_eisStar_all`** | `(z, s) ↦ E*(z, s)` continuous on `ℍ × (ℂ \ {0, 1})` | here: joint continuity on the line |
| `WaveSystem/EisensteinLine.lean` | `eisCont`, **`lambda_line_ne`** | `E = E*/Λ(2s)`; `Λ(1 + 2it) ≠ 0` | here |
| `WaveSystem/TrackC2/Symmetry.lean` | `Es`, `Es_coe` | `E(w, s)` on `ℂ` | modules 2, 4 |
| `WaveSystem/TrackC2/Truncation.lean` | `sqrt_mul_exp_le_one` | `√y e^{−2πy} ≤ 1` for `y ≥ 1` | here |
| `WaveSystem/TrackD1/Mellin.lean` | `ofReal_cpow_eq_exp` | `y^w = e^{w log y}` | here |
| `WaveSystem/TrackD1/Inner.lean` | `integrableOn_Ioi_comp_exp` (its proof) | the substitution `y = e^u` | here (`integrableOn_Ioi_comp_exp_real`) |
| `Vendor/P2M/Theorems/Thm_Zeta23_paperFT_ofReal_eq_fourier.lean` | **`Zeta23.paperFT_ofReal_eq_fourier`** | `∫ f(u) e^{isu} du = 𝓕 f (−s/2π)` | here: the packet's constant term is a Fourier transform |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Waves.lean` | `xy`, `hypA`, **`mp_xy`**, `integral_tile` | the tile in coordinates, `dx dy / y²` | here, modules 2, 7 |
| `WaveSystem/TrackL1/TestSpace.lean` | `tvec`, `coeFn_tvec`, `cut`, `md`, `mx`, `my`, `modeSet`, `inBoxes`, `tenergy`, **`green_test`**, `tsupport_cut_table`, `hasCompactSupport_cut`, `continuous_cut_md`, `even_test_space_below_one` | the test functions of L6a | modules 2, 4, 7 |
| `WaveSystem/TrackC2/GreenNeumann.lean` | `Neu`, `neu_of_sym`, `fv`, `ftc_Ioo`, `arc_comb`, `arc_subst` (pattern), `integral_dX`, `integral_dY` (pattern), `sqrt_pos_of_half`, `continuousOn_arc`, `integrableOn_arc`, `integrableOn_top` | Green's second identity with Neumann walls | module 5: the first identity, same slicing |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, **`inner_eq`** | `⟪f, g⟫ = ∫_tile G conj F` | throughout |
| Mathlib | **`Lp.fourierTransformₗᵢ`** (via `SchwartzMap.memLp`), `HasCompactSupport.toSchwartzMap`, `SchwartzMap.fourier_coe`, **`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`**, `ContinuousLinearMap.adjoint`, `continuous_parametric_integral_of_continuous`, `integral_integral_swap`, `integrable_withDensity_iff`, `Integrable.mul_prod`, `MemLp.comp_measurePreserving`, `Complex.analyticAt_iff_eventually_differentiableAt` | | modules 1 to 7 |

**Not found anywhere** (all folders, by every name and formula above): a wave packet `∫ g(t) E(·, ½ + it) dt` and its square
integrability; the adjoint of `eisTransform`; the Eisenstein transform of a compactly supported function as the pairing
`⟪E(·, ½ + it), f⟫`; Green's first identity with Neumann walls on the table; the density of `Δ` applied to the
pseudo-Eisenstein series; any energy inequality on the spectral side for compactly supported functions. The new work is the join.

## Here (module 1)

* `eL z t = E(z, ½ + it)`; **`continuousOn_eL`**: jointly continuous on `ℍ × (ℝ \ {0})`.
* `LineTest`: a real test function on the line, smooth, compactly supported, vanishing near `t = 0`; `continuous_gmul`,
  **`continuous_gE`**: `g(t) E(z, ½ + it)` is continuous on `ℍ × ℝ`.
* **`pk T z = ∫ g(t) E(z, ½ + it) dt`**, the wave packet; `continuous_pk`.
* `Phi1`, `Phi2`, `ctPk y = √y (Φ₁(log y) + Φ₂(log y))`: the packet's constant term, `Φ₁(u) = ∫ g(t) e^{iut} dt`,
  `Φ₂(u) = ∫ g(t) φ(½ + it) e^{−iut} dt`; **`integrable_norm_sq_Phi`**: `|Φ₁ + Φ₂|²` is integrable (they are Fourier transforms of
  smooth compactly supported functions; `t ↦ φ(½ + it)` is smooth off `0`, `contDiffAt_phi_line`).
* **`norm_pk_sub_ct_le`**: high in the cusp the packet is its constant term up to a bounded error.
* **`memLp_pk`**: `W_g ∈ L²(tile)`.

**What it teaches.** A single Eisenstein series is not square-integrable: its constant term `y^{½ + it}` has `|·|² = y`, and
`∫^∞ y dy/y² = ∞`. Averaging over a band of spectral parameters turns the constant term into `√y` times a Fourier transform in the
log-height, which decays; the logarithmic divergence becomes `∫ |ĝ(u)|² du < ∞`, Plancherel on the line. This is why the
continuous spectrum carries `L²` only as wave packets, and why its measure is `dt`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real ContDiff FourierTransform ENNReal
open RH.BilliardBound (tile table measurableSet_tile)
open RH.Paths.Scattering (eisStar phi)

/-! ## 1. The Eisenstein series on the critical line -/

/-- `E(z, ½ + it)`. -/
def eL (z : ℍ) (t : ℝ) : ℂ := RH.WaveSystem.eisCont z (1 / 2 + t * I)

theorem Es_eq_eL (z : ℍ) (t : ℝ) : RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z = eL z t :=
  RH.WaveSystem.TrackC2.Es_coe _ z

theorem line_ne_zero (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem line_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem line_ne_half {t : ℝ} (ht : t ≠ 0) : (1 / 2 + (t : ℂ) * I) ≠ 1 / 2 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

theorem two_line_ne_zero (t : ℝ) : 2 * (1 / 2 + (t : ℂ) * I) ≠ 0 := mul_ne_zero two_ne_zero (line_ne_zero t)

theorem two_line_ne_one {t : ℝ} (ht : t ≠ 0) : 2 * (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

/-- `t ↦ Λ(1 + 2it)` is continuous off `0`. -/
theorem continuousAt_lam {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun t : ℝ => completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))) t := by
  have hd := differentiableAt_completedZeta (two_line_ne_zero t) (two_line_ne_one ht)
  exact ContinuousAt.comp (g := completedRiemannZeta) (f := fun t : ℝ => 2 * (1 / 2 + (t : ℂ) * I))
    hd.continuousAt (Continuous.continuousAt (by fun_prop))

/-- **`(z, t) ↦ E(z, ½ + it)` is continuous on `ℍ × (ℝ \ {0})`.** -/
theorem continuousOn_eL : ContinuousOn (fun q : ℍ × ℝ => eL q.1 q.2) (univ ×ˢ {t : ℝ | t ≠ 0}) := by
  have h1 : ContinuousOn (fun q : ℍ × ℝ => eisStar q.1 (1 / 2 + q.2 * I)) univ := by
    refine RH.WaveSystem.continuousOn_eisStar_all.comp (f := fun q : ℍ × ℝ => (q.1, (1 / 2 : ℂ) + q.2 * I))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro q _
    refine ⟨trivial, ?_⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨line_ne_zero q.2, line_ne_one q.2⟩
  intro q hq
  have h2 : ContinuousAt (fun q : ℍ × ℝ => completedRiemannZeta (2 * (1 / 2 + (q.2 : ℂ) * I))) q :=
    ContinuousAt.comp (g := fun t : ℝ => completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I)))
      (continuousAt_lam hq.2) continuous_snd.continuousAt
  have h3 := (h1 q trivial).div h2.continuousWithinAt (RH.WaveSystem.lambda_line_ne q.2)
  exact h3.mono (subset_univ _)

theorem continuousAt_eL {z : ℍ} {t : ℝ} (ht : t ≠ 0) : ContinuousAt (fun q : ℍ × ℝ => eL q.1 q.2) (z, t) :=
  continuousOn_eL.continuousAt ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds ⟨trivial, ht⟩)

/-! ## 2. Test functions on the line -/

/-- **A test function on the line**: real, smooth, compactly supported, vanishing near `t = 0`. -/
structure LineTest where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  away : tsupport g ⊆ {t : ℝ | t ≠ 0}

namespace LineTest

variable (T : LineTest)

theorem continuous : Continuous T.g := T.smooth.continuous

theorem eventually_zero : ∀ᶠ t in 𝓝 (0 : ℝ), T.g t = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport T.g := fun h => T.away h rfl
  exact notMem_tsupport_iff_eventuallyEq.1 h0

theorem g_zero : T.g 0 = 0 := T.eventually_zero.self_of_nhds

theorem ne_zero_of_g_ne {t : ℝ} (h : T.g t ≠ 0) : t ≠ 0 := T.away (subset_tsupport _ h)

end LineTest

/-- **A test function times a function continuous off `0` is continuous.** -/
theorem continuous_gmul (T : LineTest) {h : ℝ → ℂ} (hh : ContinuousOn h {t : ℝ | t ≠ 0}) :
    Continuous fun t => (T.g t : ℂ) * h t := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hz : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 0] fun t => (T.g t : ℂ) * h t := by
      filter_upwards [T.eventually_zero] with s hs
      simp [hs]
    exact continuousAt_const.congr hz
  · have hc : ContinuousAt h t := hh.continuousAt (isOpen_compl_singleton.mem_nhds ht)
    exact (Complex.continuous_ofReal.comp T.continuous).continuousAt.mul hc

theorem hasCompactSupport_gmul (T : LineTest) (h : ℝ → ℂ) : HasCompactSupport fun t => (T.g t : ℂ) * h t :=
  (T.compact.comp_left Complex.ofReal_zero).mul_right

theorem integrable_gmul (T : LineTest) {h : ℝ → ℂ} (hh : ContinuousOn h {t : ℝ | t ≠ 0}) :
    Integrable fun t => (T.g t : ℂ) * h t :=
  (continuous_gmul T hh).integrable_of_hasCompactSupport (hasCompactSupport_gmul T h)

/-- **`g(t) E(z, ½ + it)` is continuous on `ℍ × ℝ`.** -/
theorem continuous_gE (T : LineTest) : Continuous fun q : ℍ × ℝ => (T.g q.2 : ℂ) * eL q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, t⟩
  by_cases ht : t = 0
  · subst ht
    have h0 : ∀ᶠ q : ℍ × ℝ in 𝓝 (z, 0), T.g q.2 = 0 := (continuous_snd.tendsto (z, (0 : ℝ))).eventually T.eventually_zero
    have hz : (fun _ : ℍ × ℝ => (0 : ℂ)) =ᶠ[𝓝 (z, 0)] fun q : ℍ × ℝ => (T.g q.2 : ℂ) * eL q.1 q.2 := by
      filter_upwards [h0] with q hq
      simp [hq]
    exact continuousAt_const.congr hz
  · exact ((Complex.continuous_ofReal.comp (T.continuous.comp continuous_snd)).continuousAt).mul (continuousAt_eL ht)

theorem continuousOn_eL_left (z : ℍ) : ContinuousOn (fun t => eL z t) {t : ℝ | t ≠ 0} := fun t ht =>
  (ContinuousAt.comp (g := fun q : ℍ × ℝ => eL q.1 q.2) (f := fun t : ℝ => (z, t)) (continuousAt_eL ht)
    (Continuous.continuousAt (by fun_prop))).continuousWithinAt

/-! ## 3. The wave packet -/

/-- **The wave packet** `W_g(z) = ∫ g(t) E(z, ½ + it) dt`. -/
def pk (T : LineTest) (z : ℍ) : ℂ := ∫ t : ℝ, (T.g t : ℂ) * eL z t

theorem pk_eq_setIntegral (T : LineTest) (z : ℍ) : pk T z = ∫ t in tsupport T.g, (T.g t : ℂ) * eL z t := by
  rw [pk, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport ht, Complex.ofReal_zero, zero_mul]

/-- **The packet is continuous.** -/
theorem continuous_pk (T : LineTest) : Continuous (pk T) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    (f := fun (z : ℍ) (t : ℝ) => (T.g t : ℂ) * eL z t) (continuous_gE T) T.compact
  refine h.congr fun z => ?_
  rw [pk_eq_setIntegral]

/-! ## 4. `φ` on the line, and the packet's constant term as a Fourier transform -/

/-- `φ` is holomorphic near every point `½ + it`, `t ≠ 0`. -/
theorem eventually_differentiableAt_phi {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ s in 𝓝 (1 / 2 + (t : ℂ) * I), DifferentiableAt ℂ phi s := by
  have hc1 : ContinuousAt (fun s : ℂ => 2 * s - 1) (1 / 2 + (t : ℂ) * I) := by fun_prop
  have hc2 : ContinuousAt (fun s : ℂ => 2 * s) (1 / 2 + (t : ℂ) * I) := by fun_prop
  have hv : 2 * (1 / 2 + (t : ℂ) * I) - 1 = (2 * t : ℝ) * I := by push_cast; ring
  have n1 : 2 * (1 / 2 + (t : ℂ) * I) - 1 ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero ht) I_ne_zero
  have n2 : 2 * (1 / 2 + (t : ℂ) * I) - 1 ≠ 1 := by
    rw [hv]
    intro h
    have := congrArg Complex.re h
    simp at this
  have hΛ : ContinuousAt (fun s : ℂ => completedRiemannZeta (2 * s)) (1 / 2 + (t : ℂ) * I) :=
    ContinuousAt.comp (g := completedRiemannZeta) (f := fun s : ℂ => 2 * s)
      (differentiableAt_completedZeta (two_line_ne_zero t) (two_line_ne_one ht)).continuousAt hc2
  filter_upwards [hc1.eventually_ne n1, hc1.eventually_ne n2, hc2.eventually_ne (two_line_ne_zero t),
    hc2.eventually_ne (two_line_ne_one ht), hΛ.eventually_ne (RH.WaveSystem.lambda_line_ne t)] with s h1 h2 h3 h4 h5
  have hA : DifferentiableAt ℂ (fun s : ℂ => completedRiemannZeta (2 * s - 1)) s :=
    DifferentiableAt.comp (g := completedRiemannZeta) (f := fun s : ℂ => 2 * s - 1) s
      (differentiableAt_completedZeta h1 h2) (by fun_prop)
  have hB : DifferentiableAt ℂ (fun s : ℂ => completedRiemannZeta (2 * s)) s :=
    DifferentiableAt.comp (g := completedRiemannZeta) (f := fun s : ℂ => 2 * s) s
      (differentiableAt_completedZeta h3 h4) (by fun_prop)
  exact hA.div hB h5

/-- **`t ↦ φ(½ + it)` is smooth off `0`.** -/
theorem contDiffAt_phi_line {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ => phi (1 / 2 + (t : ℂ) * I)) t := by
  have ha : AnalyticAt ℂ phi (1 / 2 + (t : ℂ) * I) :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (eventually_differentiableAt_phi ht)
  have h2 : ContDiffAt ℝ ∞ phi (1 / 2 + (t : ℂ) * I) := ha.contDiffAt.restrict_scalars ℝ
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact ContDiffAt.comp (g := phi) (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) t h2 h3.contDiffAt

theorem continuousOn_phi_line : ContinuousOn (fun t : ℝ => phi (1 / 2 + (t : ℂ) * I)) {t : ℝ | t ≠ 0} :=
  fun _ ht => (contDiffAt_phi_line ht).continuousAt.continuousWithinAt

/-- The test function as a complex function. -/
def gC (T : LineTest) : ℝ → ℂ := fun t => (T.g t : ℂ)

/-- The test function times `φ(½ + it)`. -/
def gPhi (T : LineTest) : ℝ → ℂ := fun t => (T.g t : ℂ) * phi (1 / 2 + (t : ℂ) * I)

theorem contDiff_gC (T : LineTest) : ContDiff ℝ ∞ (gC T) := Complex.ofRealCLM.contDiff.comp T.smooth

theorem hasCompactSupport_gC (T : LineTest) : HasCompactSupport (gC T) := T.compact.comp_left Complex.ofReal_zero

theorem contDiff_gPhi (T : LineTest) : ContDiff ℝ ∞ (gPhi T) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hz : gPhi T =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [T.eventually_zero] with s hs
      simp [gPhi, hs]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact (contDiff_gC T).contDiffAt.mul (contDiffAt_phi_line ht)

theorem hasCompactSupport_gPhi (T : LineTest) : HasCompactSupport (gPhi T) := hasCompactSupport_gmul T _

/-- The Schwartz map of `g`. -/
def S1 (T : LineTest) : SchwartzMap ℝ ℂ := (hasCompactSupport_gC T).toSchwartzMap (contDiff_gC T)

/-- The Schwartz map of `g φ(½ + i·)`. -/
def S2 (T : LineTest) : SchwartzMap ℝ ℂ := (hasCompactSupport_gPhi T).toSchwartzMap (contDiff_gPhi T)

/-- `Φ₁(u) = ∫ g(t) e^{iut} dt`. -/
def Phi1 (T : LineTest) (u : ℝ) : ℂ := Zeta23.paperFT (gC T) u

/-- `Φ₂(u) = ∫ g(t) φ(½ + it) e^{−iut} dt`. -/
def Phi2 (T : LineTest) (u : ℝ) : ℂ := Zeta23.paperFT (gPhi T) ((-u : ℝ) : ℂ)

theorem Phi1_eq (T : LineTest) (u : ℝ) : Phi1 T u = 𝓕 (S1 T) ((-(2 * π)⁻¹) * u) := by
  have hc : (⇑(S1 T) : ℝ → ℂ) = gC T := rfl
  rw [Phi1, Zeta23.paperFT_ofReal_eq_fourier, SchwartzMap.fourier_coe, hc,
    show -u / (2 * π) = -(2 * π)⁻¹ * u by ring]

theorem Phi2_eq (T : LineTest) (u : ℝ) : Phi2 T u = 𝓕 (S2 T) ((2 * π)⁻¹ * u) := by
  have hc : (⇑(S2 T) : ℝ → ℂ) = gPhi T := rfl
  rw [Phi2, Zeta23.paperFT_ofReal_eq_fourier, SchwartzMap.fourier_coe, hc,
    show -(-u) / (2 * π) = (2 * π)⁻¹ * u by ring]

theorem integrable_norm_sq_fourier (S : SchwartzMap ℝ ℂ) {R : ℝ} (hR : R ≠ 0) :
    Integrable fun u : ℝ => ‖𝓕 S (R * u)‖ ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm (𝓕 S).continuous.aestronglyMeasurable).1 ((𝓕 S).memLp 2)
  exact h.comp_mul_left' hR

/-- **`|Φ₁ + Φ₂|²` is integrable on the line.** -/
theorem integrable_norm_sq_Phi (T : LineTest) : Integrable fun u : ℝ => ‖Phi1 T u + Phi2 T u‖ ^ 2 := by
  have h1 := integrable_norm_sq_fourier (S1 T) (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero])
  have h2 := integrable_norm_sq_fourier (S2 T) (R := (2 * π)⁻¹) (by simp [Real.pi_ne_zero])
  refine ((h1.add h2).const_mul 2).mono' ?_ (ae_of_all _ fun u => ?_)
  · simp_rw [Phi1_eq, Phi2_eq]
    exact (((𝓕 (S1 T)).continuous.comp (continuous_const.mul continuous_id)).add
      ((𝓕 (S2 T)).continuous.comp (continuous_const.mul continuous_id))).norm.pow 2 |>.aestronglyMeasurable
  · rw [Phi1_eq, Phi2_eq, Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    have h3 := norm_add_le (𝓕 (S1 T) (-(2 * π)⁻¹ * u)) (𝓕 (S2 T) ((2 * π)⁻¹ * u))
    have h0 := norm_nonneg (𝓕 (S1 T) (-(2 * π)⁻¹ * u) + 𝓕 (S2 T) ((2 * π)⁻¹ * u))
    have h4 := pow_le_pow_left₀ h0 h3 2
    nlinarith [sq_nonneg (‖𝓕 (S1 T) (-(2 * π)⁻¹ * u)‖ - ‖𝓕 (S2 T) ((2 * π)⁻¹ * u)‖)]

theorem continuous_Phi (T : LineTest) : Continuous fun u : ℝ => Phi1 T u + Phi2 T u := by
  simp_rw [Phi1_eq, Phi2_eq]
  exact ((𝓕 (S1 T)).continuous.comp (continuous_const.mul continuous_id)).add
    ((𝓕 (S2 T)).continuous.comp (continuous_const.mul continuous_id))

/-- **The packet's constant term**: `√y (Φ₁(log y) + Φ₂(log y))`. -/
def ctPk (T : LineTest) (y : ℝ) : ℂ := (Real.sqrt y : ℂ) * (Phi1 T (Real.log y) + Phi2 T (Real.log y))

theorem cpow_eq_exp' {y : ℝ} (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w = cexp (w * Real.log y) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]

theorem cpow_line {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (y : ℂ) ^ (1 / 2 + (t : ℂ) * I) = (Real.sqrt y : ℂ) * cexp (I * (Real.log y : ℂ) * t) := by
  rw [cpow_eq_exp' hy, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cpow_line' {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (y : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)) = (Real.sqrt y : ℂ) * cexp (I * ((-Real.log y : ℝ) : ℂ) * t) := by
  rw [cpow_eq_exp' hy, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The two waves `y^s + φ(s) y^{1−s}` at `s = ½ + it`. -/
def ctl (y t : ℝ) : ℂ :=
  (y : ℂ) ^ (1 / 2 + (t : ℂ) * I) + phi (1 / 2 + (t : ℂ) * I) * (y : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I))

theorem gmul_ctl {T : LineTest} {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (T.g t : ℂ) * ctl y t = (Real.sqrt y : ℂ) * (gC T t * cexp (I * (Real.log y : ℂ) * t)) +
      (Real.sqrt y : ℂ) * (gPhi T t * cexp (I * ((-Real.log y : ℝ) : ℂ) * t)) := by
  rw [ctl, cpow_line hy, cpow_line' hy, gC, gPhi]
  ring

theorem integrable_fourier_integrand {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (a : ℝ) :
    Integrable fun t : ℝ => f t * cexp (I * (a : ℂ) * t) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right

theorem integrable_gmul_ctl (T : LineTest) {y : ℝ} (hy : 0 < y) : Integrable fun t => (T.g t : ℂ) * ctl y t := by
  simp_rw [gmul_ctl hy]
  exact ((integrable_fourier_integrand (contDiff_gC T).continuous (hasCompactSupport_gC T) _).const_mul _).add
    ((integrable_fourier_integrand (contDiff_gPhi T).continuous (hasCompactSupport_gPhi T) _).const_mul _)

/-- **The constant term of the packet**: `∫ g(t) (y^{½+it} + φ(½+it) y^{½−it}) dt = √y (Φ₁(log y) + Φ₂(log y))`. -/
theorem integral_gmul_ctl (T : LineTest) {y : ℝ} (hy : 0 < y) : ∫ t, (T.g t : ℂ) * ctl y t = ctPk T y := by
  simp_rw [gmul_ctl hy]
  rw [integral_add ((integrable_fourier_integrand (contDiff_gC T).continuous (hasCompactSupport_gC T) _).const_mul _)
    ((integrable_fourier_integrand (contDiff_gPhi T).continuous (hasCompactSupport_gPhi T) _).const_mul _),
    integral_const_mul, integral_const_mul, ctPk, Phi1, Phi2, mul_add]
  rfl

/-! ## 5. High in the cusp the packet is its constant term up to a bounded error -/

/-- **The cusp error of the packet is bounded**: `‖W_g(z) − √y (Φ₁ + Φ₂)(log y)‖ ≤ M` for `y ≥ 1`. -/
theorem norm_pk_sub_ct_le (T : LineTest) : ∃ M : ℝ, ∀ z : ℍ, 1 ≤ z.im → ‖pk T z - ctPk T z.im‖ ≤ M := by
  obtain ⟨C, hC, hb⟩ := RH.WaveSystem.TrackA.cusp_bound_eis (1 / 2) (1 / 2)
  set h : ℝ → ℂ := fun t => (completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I)))⁻¹ with hh_def
  have hh : ContinuousOn h {t : ℝ | t ≠ 0} := fun t ht =>
    ((continuousAt_lam ht).inv₀ (RH.WaveSystem.lambda_line_ne t)).continuousWithinAt
  refine ⟨C * ∫ t, ‖(T.g t : ℂ) * h t‖, fun z hz => ?_⟩
  have hy : 0 < z.im := z.im_pos
  rw [← integral_gmul_ctl T hy, pk,
    ← integral_sub (integrable_gmul T (continuousOn_eL_left z)) (integrable_gmul_ctl T hy),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_gmul T hh).norm.const_mul C) (ae_of_all _ fun t => ?_)
  by_cases hg : T.g t = 0
  · simp [hg]
  have ht := T.ne_zero_of_g_ne hg
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have key := hb z hz (1 / 2 + t * I) hre.ge hre.le (line_ne_zero t) (line_ne_half ht) (line_ne_one t)
    (RH.WaveSystem.lambda_line_ne t)
  have hse := RH.WaveSystem.TrackC2.sqrt_mul_exp_le_one hz
  rw [← mul_sub, norm_mul, norm_mul]
  have e : eL z t - ctl z.im t = eisStar z (1 / 2 + t * I) / completedRiemannZeta (2 * (1 / 2 + t * I)) -
      ((z.im : ℂ) ^ (1 / 2 + (t : ℂ) * I) + phi (1 / 2 + t * I) * (z.im : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I))) := rfl
  rw [e]
  have hn : ‖h t‖ = ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖⁻¹ := by rw [hh_def, norm_inv]
  rw [hn]
  have hpos : 0 < ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖ := norm_pos_iff.2 (RH.WaveSystem.lambda_line_ne t)
  have h1 : C * Real.sqrt z.im * Real.exp (-(2 * π) * z.im) / ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖ ≤
      C * ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖⁻¹ := by
    rw [show C * Real.sqrt z.im * Real.exp (-(2 * π) * z.im) / ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖ =
      C * (Real.sqrt z.im * Real.exp (-(2 * π) * z.im)) * ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hse) (inv_nonneg.2 hpos.le)
  calc ‖(T.g t : ℂ)‖ * ‖eisStar z (1 / 2 + t * I) / completedRiemannZeta (2 * (1 / 2 + t * I)) -
        ((z.im : ℂ) ^ (1 / 2 + (t : ℂ) * I) + phi (1 / 2 + t * I) * (z.im : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)))‖
      ≤ ‖(T.g t : ℂ)‖ * (C * ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖⁻¹) :=
        mul_le_mul_of_nonneg_left (key.trans h1) (norm_nonneg _)
    _ = C * (‖(T.g t : ℂ)‖ * ‖completedRiemannZeta (2 * (1 / 2 + (t : ℂ) * I))‖⁻¹) := by ring

/-! ## 6. The packet is square-integrable on the tile -/

/-- The substitution `y = e^u` for real integrands (the proof of `TrackD1.integrableOn_Ioi_comp_exp`). -/
theorem integrableOn_Ioi_comp_exp_real (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔ Integrable fun u : ℝ => Real.exp u • g (Real.exp u) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp] at h
  rw [h, IntegrableOn, Measure.restrict_univ]
  simp only [abs_of_pos (Real.exp_pos _)]

/-- The packet's constant term above height `1`. -/
def ctAbove (T : LineTest) (y : ℝ) : ℂ := if 1 ≤ y then ctPk T y else 0

/-- `|ct|²/y²`, the density of the constant term's mass, as a function of the height. -/
def kct (T : LineTest) (y : ℝ) : ℝ := ‖ctAbove T y‖ ^ 2 * (y ^ 2)⁻¹

theorem kct_exp (T : LineTest) (u : ℝ) :
    Real.exp u • kct T (Real.exp u) = (Ici (0 : ℝ)).indicator (fun u => ‖Phi1 T u + Phi2 T u‖ ^ 2) u := by
  have hE := Real.exp_pos u
  by_cases hu : 0 ≤ u
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    rw [indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu), kct, ctAbove, if_pos h1, ctPk, Real.log_exp, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hE.le, smul_eq_mul]
    field_simp
  · have h1 : ¬ 1 ≤ Real.exp u := not_le.2 (Real.exp_lt_one_iff.2 (not_le.1 hu))
    rw [indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu), kct, ctAbove, if_neg h1, smul_eq_mul]
    simp

theorem integrable_kct (T : LineTest) : Integrable (kct T) := by
  have hzero : ∀ y : ℝ, y ∈ Iic (0 : ℝ) → (fun _ : ℝ => (0 : ℝ)) y = kct T y := fun y hy => by
    have : ¬ 1 ≤ y := by have := mem_Iic.1 hy; linarith
    simp [kct, ctAbove, this]
  have h1 : IntegrableOn (kct T) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_exp_real]
    simp_rw [kct_exp]
    exact (integrable_norm_sq_Phi T).indicator measurableSet_Ici
  have h2 : IntegrableOn (kct T) (Iic 0) := integrableOn_zero.congr_fun hzero measurableSet_Iic
  have h3 := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at h3

theorem measurable_ctAbove (T : LineTest) : Measurable (ctAbove T) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.mul
    ((continuous_Phi T).measurable.comp Real.measurable_log)

/-- **The constant term of the packet above height `1` is square-integrable on the tile.** -/
theorem memLp_ctAbove (T : LineTest) :
    MemLp (fun z : ℍ => ctAbove T z.im) 2 ((volume : Measure ℍ).restrict tile) := by
  have hae : AEStronglyMeasurable (fun p : ℝ × ℝ => ctAbove T p.2) RH.GravityLaw.WeylLaw.hypA :=
    ((measurable_ctAbove T).comp measurable_snd).aestronglyMeasurable
  have hm : MemLp (fun p : ℝ × ℝ => ctAbove T p.2) 2 RH.GravityLaw.WeylLaw.hypA := by
    refine (memLp_two_iff_integrable_sq_norm hae).2 ?_
    rw [RH.GravityLaw.WeylLaw.hypA, integrable_withDensity_iff RH.GravityLaw.WeylLaw.measurable_dens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hI : Integrable ((Ioo (0 : ℝ) (1 / 2)).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const measure_Ioo_lt_top.ne)
    have hD : Integrable (fun p : ℝ × ℝ => (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) p.1 * kct T p.2)
        (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact hI.mul_prod (integrable_kct T)
    refine (hD.restrict (s := table)).congr ?_
    filter_upwards [ae_restrict_mem RH.BilliardBound.measurableSet_table] with p hp
    rw [indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hp.1, hp.2.1⟩), one_mul, kct,
      ENNReal.toReal_ofReal (by positivity)]
  exact hm.comp_measurePreserving RH.GravityLaw.WeylLaw.mp_xy

/-- `p ↦ p₁ + i p₂` into the half plane is continuous on `p₂ > 0`. -/
theorem continuousOn_ofComplex_pt :
    ContinuousOn (fun p : ℝ × ℝ => ofComplex ((p.1 : ℂ) + p.2 * I)) {p | 0 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict, UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
  have e : ∀ q : {p : ℝ × ℝ | 0 < p.2},
      (UpperHalfPlane.coe ∘ ({p : ℝ × ℝ | 0 < p.2}.domRestrict fun p : ℝ × ℝ => ofComplex ((p.1 : ℂ) + p.2 * I))) q =
        (q.1.1 : ℂ) + q.1.2 * I := by
    intro q
    have hq : 0 < q.1.2 := q.2
    simp only [Function.comp_apply, Set.domRestrict_apply]
    rw [ofComplex_apply_of_im_pos (by simpa using hq)]
  rw [funext e]
  fun_prop

theorem ofComplex_re_im (z : ℍ) : ofComplex ((z.re : ℂ) + z.im * I) = z := by
  rw [show ((z.re : ℂ) + z.im * I) = (z : ℂ) from Complex.re_add_im (z : ℂ), ofComplex_apply]

/-- Points of the tile lie in `|x| ≤ ½`, `y ≥ ½`. -/
theorem tile_box {z : ℍ} (hz : z ∈ tile) : |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply] at h3
  have e1 : (z : ℂ).re = z.re := rfl
  have e2 : (z : ℂ).im = z.im := rfl
  rw [e1, e2] at h3
  refine ⟨abs_le.2 ⟨by linarith, h2.le⟩, ?_⟩
  nlinarith [z.im_pos]

theorem volume_tile_ne_top : (volume : Measure ℍ) tile ≠ ⊤ := by
  rw [RH.GravityLaw.WeylLaw.area_tile]; exact ENNReal.ofReal_ne_top

instance : IsFiniteMeasure ((volume : Measure ℍ).restrict tile) := isFiniteMeasure_restrict.2 volume_tile_ne_top

/-- **The packet is bounded on `|x| ≤ ½`, `½ ≤ y ≤ 1`.** -/
theorem bound_pk_low (T : LineTest) :
    ∃ M : ℝ, ∀ z : ℍ, |z.re| ≤ 1 / 2 → 1 / 2 ≤ z.im → z.im ≤ 1 → ‖pk T z‖ ≤ M := by
  have hK : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => pk T (ofComplex ((p.1 : ℂ) + p.2 * I)))
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) 1) :=
    (continuous_pk T).comp_continuousOn (continuousOn_ofComplex_pt.mono fun p hp => by
      have := hp.2.1
      show 0 < p.2
      linarith)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun z h1 h2 h3 => ?_⟩
  have h := hM (z.re, z.im) ⟨abs_le.1 h1, h2, h3⟩
  rwa [ofComplex_re_im] at h

/-- **The wave packet is square-integrable on the tile.** -/
theorem memLp_pk (T : LineTest) : MemLp (pk T) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨M1, hM1⟩ := bound_pk_low T
  obtain ⟨M2, hM2⟩ := norm_pk_sub_ct_le T
  have hA : MemLp (fun z : ℍ => pk T z - ctAbove T z.im) 2 ((volume : Measure ℍ).restrict tile) := by
    refine MemLp.of_bound ((continuous_pk T).aestronglyMeasurable.sub (memLp_ctAbove T).1) (max M1 M2) ?_
    filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
    obtain ⟨hb1, hb2⟩ := tile_box hz
    by_cases h1 : 1 ≤ z.im
    · rw [ctAbove, if_pos h1]
      exact (hM2 z h1).trans (le_max_right _ _)
    · rw [ctAbove, if_neg h1, sub_zero]
      exact (hM1 z hb1 hb2 (le_of_not_ge h1)).trans (le_max_left _ _)
  have e : pk T = (fun z : ℍ => pk T z - ctAbove T z.im) + fun z : ℍ => ctAbove T z.im := by
    funext z
    simp
  rw [e]
  exact hA.add (memLp_ctAbove T)

/-- **The wave packet as an element of `H = L²(tile)`.** -/
def pkH (T : LineTest) : RH.BilliardBound.H := (memLp_pk T).toLp _

theorem pkH_ae (T : LineTest) : (pkH T : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] pk T :=
  (memLp_pk T).coeFn_toLp

end RH.WaveSystem.TrackL2
