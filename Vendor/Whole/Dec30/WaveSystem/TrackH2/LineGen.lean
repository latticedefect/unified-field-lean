import Vendor.Whole.Dec30.WaveSystem.TrackG1.Resonance

/-!
# Wave system, the `⇒` half, Track H2, module 1: G1's contour with the value `φ(s₀)` kept

Plan: `dag/plans/2026-12-30_wave_system.md`, section "The ⇒ half", step 3 and the zero-to-pole translation of step 4.
Tom, 2026-12-30: "Commit, attack ⇒ half". Track H1 does steps 1–2 (an eigenvector of `Z` has outgoing representation
`C · resL s₀`); Track H2 shows that `resL s₀` can satisfy the `K` condition only at `s₀ = 1 − s̄`, `s` a pole of `φ` in the
strip.

## Found-table (tree hits, read before any Lean; Track H2 as a whole)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake .lake/ym_gap` by the objects: `resL`, `resPhi`,
`resF`, `inner_resL`, `res_line_eq`, `dslope`, `psiOne`, `phi_mul_sub_pole`, `inner_expL2`, `integral_exp_Iio`,
`exp_mul_complex_Iic`, `phi_eq_zero`, `phi s = 0`, `zeros of φ`, `isPole_phi`, `1 - starRingEnd`, `Λ_ne_zero`,
`3 / (4 * π)`, `ModularSpectrum`, `surface_mem_K_iff`.

| file | name | statement | how used |
|---|---|---|---|
| `TrackG1/Resonance.lean` | `resPhi` (`= −dslope phiT s₀`), `resF`, **`resPhi_differentiableAt`**, `resF_differentiableAt`, `continuous_resF_line`, `norm_inv_sub_le_re`, `norm_inv_sub_le_im`, `mSc_eq_phiT` | `resPhi s₀ s = (φ(s) − φ(s₀))/(s₀ − s)`, holomorphic on `Re s ≥ ½` off `1` for every `s₀` with `Re s₀ > ½` (no zero needed) | here: the integrand; module 2 |
| `TrackG1/Resonance.lean` | `res_line_eq_line`, **`res_line_eq_zero`**, **`inner_resL_scat`**, **`res_orth_of`** | the contour and the orthogonality when `φ(s₀) = 0`, `Re s₀ < 1` | here: the same proof with `φ(s₀)` kept and `Re s₀ > ½` arbitrary; module 2: the case `φ(s₀) = 0` is the special case |
| `TrackG1/ContourGen.lean` | **`contour_gen`**, `tendsto_horizontal` | `∫_{(σ)} F = 2πA + ∫_{(½)} F` | here, by name |
| `TrackG1/PhiFar.lean` | **`norm_phiT_le_far`**, `Cfar`, `Cfar_nonneg` | `‖φ‖ ≤ Cfar` on `Re s ≥ 3/2` | here (the far line) |
| `TrackG1/Decay.lean` | `reflT`, `hhat_reflT`, `reflT_supp`, **`norm_hhat_le_decay`** | `ĥ_{reflT Q}(s) = ĥ_Q(½ − s)`; decay `e^{−εσ}/(1 + t²)` | here; module 2 |
| `TrackG1/ExpRes.lean` | `resA`, `resFun`, **`resL`**, `coeFn_resL`, `resL_mem_DmL2`, `resL_ne_zero`, `resE`, `memLp_resE`, **`Rf_symm_resL`**, `conj_resA`, **`integral_exp_Iio`** | `resL s₀ = 1_{u<0} e^{(s̄₀ − ½)u}`; `Rf⁻¹ resL = (2π)^{−½}/(a + it)`; `∫_{u<0} e^{bu} = b⁻¹` | modules 2, 3 (the Gram matrix of the `resL`) |
| `TrackG1/Orth.lean` | **`inner_scat_eq_zero_of`**, `inner_expL_profL` | test profiles suffice for `⟪f₀, scat g⟫ = 0` on the constrained incoming space | module 2 (with `f₀ = resL − conj φ(s₀) · scat resL`) |
| `TrackG1/FourierSide.lean` | `profL`, `coeFn_Rf_symm_profL`, `coeFn_MSc`, `sqc_mul_self` | `(Rf⁻¹ k)(x) = (2π)^{−½} ĥ(−ix)` | module 2 |
| `TrackG1/ExpL.lean` | **`expL`**, `expFun`, `coeFn_expL`, `expL_mem_DmL2`, `expL_ne_zero` | `expL = 1_{u<0} e^{u/2}` | modules 3, 4 (`expL = resL 1`) |
| `TrackD2/PhiStrip.lean` | `phiT`, `phiT_of_ne`, `phiT_differentiableAt`, `norm_phiT_line`, `norm_phiT_le`, **`phiT_mul_sub_pole`**, **`psiOne`**, **`psiOne_differentiableAt`** | `φ` holomorphic on `Re ≥ ½` off `1`; `‖φ‖ = 1` on the line; simple pole at `1`, residue `3/π`; `(s − 1)φ(s)` holomorphic at `1` with value `3/π` | here (pole, bounds); module 4 (the limit `s₀ → 1`) |
| `TrackD2/Transform.lean` | `differentiable_hhat`, `norm_hhat_le` | `ĥ` entire, `‖ĥ‖ ≤ C/(1 + t²)` on strips | here |
| `TrackF2/TransRep.lean` | `scat`, `scat_apply`, `Rf`, `MSc`, `outRep_eq_scat` | `scat = Rf ∘ φ(½ + i·) ∘ Rf⁻¹`; `outRep = scat ∘ inRep` | modules 2, 5 |
| `TrackB/HalfLine.lean` | `DmL2`, `mem_DmL2`; `expL2`, `inner_expL2` | `L²(−∞, 0]`; the exponentials on `[0, ∞)` and their Laplace pairing | read: no Gram matrix of half-line exponentials there or anywhere; module 3 computes it |
| `Vendor/Nov01/Scattering.lean` | `phi_one_sub_vendored`, `phi_conj_vendored`, **`Λ_ne_zero_of_one_le_re`**, **`zeta_eq_zero_iff_Λ`**, **`isPole_phi_iff_vendored`**, `isPole_phi_reflect_vendored` | `Λ ≠ 0` on `Re ≥ 1`; in `0 < Re s < ½`: `IsPole φ s ↔ ζ(2s) = 0` | module 5 (zero of `φ` → pole) |
| `Theorems/Thm_RH_Paths_Scattering_isPole_phi_iff.lean` | `isPole_phi_iff` | the same statement | read; the vendored proof is used |
| `Vendor/Nov01/XiConj.lean` | **`completedRiemannZeta_conj_vendored`** | `Λ(s̄) = conj Λ(s)` | module 5 |
| `Definitions/Def_RH_Triangle_Scattering.lean` | `phi`, `IsPole`, `LaxPhillips.IsEigen`, `ModularSpectrum` | `φ(s) = Λ(2s − 1)/Λ(2s)`; the target statement | module 5 states its conclusion in `ModularSpectrum`'s form |
| `Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean` | `eisensteinScattering_residue_one` | `(s − 1)φ(s) → 3/π` | read; reached through D2's `psiOne` |
| `WaveSystem/Resonances.lean` | `surface_isEigen_of_pole`, `resVec` | the `⇐` half: pole ↦ eigenvalue | read: H2 is its converse at the level of `resL` |
| `TrackG2/Surface.lean` | `surface_mem_K_iff`, `expL_eq_trackG1` | `x ∈ K ↔ outRep x ∈ DmL2 ∧ inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ` | module 5 (the bridge from `K` data to the orthogonality) |

**Not found anywhere** (all folders, by every name and formula above): `⟪resL s₀, scat g⟫ = φ(s₀)⟪resL s₀, g⟫` with
`φ(s₀) ≠ 0` allowed; the Gram matrix `⟪resL a, resL b⟫ = (a + b̄ − 1)⁻¹`; any statement that `scat` does not keep
`L²(−∞, 0] ∩ expLᗮ`; the map from a zero `s₀` of `φ` right of `½` to the pole `1 − s̄₀`. The new work is the join.

## Here (module 1)

* `resPhi_eq_gen`: `resPhi s₀ s = (φ(s) − φ(s₀))/(s₀ − s)` off `s₀`, with no zero of `φ` assumed.
* Bounds on the far line (`norm_resPhi_far`), the critical line (`norm_resPhi_half`) and the horizontal edges
  (`norm_resPhi_horiz`); `resF_pole`: `resF` has no residue at `1` when `ĥ_g(1) = 0`.
* **`res_line_eq_line_gen`**, **`res_line_eq_zero_gen`**: for every `s₀` with `Re s₀ > ½`, `s₀ ≠ 1`, and `k_g` on
  `[0, ∞)` with `ĥ_g(1) = 0`: `∫ (φ(½+it) − φ(s₀))/(s₀ − ½ − it) · ĥ_g(½+it) dt = 0`. G1's `res_line_eq_zero` is the case
  `φ(s₀) = 0`, `Re s₀ < 1`.

## What is not here

The inner product (module 2), the Gram matrix and the separating vector (module 3), the point `s₀ = 1` (module 4), the
pole (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackG1 (resPhi resF Cfar)

/-- **`resPhi s₀ s = (φ(s) − φ(s₀))/(s₀ − s)`** for `s ≠ s₀`, with no zero of `φ` assumed. -/
theorem resPhi_eq_gen {s₀ s : ℂ} (hs : s ≠ s₀) :
    resPhi s₀ s = (TrackD2.phiT s - TrackD2.phiT s₀) * (s₀ - s)⁻¹ := by
  have h1 : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  have h2 : s₀ - s ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [resPhi, Pi.neg_apply, dslope_of_ne _ hs, slope_def_field]
  field_simp
  ring

/-- The far line: `‖resPhi s₀ (σ + iy)‖ ≤ (Cfar + ‖φ(s₀)‖)(σ − Re s₀)⁻¹` for `σ ≥ 2`, `σ ≥ Re s₀ + 1`. -/
theorem norm_resPhi_far {s₀ : ℂ} {σ : ℝ} (hσ : 2 ≤ σ) (hσ₀ : s₀.re + 1 ≤ σ) (y : ℝ) :
    ‖resPhi s₀ ((σ : ℂ) + y * I)‖ ≤ (Cfar + ‖TrackD2.phiT s₀‖) * (σ - s₀.re)⁻¹ := by
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have hne : (σ : ℂ) + y * I ≠ s₀ := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    linarith
  have h1 := TrackG1.norm_phiT_le_far (s := (σ : ℂ) + y * I) (by rw [hre]; linarith)
  have h2 : ‖(s₀ - ((σ : ℂ) + y * I))⁻¹‖ ≤ (σ - s₀.re)⁻¹ := by
    have := TrackG1.norm_inv_sub_le_re (s₀ := s₀) (s := (σ : ℂ) + y * I) (by rw [hre]; linarith)
    rwa [hre, abs_of_neg (by linarith), neg_sub] at this
  have hC := TrackG1.Cfar_nonneg
  rw [resPhi_eq_gen hne, norm_mul]
  exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 le_rfl)) h2 (norm_nonneg _) (by positivity)

/-- The critical line: `‖resPhi s₀ (½ + iy)‖ ≤ (1 + ‖φ(s₀)‖)(Re s₀ − ½)⁻¹`. -/
theorem norm_resPhi_half {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (y : ℝ) :
    ‖resPhi s₀ (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (1 + ‖TrackD2.phiT s₀‖) * (s₀.re - 1 / 2)⁻¹ := by
  have hre : (((1 / 2 : ℝ) : ℂ) + y * I).re = 1 / 2 := by simp
  have hne : ((1 / 2 : ℝ) : ℂ) + y * I ≠ s₀ := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    linarith
  have e1 : ‖TrackD2.phiT (((1 / 2 : ℝ) : ℂ) + y * I)‖ = 1 := by
    have := TrackD2.norm_phiT_line y
    rwa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring]
  have h2 : ‖(s₀ - (((1 / 2 : ℝ) : ℂ) + y * I))⁻¹‖ ≤ (s₀.re - 1 / 2)⁻¹ := by
    have := TrackG1.norm_inv_sub_le_re (s₀ := s₀) (s := ((1 / 2 : ℝ) : ℂ) + y * I) (by rw [hre]; linarith)
    rwa [hre, abs_of_pos (by linarith)] at this
  rw [resPhi_eq_gen hne, norm_mul]
  refine mul_le_mul ((norm_sub_le _ _).trans (by rw [e1])) h2 (norm_nonneg _) (by positivity)

/-- The horizontal edges: `‖resPhi s₀ (x + iy)‖ ≤ 2σ + ‖φ(s₀)‖` for `½ ≤ x ≤ σ`, `|y| ≥ |Im s₀| + 1`. -/
theorem norm_resPhi_horiz {s₀ : ℂ} {σ x y : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) σ) (hy : |s₀.im| + 1 ≤ |y|) :
    ‖resPhi s₀ ((x : ℂ) + y * I)‖ ≤ 2 * σ + ‖TrackD2.phiT s₀‖ := by
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s₀.im]
  have hdist : 1 ≤ |s₀.im - y| := by
    have := abs_sub_abs_le_abs_sub y s₀.im
    rw [abs_sub_comm] at this
    linarith
  have hne : (x : ℂ) + y * I ≠ s₀ := by
    intro h
    have := congrArg Complex.im h
    rw [him] at this
    rw [this, sub_self, abs_zero] at hdist
    linarith
  have h1 := TrackD2.norm_phiT_le (s := (x : ℂ) + y * I) (σ₀ := σ) (by rw [hre]; exact hx.1)
    (by rw [hre]; exact hx.2) (by rw [him]; exact hy1)
  have h2 : ‖(s₀ - ((x : ℂ) + y * I))⁻¹‖ ≤ 1 := by
    have := TrackG1.norm_inv_sub_le_im (s₀ := s₀) (s := (x : ℂ) + y * I)
      (by rw [him]; intro h; rw [h, sub_self, abs_zero] at hdist; linarith)
    rw [him] at this
    exact this.trans (inv_le_one_of_one_le₀ hdist)
  rw [resPhi_eq_gen hne, norm_mul]
  calc ‖TrackD2.phiT ((x : ℂ) + y * I) - TrackD2.phiT s₀‖ * ‖(s₀ - ((x : ℂ) + y * I))⁻¹‖
      ≤ (2 * σ + ‖TrackD2.phiT s₀‖) * 1 :=
        mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 le_rfl)) h2 (norm_nonneg _)
          (by linarith [norm_nonneg (TrackD2.phiT s₀), hx.1, hx.2])
    _ = 2 * σ + ‖TrackD2.phiT s₀‖ := mul_one _

/-- **No residue at `1`**: when `ĥ_g(1) = 0`, `resF s₀ g = O(1)` near `1`. -/
theorem resF_pole {s₀ : ℂ} (hs₀1 : s₀ ≠ 1) (g : Profile) (h1 : hhat g 1 = 0) :
    (resF s₀ g - fun s => 0 / (s - 1)) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
  set G : ℂ → ℂ := fun s => hhat g s * (s₀ - s)⁻¹ with hG
  have hGd : DifferentiableAt ℂ G 1 :=
    (TrackD2.differentiable_hhat g 1).mul (((differentiableAt_const _).sub differentiableAt_id).inv
      (sub_ne_zero.mpr hs₀1))
  have hG1 : G 1 = 0 := by simp [hG, h1]
  have hA := TrackD2.phiT_mul_sub_pole hGd
  have hB : (fun s => TrackD2.phiT s₀ * G s) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) :=
    ((hGd.continuousAt.const_mul (TrackD2.phiT s₀)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  refine (hA.sub hB).congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs₀1.symm)] with s hs
  have hs' : s ≠ s₀ := hs
  simp only [Pi.sub_apply, resF, resPhi_eq_gen hs', hG, h1, zero_mul, mul_zero, zero_div, sub_zero]
  ring

/-- The bound on a far line: `‖resF(σ + iy)‖ ≤ (Cfar + ‖φ(s₀)‖)(σ − Re s₀)⁻¹ L_g (1 + y²)⁻¹`. -/
theorem norm_resF_far_gen {s₀ : ℂ} {g : Profile} (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) {σ : ℝ} (hσ : 2 ≤ σ)
    (hσ₀ : s₀.re + 1 ≤ σ) (y : ℝ) :
    ‖resF s₀ g ((σ : ℂ) + y * I)‖ ≤
      (Cfar + ‖TrackD2.phiT s₀‖) * (σ - s₀.re)⁻¹ * (∫ u, ‖g.lap.k u‖) * (1 + y ^ 2)⁻¹ := by
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have him : ((σ : ℂ) + y * I).im = y := by simp
  have h3 := TrackG1.norm_hhat_le_decay hg (s := (σ : ℂ) + y * I) (by rw [hre]; exact hσ)
  rw [hre, him, zero_mul, neg_zero, Real.exp_zero, one_mul] at h3
  have hC := TrackG1.Cfar_nonneg
  have hs : 0 ≤ (σ - s₀.re)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [resF, norm_mul]
  calc ‖resPhi s₀ ((σ : ℂ) + y * I)‖ * ‖hhat g ((σ : ℂ) + y * I)‖
      ≤ (Cfar + ‖TrackD2.phiT s₀‖) * (σ - s₀.re)⁻¹ * ((∫ u, ‖g.lap.k u‖) / (1 + y ^ 2)) :=
        mul_le_mul (norm_resPhi_far hσ hσ₀ y) h3 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The line moves, with no residue, for every `s₀` right of `½`**: `∫ resF(σ + it) = ∫ resF(½ + it)`. -/
theorem res_line_eq_line_gen {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) {g : Profile}
    (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) (h1 : hhat g 1 = 0) {σ : ℝ} (hσ : 2 ≤ σ) (hσ₀ : s₀.re + 1 ≤ σ) :
    (∫ y : ℝ, resF s₀ g ((σ : ℂ) + y * I)) = ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) := by
  have hσ1 : (1 : ℝ) < σ := by linarith
  set c : ℝ := ‖TrackD2.phiT s₀‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  -- the line `σ`
  set L : ℝ := ∫ u, ‖g.lap.k u‖
  have hIσ : Integrable fun y : ℝ => resF s₀ g ((σ : ℂ) + y * I) :=
    (integrable_inv_one_add_sq.const_mul ((Cfar + c) * (σ - s₀.re)⁻¹ * L)).mono'
      (TrackG1.continuous_resF_line hs₀ g (by linarith) hσ1.ne').aestronglyMeasurable
      (Eventually.of_forall fun y => norm_resF_far_gen hg hσ hσ₀ y)
  -- the line `½`
  obtain ⟨Dh, hDh0, hDh⟩ := TrackD2.norm_hhat_le g (1 / 2) (1 / 2)
  have hIh : Integrable fun y : ℝ => resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) := by
    refine (integrable_inv_one_add_sq.const_mul ((1 + c) * (s₀.re - 1 / 2)⁻¹ * Dh)).mono'
      (TrackG1.continuous_resF_line hs₀ g le_rfl (by norm_num)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h3 := hDh (1 / 2) ⟨le_rfl, le_rfl⟩ y
    have hs : 0 ≤ (s₀.re - 1 / 2)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [resF, norm_mul]
    calc ‖resPhi s₀ (((1 / 2 : ℝ) : ℂ) + y * I)‖ * ‖hhat g (((1 / 2 : ℝ) : ℂ) + y * I)‖
        ≤ (1 + c) * (s₀.re - 1 / 2)⁻¹ * (Dh / (1 + y ^ 2)) :=
          mul_le_mul (norm_resPhi_half hs₀ y) h3 (norm_nonneg _) (by positivity)
      _ = (1 + c) * (s₀.re - 1 / 2)⁻¹ * Dh * (1 + y ^ 2)⁻¹ := by ring
  -- the horizontal edges
  obtain ⟨D, hD0, hD⟩ := TrackD2.norm_hhat_le g (1 / 2) σ
  have hH := TrackG1.tendsto_horizontal (resF s₀ g) (σ := σ) (K := (2 * σ + c) * D) (T₀ := |s₀.im| + 1)
    (by linarith)
    (fun x hx y hy => by
      have h3 := hD x hx y
      rw [resF, norm_mul]
      calc ‖resPhi s₀ ((x : ℂ) + y * I)‖ * ‖hhat g ((x : ℂ) + y * I)‖
          ≤ (2 * σ + c) * (D / (1 + y ^ 2)) :=
            mul_le_mul (norm_resPhi_horiz hx hy) h3 (norm_nonneg _) (by linarith)
        _ = (2 * σ + c) * D / (1 + y ^ 2) := by ring)
  have hcg := TrackG1.contour_gen (resF s₀ g) 0 hσ1 (fun s hs h1' => TrackG1.resF_differentiableAt hs₀ g hs h1')
    (resF_pole hs₀1 g h1) hIσ hIh hH
  rw [hcg, mul_zero, zero_add]

/-- **The integral on the critical line vanishes, for every `s₀` right of `½`, `s₀ ≠ 1`**:
`∫ (φ(½+it) − φ(s₀))/(s₀ − ½ − it) · ĥ_g(½+it) dt = 0` for `k_g` on `[0, ∞)` with `ĥ_g(1) = 0`. -/
theorem res_line_eq_zero_gen {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) {g : Profile}
    (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) (h1 : hhat g 1 = 0) :
    ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) = 0 := by
  set J := ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) with hJ
  set L : ℝ := ∫ u, ‖g.lap.k u‖ with hL
  set C : ℝ := (Cfar + ‖TrackD2.phiT s₀‖) * L * π with hC
  have hle : ∀ σ : ℝ, max 2 (s₀.re + 1) ≤ σ → ‖J‖ ≤ C * (σ - s₀.re)⁻¹ := by
    intro σ hσ
    have hσ2 : 2 ≤ σ := (le_max_left _ _).trans hσ
    have hσ₀ : s₀.re + 1 ≤ σ := (le_max_right _ _).trans hσ
    rw [hJ, ← res_line_eq_line_gen hs₀ hs₀1 hg h1 hσ2 hσ₀]
    calc _ ≤ ∫ y : ℝ, (Cfar + ‖TrackD2.phiT s₀‖) * (σ - s₀.re)⁻¹ * L * (1 + y ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall fun y => norm_resF_far_gen hg hσ2 hσ₀ y)
      _ = C * (σ - s₀.re)⁻¹ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, hC]; ring
  have htend : Tendsto (fun σ : ℝ => C * (σ - s₀.re)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-s₀.re) tendsto_id)
    simpa [sub_eq_add_neg] using h.const_mul C
  have h0' : ‖J‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_ge_atTop (max 2 (s₀.re + 1)) |>.mono fun σ hσ => hle σ hσ)
  exact norm_le_zero_iff.mp h0'

end RH.WaveSystem.TrackH2
