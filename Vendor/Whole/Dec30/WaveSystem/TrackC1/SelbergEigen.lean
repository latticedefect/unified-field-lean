import Vendor.Nov01.Scattering
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PointPair

/-!
# The lattice Eisenstein series is an eigenfunction of every point-pair operator

Track C1 of the wave system (`dag/plans/2026-12-30_wave_system.md`), target 1.

**Tree hits, read and used by name** (search over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/ym_gap` for
`hypLap`, `eisensteinE`, `eisSummandS`, `opk`, `hsel`, `Im (γ • z) ^ s`, `deriv_tsum`, `casimir`, `verticalStrip`):

| file | name | statement |
|---|---|---|
| `Definitions/Def_RH_Triangle_Scattering.lean` | `RH.Paths.Scattering.eisSummandS` | `eisSummandS s z v = ((Im z / normSq (v₀ z + v₁) : ℝ) : ℂ) ^ s` |
| same | `RH.Paths.Scattering.eisensteinE` | `eisensteinE s z = ½ ∑' v : gammaSet 1 1 0, eisSummandS s z v` |
| same | `RH.Paths.Scattering.hypLap` | `hypLap F z = −(Im z)² (∂ₓ²F + ∂ᵧ²F)(z)`, through `deriv` along real lines |
| `Vendor/Nov01/Scattering.lean` | `norm_eisSummandS_le_of_vendored` | `Re s > 1`, `‖v₀ z + v₁‖^(−2 Re s) ≤ B → ‖eisSummandS s z v‖ ≤ (Im z)^(Re s) B` |
| same | `hypLap_constantTerm_vendored` | `hypLap (a y^s + b y^(1−s)) = casimir s · (a y^s + b y^(1−s))` |
| same (header) | `hypLap_eisensteinE` | listed as open; its statement is in `intake/raw/plans_2026-11-01/scattering/Scattering.lean:1046` |
| `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PointPair.lean` | `opk`, `Prf`, `hsel`, `abel` | `opk k F z = ∫ F w · k(uu z w)`; `hsel k s = ∫ abel k t e^{(s−½)t} dt` |
| same | `opk_smul` | `opk k (F ∘ (g • ·)) z = opk k F (g • z)` for `det g > 0` |
| same | `opk_im_cpow` | `opk k (Im ·)^s z = hsel k s · (Im z)^s`, every `s` |
| same | `opk_const_mul`, `Prf.integrable`, `Prf.zero_of_dist`, `Prf.bounded`, `rad` | linearity, integrability, the support of the kernel |
| `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/WaveEigen.lean` | `opk_fq` | the term `Im(−1/(w + q))^s` is `opk k`-eigen; the general row is done here by `rowM` instead |
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | `uu`, `uu_nonneg`, `uu_smul` | `uu z w = normSq(z − w)/(Im z Im w)` and its invariance |
| Mathlib | `EisensteinSeries.summand_bound_of_mem_verticalStrip`, `summable_one_div_norm_rpow`, `UpperHalfPlane.im_smul_eq_div_normSq`, `continuousOn_tsum`, `hasSum_integral_of_summable_integral_norm` | the lattice bound on a strip, its summability, the height under a real matrix, the two interchanges |
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean`, `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `eisStar`, `eisStar_eq`, `eisCont`, `eisCont_eq` | the continuation in `s` (not used in this module) |

No hit proves an eigen-equation of `opk k` or of `hypLap` for `eisensteinE`, nor continuity of `eisensteinE` in `z`.

**Here.**
* `rowM c d`: the real matrix of determinant one with bottom row `(c, d)`; `rowM_im`: `Im(rowM • w) = Im w/|cw + d|²`.
* `opk_row`, `opk_eisSummandS`: each lattice term `(Im w/|cw + d|²)^s` is an eigenfunction of `opk k` with eigenvalue `hsel k s`
  (from `opk_smul` and `opk_im_cpow`), for every `s ≠ 0` and every lattice vector.
* `exists_bound`: on a compact set of `ℍ`, `‖eisSummandS s w v‖ ≤ C ‖v‖^(−2 Re s)`, `Re s > 1`.
* `continuous_eisensteinE`: `E(·, s)` is continuous on `ℍ`, `Re s > 1`.
* **`opk_eisensteinE`**: for `Re s > 1` and every kernel profile `k` that `opk` accepts, `opk k E(·, s) = hsel k s · E(·, s)`.

**What it teaches.** The lattice sum is the average of `y^s` over the translates `γ` of the cusp, and a point-pair operator
commutes with every motion of the half plane: so it acts on each translate as on `y^s`, by the same number `hsel k s`, and the
whole sum is an eigenfunction before any differentiation is done.

**What is not here.** The Laplacian (`LaplaceEigen.lean`); `Re s ≤ 1` (the continuation `eisStar`, `eisCont`: `Continued.lean`
and `EveryS.lean`, from Track A's joint continuity).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC1

open scoped Topology Real MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.GravityLaw.ClassicalLimit
open RH.BilliardBound (uu uu_nonneg)
open RH.Paths.Scattering (eisSummandS eisensteinE)

/-! ## 1. One lattice vector -/

theorem row_det_eq (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) :
    Matrix.det !![d / (c ^ 2 + d ^ 2), -c / (c ^ 2 + d ^ 2); c, d] = 1 := by
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

/-- The real matrix with bottom row `(c, d)` and determinant one. -/
def rowM (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![d / (c ^ 2 + d ^ 2), -c / (c ^ 2 + d ^ 2); c, d]
    (by rw [row_det_eq c d h]; exact one_ne_zero)

theorem rowM_det (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) : (rowM c d h).det.val = 1 := by
  exact row_det_eq c d h

theorem rowM_det_pos (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) : 0 < (rowM c d h).det.val := by
  rw [rowM_det]; exact one_pos

theorem rowM_im (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) (w : ℍ) :
    (rowM c d h • w).im = w.im / Complex.normSq ((c : ℂ) * w + d) := by
  rw [im_smul_eq_div_normSq, rowM_det, abs_one, one_mul]
  simp [denom, rowM, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- **Each lattice term is an eigenfunction of every point-pair operator**, with the eigenvalue of `y^s`. -/
theorem opk_row {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (s : ℂ) (c d : ℝ) (h : c ^ 2 + d ^ 2 ≠ 0) (z : ℍ) :
    opk k (fun w : ℍ => ((w.im / Complex.normSq ((c : ℂ) * w + d) : ℝ) : ℂ) ^ s) z =
      hsel k s * ((z.im / Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) ^ s := by
  have h1 := opk_smul k (fun w => (w.im : ℂ) ^ s) (rowM_det_pos c d h) z
  simp only [rowM_im] at h1
  rw [h1, opk_im_cpow hk, rowM_im]

theorem eisSummandS_eq_row (s : ℂ) (v : Fin 2 → ℤ) (w : ℂ) :
    eisSummandS s w v = ((w.im / Complex.normSq (((v 0 : ℝ) : ℂ) * w + ((v 1 : ℝ) : ℂ)) : ℝ) : ℂ) ^ s := by
  simp only [eisSummandS, Complex.ofReal_intCast]

theorem sq_add_sq_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) : ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2 ≠ 0 := by
  intro h0
  apply hv
  have a : ((v 0 : ℝ)) = 0 := by nlinarith [sq_nonneg ((v 0 : ℝ)), sq_nonneg ((v 1 : ℝ))]
  have b : ((v 1 : ℝ)) = 0 := by nlinarith [sq_nonneg ((v 0 : ℝ)), sq_nonneg ((v 1 : ℝ))]
  funext i
  fin_cases i
  · exact_mod_cast a
  · exact_mod_cast b

theorem eisSummandS_zero {s : ℂ} (hs : s ≠ 0) (w : ℂ) : eisSummandS s w 0 = 0 := by
  simp [eisSummandS, Complex.zero_cpow hs]

/-- **The lattice term of `E(·, s)` is `opk k`-eigen**, for every lattice vector and every `s ≠ 0`. -/
theorem opk_eisSummandS {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {s : ℂ} (hs : s ≠ 0) (v : Fin 2 → ℤ) (z : ℍ) :
    opk k (fun w : ℍ => eisSummandS s w v) z = hsel k s * eisSummandS s z v := by
  by_cases hv : v = 0
  · subst hv
    simp only [eisSummandS_zero hs, opk, zero_mul, integral_zero, mul_zero]
  · simp only [eisSummandS_eq_row]
    exact opk_row hk s _ _ (sq_add_sq_ne_zero hv) z

theorem continuous_eisSummandS {s : ℂ} (hs : s ≠ 0) (v : Fin 2 → ℤ) : Continuous fun w : ℍ => eisSummandS s w v := by
  by_cases hv : v = 0
  · subst hv
    simp only [eisSummandS_zero hs]
    exact continuous_const
  · have h := sq_add_sq_ne_zero hv
    simp only [eisSummandS_eq_row]
    have hpos : ∀ w : ℍ, 0 < w.im / Complex.normSq (((v 0 : ℝ) : ℂ) * w + ((v 1 : ℝ) : ℂ)) := fun w => by
      rw [← rowM_im _ _ h]; exact (rowM _ _ h • w).im_pos
    have hne : ∀ w : ℍ, Complex.normSq (((v 0 : ℝ) : ℂ) * w + ((v 1 : ℝ) : ℂ)) ≠ 0 := fun w h0 => by
      have := hpos w; rw [h0, div_zero] at this; exact lt_irrefl _ this
    have hc : Continuous fun w : ℍ => w.im / Complex.normSq (((v 0 : ℝ) : ℂ) * w + ((v 1 : ℝ) : ℂ)) :=
      continuous_im.div (Complex.continuous_normSq.comp ((continuous_const.mul continuous_coe).add continuous_const)) hne
    refine continuous_iff_continuousAt.2 fun w => ?_
    exact ContinuousAt.comp (g := fun x : ℝ => (x : ℂ) ^ s)
      (Complex.continuousAt_ofReal_cpow_const _ s (Or.inr (hpos w).ne')) hc.continuousAt

/-! ## 2. Bounds on compact sets -/

/-- **The lattice bound on a compact set**: `‖eisSummandS s w v‖ ≤ C ‖v‖^(−2 Re s)` for `w` in `K`. -/
theorem exists_bound {s : ℂ} (hs : 1 < s.re) {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ∀ v : Fin 2 → ℤ, ‖eisSummandS s w v‖ ≤ C * ‖v‖ ^ (-(2 * s.re)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun w hw => hw.elim⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℍ => w.re) continuous_re.continuousOn
  obtain ⟨w0, -, hmin⟩ := hK.exists_isMinOn hne (f := fun w : ℍ => w.im) continuous_im.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℍ => w.im ^ s.re)
    (continuous_im.rpow_const fun w => Or.inl w.im_ne_zero).continuousOn
  have hB : 0 < w0.im := w0.im_pos
  set ρ : ℝ := EisensteinSeries.r ⟨⟨A, w0.im⟩, hB⟩ ^ (-(2 * s.re)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (EisensteinSeries.r_pos _).le _
  refine ⟨max M 0 * ρ, by positivity, fun w hw v => ?_⟩
  have hstrip : w ∈ verticalStrip A w0.im := ⟨by simpa [Real.norm_eq_abs] using hA w hw, isMinOn_iff.1 hmin w hw⟩
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 * s.re) (by linarith) v hB hstrip
  have h1 := RH.Paths.Scattering.norm_eisSummandS_le_of_vendored hs w v hb
  have h2 : w.im ^ s.re ≤ max M 0 := by
    have := hM w hw
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have h3 : 0 ≤ ‖v‖ ^ (-(2 * s.re)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖eisSummandS s w v‖ ≤ w.im ^ s.re * (ρ * ‖v‖ ^ (-(2 * s.re))) := h1
    _ ≤ max M 0 * (ρ * ‖v‖ ^ (-(2 * s.re))) := by gcongr
    _ = max M 0 * ρ * ‖v‖ ^ (-(2 * s.re)) := by ring

theorem summable_bound {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 => ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re)) :=
  (EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s.re) (by linarith)).subtype _

theorem ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 0 := by
  rintro rfl; simp at hs; linarith

/-- **`E(·, s)` is continuous on the half plane**, `Re s > 1`. -/
theorem continuous_eisensteinE {s : ℂ} (hs : 1 < s.re) : Continuous fun w : ℍ => eisensteinE s w := by
  have hs0 := ne_zero_of_one_lt_re hs
  refine continuous_iff_continuousAt.2 fun w0 => ?_
  obtain ⟨C, -, hC⟩ := exists_bound hs (isCompact_closedBall w0 1)
  have h := continuousOn_tsum (f := fun (v : EisensteinSeries.gammaSet 1 1 0) (w : ℍ) => eisSummandS s w v)
    (fun v => (continuous_eisSummandS hs0 v).continuousOn) ((summable_bound hs).mul_left C)
    (fun v w hw => hC w hw v)
  exact continuousAt_const.mul (h.continuousAt (Metric.closedBall_mem_nhds w0 one_pos))

/-! ## 3. The eigen-equation -/

/-- **The Selberg-transform eigen-equation of the lattice Eisenstein series.** For `Re s > 1` and every continuous kernel
profile `k` of bounded support, `∫ E(w, s) k(u(z, w)) dμ(w) = hsel k s · E(z, s)`. -/
theorem opk_eisensteinE {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    opk k (fun w : ℍ => eisensteinE s w) z = hsel k s * eisensteinE s z := by
  have hs0 := ne_zero_of_one_lt_re hs
  obtain ⟨M, hM0, hM⟩ := hk.bounded
  set K : Set ℍ := Metric.closedBall z (rad R) with hKdef
  have hKc : IsCompact K := isCompact_closedBall z (rad R)
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  obtain ⟨C, hC0, hC⟩ := exists_bound hs hKc
  set F : EisensteinSeries.gammaSet 1 1 0 → ℍ → ℂ := fun v w => eisSummandS s w v * (k (uu z w) : ℂ) with hF
  have hint : ∀ v, Integrable (F v) := fun v => hk.integrable (continuous_eisSummandS hs0 v) z
  have hle : ∀ v, ∫ w, ‖F v w‖ ≤ volume.real K * (C * M * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re))) := by
    intro v
    have hb : ∀ w, ‖F v w‖ ≤ K.indicator (fun _ => C * M * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re))) w := by
      intro w
      by_cases hw : w ∈ K
      · rw [indicator_of_mem hw, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have a := hC w hw v
        have b := hM _ (uu_nonneg z w)
        have c : 0 ≤ ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re)) := Real.rpow_nonneg (norm_nonneg _) _
        calc ‖eisSummandS s w v‖ * |k (uu z w)| ≤ (C * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re))) * M :=
              mul_le_mul a b (abs_nonneg _) (by positivity)
          _ = C * M * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re)) := by ring
      · have h0 : k (uu z w) = 0 := hk.zero_of_dist (by rwa [hKdef, Metric.mem_closedBall, not_le, dist_comm] at hw)
        rw [indicator_of_notMem hw, hF]
        simp [h0]
    calc ∫ w, ‖F v w‖ ≤ ∫ w, K.indicator (fun _ => C * M * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re))) w :=
          integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _)
            ((integrable_indicator_iff hKm).2 (integrableOn_const hKc.measure_lt_top.ne)) (ae_of_all _ hb)
      _ = volume.real K * (C * M * ‖(v : Fin 2 → ℤ)‖ ^ (-(2 * s.re))) := by
          rw [integral_indicator_const _ hKm, smul_eq_mul]
  have hsum : Summable fun v => ∫ w, ‖F v w‖ :=
    Summable.of_nonneg_of_le (fun v => integral_nonneg fun w => norm_nonneg _) hle
      (((summable_bound hs).mul_left (C * M)).mul_left (volume.real K))
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  have e1 : ∀ v, ∫ w, F v w = hsel k s * eisSummandS s z v := fun v => opk_eisSummandS hk hs0 v z
  have e2 : opk k (fun w : ℍ => ∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s w v) z = ∫ w, ∑' v, F v w := by
    rw [opk]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hF]
    rw [tsum_mul_right]
  have e3 : opk k (fun w : ℍ => eisensteinE s w) z =
      1 / 2 * opk k (fun w : ℍ => ∑' v : EisensteinSeries.gammaSet 1 1 0, eisSummandS s w v) z :=
    opk_const_mul k (1 / 2) _ z
  rw [e3, e2, ← key.tsum_eq]
  simp_rw [e1]
  rw [tsum_mul_left, eisensteinE]
  ring

end RH.WaveSystem.TrackC1
