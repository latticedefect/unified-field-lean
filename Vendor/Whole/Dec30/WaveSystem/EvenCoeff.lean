import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Spectral
import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Tail
import Vendor.Whole.Dec25.NoEscape.LevelEven
import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff

/-!
# The smoothed even cusp forms have square-integrable coefficients: `EvenCoeffL2`, and they are symmetric waves

Tom, 2026-12-30: "Commit J1 now, then do the three steps that discharge EvenCoeffL2".

`Vendor/Whole/Dec25/NoEscape/LevelEven.lean` named the field an even wave lacks: **`EvenCoeffL2 u`**, the Fourier coefficients
`a_n(y)` and `a_n'(y)` of `u` are square-integrable on `y > 1`. For the odd waves the field came from the finite energy through
the Dirichlet walls (`RH.BilliardBound.integrable_coeff_sq`, `Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`). An even
function has no walls. Track J1 proved the replacement: on the cusp forms the zero constant term gives the flat `L²` above
`y = 1` (`RH.WaveSystem.TrackJ1.mass_above_one`), and C2's energy bound gives it for `∂_y` (`RH.WaveSystem.TrackC2.gradE_sq`).
This module joins the two.

**Hits used by name.**
* `HartnollAdelic/WaveCoeff.lean`: `norm_coeffLine_sq_le` (Bessel on a period, `|a_n(y)|² ≤ ∫₀¹|G|²`), `integral_sym`,
  `strip_subset_table`, `dI_eq_py`, and the proof of `integrable_coeff_sq`, whose two uses of the walls and of oddness become the
  hypotheses of `integrable_coeff_sq_of`.
* `HartnollAdelic/Whittaker.lean`, `HeckeCoeff.lean`: `coeffLine`, `dI`, `hasDerivAt_dI`, `contDiffOn_dI`, `hasDerivAt_coef`,
  `continuous_line`.
* `BilliardBound`: `table`, `py`, `continuousOn_normSq`, `continuousOn_py`, `table_subset_upper`, `measurableSet_table`,
  `exists_W_SL`.
* `TrackC2/EvenExt.lean`: `psiE`, `psiE_smooth`, `psiE_even`, `psiE_smul`, `gradE_sq`.
* `TrackJ1`: `mass_above_one`, `even_refl`, `even_J`, `ct_full_eq`, `psiE_ct_zero`, `KopE_mem_cusp`, `smooth_of_eigen`.
* `NoEscape/LevelEven.lean`: `EvenCoeffL2`, `SymWave`, `slice_even`, `coeffLine_neg_of_even`, `coeffLine_zero_of_cusp`.

## Here

* **`integrable_coeff_sq_of`**: the odd template with its inputs stated as what they were used for:
  - the flat `L²` of `|ψ|² + |∂_y ψ|²` on the strip `(0, ½) × (1, ∞)`;
  - the symmetry `|ψ(1 − x + iy)| = |ψ(x + iy)|`, and the same for `∂_y ψ`.
  Then `|a_n|² + |a_n'|²` is integrable on `y > 1`.
* `psiE_refl`, `dI_psiE_refl`: the reflection `x ↦ 1 − x` on a line, for `psiE f` and its `y`-derivative.
* `integrableOn_strip_psiE`: for `f ∈ cusp`, the strip integrability, from `mass_above_one` and `gradE_sq`.
* **`evenCoeffL2_psiE`**: **`f ∈ cusp → EvenCoeffL2 (psiE f)`**.
* **`evenCoeffL2_eigen`**: the eigenfunctions of `smooth_of_eigen`, `μ⁻¹ psiE(KopE x)` for `x ∈ cusp`, have `EvenCoeffL2`.
* **`symWave_psiE`**, `symWave_eigen`: `psiE f` for `f ∈ cusp` is a `SymWave`, the structure `cusp_le_gen` (the cusp bound
  of `NoEscape`) is stated for:
  - `SL₂(ℤ)`-invariant, through `exists_W_SL`;
  - symmetric under `z ↦ −z̄`, through `even_J`;
  - zero constant term at every height, through `psiE_ct_zero` and `ct_full_eq`.

## What it teaches

The even sector's missing field was square-integrable coefficients beyond `y = 1`. It is what discards the growing Whittaker
solution, and it comes from the same fact that made the cusp part compact: no constant term. In the odd sector the walls
bound the mass high in the cusp. In the even sector Wirtinger's inequality does it on each slice of mean zero. Bessel's
inequality then hands the bound to every Fourier coefficient. So `EvenCoeffL2` was never an extra assumption about even cusp
forms. It is the cusp condition, read coefficient by coefficient.

## What is not here

`EvenWave` itself: the Laplace equation and the Hecke relations of the eigenfunctions, which `EvenWave.coeff_numbers` needs
beside `EvenCoeffL2`. Also the existence of an even cusp eigenform, a vector `x ∈ cusp` with `KopE x ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.EvenCoeff

open Complex Real Set Filter MeasureTheory intervalIntegral
open RH.BilliardBound
open UpperHalfPlane hiding I
open RH.WaveSystem.TrackC2 (psiE psiE_smooth psiE_even psiE_smul KopE gradE_sq)
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open scoped MatrixGroups ContDiff ENNReal

/-! ## 1. The odd template, with its inputs named -/

/-- **Square-integrable coefficients from the strip and the reflection**: the proof of `integrable_coeff_sq`, with the walls and the
oddness replaced by the two facts they supplied. -/
theorem integrable_coeff_sq_of {ψ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ ψ upper)
    (hS : IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * I)‖ ^ 2 + ‖py ψ p‖ ^ 2) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1))
    (hsym : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → ‖ψ (((1 - x : ℝ) : ℂ) + (y : ℂ) * I)‖ = ‖ψ ((x : ℂ) + (y : ℂ) * I)‖)
    (hsymd : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y →
      ‖dI ψ (((1 - x : ℝ) : ℂ) + (y : ℂ) * I)‖ = ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖) (n : ℤ) :
    IntegrableOn (fun y => ‖coeffLine ψ n y‖ ^ 2 + ‖coeffLine (dI ψ) n y‖ ^ 2) (Ioi 1) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by simp)
  have hc : ContinuousOn ψ upper := h.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI h).continuousOn
  set F : ℝ × ℝ → ℝ := fun p => ‖ψ (p.1 + p.2 * I)‖ ^ 2 + ‖py ψ p‖ ^ 2 with hF
  have hFs : Integrable F ((volume.restrict (Ioo (0 : ℝ) (1 / 2))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hS
  have hH : IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) (1 / 2), F (x, y)) (Ioi 1) := hFs.integral_prod_right
  have hcont : ContinuousOn (fun y => ‖coeffLine ψ n y‖ ^ 2 + ‖coeffLine (dI ψ) n y‖ ^ 2) (Ioi 1) := by
    have hd1 : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun y => coeffLine ψ n y) y := fun y hy =>
      (hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h x hy) n (lt_trans one_pos hy)).continuousAt
    have hd2 : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun y => coeffLine (dI ψ) n y) y := fun y hy =>
      (hasDerivAt_coef hcd (contDiffOn_dI (contDiffOn_dI h)).continuousOn
        (fun x y hy => hasDerivAt_dI (contDiffOn_dI h) x hy) n (lt_trans one_pos hy)).continuousAt
    exact fun y hy => (((hd1 y hy).norm.pow 2).add ((hd2 y hy).norm.pow 2)).continuousWithinAt
  refine Integrable.mono' (hH.const_mul 2) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
  have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs1 := norm_coeffLine_sq_le hc n hy0
  have hs2 := norm_coeffLine_sq_le hcd n hy0
  have hsym1 : ∫ x in (0 : ℝ)..1, ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..(1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
    integral_sym ((continuous_line hc hy0).norm.pow 2) fun x => by rw [hsym x hy0]
  have hsym2 : ∫ x in (0 : ℝ)..1, ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..(1 / 2), ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
    integral_sym ((continuous_line hcd hy0).norm.pow 2) fun x => by rw [hsymd x hy0]
  have hl1 : Continuous fun x : ℝ => ψ ((x : ℂ) + (y : ℂ) * I) := continuous_line hc hy0
  have hl2 : Continuous fun x : ℝ => dI ψ ((x : ℂ) + (y : ℂ) * I) := continuous_line hcd hy0
  have i1 : IntervalIntegrable (fun x : ℝ => ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume 0 (1 / 2) :=
    (hl1.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume 0 (1 / 2) :=
    (hl2.norm.pow 2).intervalIntegrable _ _
  have hsum : ∫ x in Ioo (0 : ℝ) (1 / 2), F (x, y) =
      (∫ x in (0 : ℝ)..(1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) +
        ∫ x in (0 : ℝ)..(1 / 2), ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_add i1 i2, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [hF, dI_eq_py h1 x hy0]
  rw [hsum]
  linarith

/-! ## 2. The reflection `x ↦ 1 − x` for `psiE f` -/

theorem psiE_smooth_top (f : H) : ContDiffOn ℝ ∞ (psiE f) upper := contDiffOn_infty.2 fun n => psiE_smooth f n

theorem psiE_refl (f : H) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    psiE f (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = psiE f ((x : ℂ) + (y : ℂ) * I) := by
  have h := RH.WaveSystem.TrackJ1.even_refl (psiE_even f) x hy
  simp only [coe_cpt hy] at h
  exact h

theorem dI_psiE_refl (f : H) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dI (psiE f) (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = dI (psiE f) ((x : ℂ) + (y : ℂ) * I) := by
  have hs := psiE_smooth_top f
  have h1 := hasDerivAt_dI hs (1 - x) hy
  have h2 := hasDerivAt_dI hs x hy
  have hev : (fun t : ℝ => psiE f (((1 - x : ℝ) : ℂ) + (t : ℂ) * I)) =ᶠ[nhds y]
      fun t => psiE f ((x : ℂ) + (t : ℂ) * I) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact psiE_refl f x ht
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-! ## 3. The strip -/

/-- For `f ∈ cusp`, `|psiE f|² + |∂_y psiE f|²` is integrable on `(0, ½) × (1, ∞)`. -/
theorem integrableOn_strip_psiE {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    IntegrableOn (fun p : ℝ × ℝ => ‖psiE f (p.1 + p.2 * I)‖ ^ 2 + ‖py (psiE f) p‖ ^ 2)
      (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
  obtain ⟨C, hC, hM⟩ := RH.WaveSystem.TrackJ1.mass_above_one
  obtain ⟨C', hC', hG⟩ := gradE_sq
  have h1 : ContDiffOn ℝ 1 (psiE f) upper := by exact_mod_cast psiE_smooth f 1
  have hsub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1 ⊆ table := strip_subset_table
  have hmS : MeasurableSet (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (1 : ℝ)) := measurableSet_Ioo.prod measurableSet_Ioi
  have hA : IntegrableOn (fun p : ℝ × ℝ => ‖psiE f (p.1 + p.2 * I)‖ ^ 2) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1)) :=
      (((continuousOn_normSq h1).const_mul _).mono (hsub.trans table_subset_upper)).aestronglyMeasurable hmS
    have h4 : IntegrableOn (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)
        (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
      calc ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1, ENNReal.ofReal (4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)
          = ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1, {p : ℝ × ℝ | 1 < p.2}.indicator
              (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)) p := by
            refine setLIntegral_congr_fun hmS fun p hp => ?_
            rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 < p.2} from hp.2)]
        _ ≤ ∫⁻ p in table, {p : ℝ × ℝ | 1 < p.2}.indicator
              (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)) p :=
            lintegral_mono_set hsub
        _ ≤ C ^ 2 * ‖f‖ₑ ^ 2 := hM f hf
        _ < ⊤ := by finiteness
    refine IntegrableOn.congr_fun (h4.const_mul (1 / (4 * π ^ 2))) (fun p _ => ?_) hmS
    have hpi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hB : IntegrableOn (fun p : ℝ × ℝ => ‖py (psiE f) p‖ ^ 2) table := by
    refine ⟨(((continuousOn_py h1).norm.pow 2).mono table_subset_upper).aestronglyMeasurable measurableSet_table, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
    exact (hG f).2.trans_lt (by finiteness)
  exact hA.add (hB.mono_set hsub)

/-! ## 4. `EvenCoeffL2` -/

/-- **The smoothed cusp forms have square-integrable coefficients beyond `y = 1`.** -/
theorem evenCoeffL2_psiE {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    RH.GravityLaw.NoEscapeProof.EvenCoeffL2 (psiE f) := fun n =>
  integrable_coeff_sq_of (psiE_smooth_top f) (integrableOn_strip_psiE hf)
    (fun x _ hy => by rw [psiE_refl f x hy]) (fun x _ hy => by rw [dI_psiE_refl f x hy]) n

theorem eigen_fun_eq (μ : ℂ) (x : H) : (fun z => μ⁻¹ * psiE (KopE x) z) = psiE (μ⁻¹ • KopE x) := by
  funext z
  rw [psiE_smul]

theorem smul_KopE_mem_cusp (μ : ℂ) {x : H} (hx : x ∈ RH.WaveSystem.cusp) :
    μ⁻¹ • KopE x ∈ RH.WaveSystem.cusp :=
  RH.WaveSystem.cusp.smul_mem _ (RH.WaveSystem.TrackJ1.KopE_mem_cusp hx)

/-- **The cusp eigenfunctions have `EvenCoeffL2`**: for `x ∈ cusp`, the smooth even function `μ⁻¹ psiE(KopE x)` of
`smooth_of_eigen` has square-integrable coefficients beyond `y = 1`. -/
theorem evenCoeffL2_eigen (μ : ℂ) {x : H} (hx : x ∈ RH.WaveSystem.cusp) :
    RH.GravityLaw.NoEscapeProof.EvenCoeffL2 (fun z => μ⁻¹ * psiE (KopE x) z) := by
  rw [eigen_fun_eq]
  exact evenCoeffL2_psiE (smul_KopE_mem_cusp μ hx)

/-! ## 5. Symmetric waves -/

theorem psiE_inv (f : H) (γ : SL(2, ℤ)) (z : ℍ) : psiE f ((γ • z : ℍ) : ℂ) = psiE f z := by
  obtain ⟨g, -, hg⟩ := exists_W_SL γ
  rw [← hg z]
  exact psiE_even f g z

theorem psiE_negconj (f : H) (z : ℍ) : psiE f (-(starRingEnd ℂ) (z : ℂ)) = psiE f z := by
  have h := RH.WaveSystem.TrackJ1.even_J (psiE_even f) z
  simp only [UpperHalfPlane.coe_J_smul] at h
  exact h

/-- For `f ∈ cusp`, `psiE f` has zero constant term on every line. -/
theorem psiE_ct_full {f : H} (hf : f ∈ RH.WaveSystem.cusp) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, psiE f ((x : ℂ) + (y : ℂ) * I) = 0 := by
  have h := RH.WaveSystem.TrackJ1.ct_full_eq (psiE_even f) hy
  beta_reduce at h
  rw [RH.WaveSystem.TrackJ1.psiE_ct_zero hf hy, mul_zero] at h
  refine (intervalIntegral.integral_congr fun x _ => ?_).trans h
  simp only [coe_cpt hy]

/-- **A smoothed cusp form is a symmetric wave**, the structure of `NoEscape`'s cusp bound `cusp_le_gen`. -/
theorem symWave_psiE {f : H} (hf : f ∈ RH.WaveSystem.cusp) : RH.GravityLaw.NoEscapeProof.SymWave (psiE f) where
  smooth := psiE_smooth f
  inv := psiE_inv f
  sym_slice hy x := by rw [RH.GravityLaw.NoEscapeProof.slice_even (psiE_negconj f) hy]
  sym_coeff hy n := by rw [RH.GravityLaw.NoEscapeProof.coeffLine_neg_of_even (psiE_inv f) (psiE_negconj f) hy n]
  zero hy := RH.GravityLaw.NoEscapeProof.coeffLine_zero_of_cusp (psiE_ct_full hf) hy

/-- **The cusp eigenfunctions are symmetric waves.** -/
theorem symWave_eigen (μ : ℂ) {x : H} (hx : x ∈ RH.WaveSystem.cusp) :
    RH.GravityLaw.NoEscapeProof.SymWave (fun z => μ⁻¹ * psiE (KopE x) z) := by
  rw [eigen_fun_eq]
  exact symWave_psiE (smul_KopE_mem_cusp μ hx)

end RH.WaveSystem.EvenCoeff
