import Vendor.Whole.Dec30.WaveSystem.Bump.Cusp

/-!
# Bumps, module 4: the smoothed cusp forms of any bump have square-integrable coefficients

`EvenCoeff.lean` proved `EvenCoeffL2 (psiE f)` for `f ∈ cusp` from two facts: the flat `L²` mass of `psiE f` and of `∂_y psiE f`
on the strip `(0, ½) × (1, ∞)`, and the reflection `x ↦ 1 − x`. Both hold for every bump (`mass_above_oneB`, `gradB_sq`,
`psiB_even`), and the template `integrable_coeff_sq_of` is used by name.

| tree | names | what it is |
|---|---|---|
| `EvenCoeff.lean` | `integrable_coeff_sq_of`; templates `psiE_refl`, `dI_psiE_refl`, `integrableOn_strip_psiE`, `evenCoeffL2_psiE`, `evenCoeffL2_eigen`, `psiE_inv`, `psiE_negconj`, `psiE_ct_full` | square-integrable coefficients from the strip and the reflection |
| `TrackJ1/CuspInvariant.lean` | `even_refl`, `even_J` | the symmetries of an even function on a line |
| `NoEscape/LevelEven.lean` | `EvenCoeffL2` | the named field |
| `HartnollAdelic/` | `dI`, `hasDerivAt_dI`, `strip_subset_table` | the `y`-derivative on a line |
| `BilliardBound/` | `table`, `py`, `continuousOn_normSq`, `continuousOn_py`, `table_subset_upper`, `measurableSet_table`, `exists_W_SL` | the table |
| modules 1, 2 | `psiB`, `psiB_smooth`, `psiB_even`, `psiB_smul`, `KopB`, `gradB_sq`, `KopB_mem_cusp`, `mass_above_oneB`, `psiB_ct_line` | the operator of a bump on the cusp forms |

## Here

* `psiB_smooth_top`, `psiB_refl`, `dI_psiB_refl`, `integrableOn_strip_psiB`.
* **`evenCoeffL2_psiB`**: `f ∈ cusp → EvenCoeffL2 (psiB b f)`; `eigen_fun_eqB`, `smul_KopB_mem_cusp`, **`evenCoeffL2_eigenB`**.
* `psiB_inv` (`SL₂(ℤ)`-invariance), `psiB_negconj` (`z ↦ −z̄`), `psiB_ct_full` (zero constant term on every line).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open Complex Real Set Filter MeasureTheory intervalIntegral
open RH.BilliardBound
open UpperHalfPlane hiding I
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open scoped MatrixGroups ContDiff ENNReal

variable {b : ℝ → ℝ} [hB : Bump b]

/-! ## 1. The reflection `x ↦ 1 − x` -/

theorem psiB_smooth_top (f : H) : ContDiffOn ℝ ∞ (psiB b f) upper := contDiffOn_infty.2 fun n => psiB_smooth f n

omit hB in
theorem psiB_refl (f : H) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    psiB b f (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = psiB b f ((x : ℂ) + (y : ℂ) * I) := by
  have h := RH.WaveSystem.TrackJ1.even_refl (psiB_even (b := b) f) x hy
  simp only [coe_cpt hy] at h
  exact h

theorem dI_psiB_refl (f : H) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dI (psiB b f) (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = dI (psiB b f) ((x : ℂ) + (y : ℂ) * I) := by
  have hs := psiB_smooth_top (b := b) f
  have h1 := hasDerivAt_dI hs (1 - x) hy
  have h2 := hasDerivAt_dI hs x hy
  have hev : (fun t : ℝ => psiB b f (((1 - x : ℝ) : ℂ) + (t : ℂ) * I)) =ᶠ[nhds y]
      fun t => psiB b f ((x : ℂ) + (t : ℂ) * I) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact psiB_refl f x ht
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-! ## 2. The strip -/

/-- For `f ∈ cusp`, `|psiB b f|² + |∂_y psiB b f|²` is integrable on `(0, ½) × (1, ∞)`. -/
theorem integrableOn_strip_psiB {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    IntegrableOn (fun p : ℝ × ℝ => ‖psiB b f (p.1 + p.2 * I)‖ ^ 2 + ‖py (psiB b f) p‖ ^ 2)
      (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
  obtain ⟨C, hC, hM⟩ := mass_above_oneB (b := b)
  obtain ⟨C', hC', hG⟩ := gradB_sq (b := b)
  have h1 : ContDiffOn ℝ 1 (psiB b f) upper := by exact_mod_cast psiB_smooth f 1
  have hsub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1 ⊆ table := strip_subset_table
  have hmS : MeasurableSet (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (1 : ℝ)) := measurableSet_Ioo.prod measurableSet_Ioi
  have hA : IntegrableOn (fun p : ℝ × ℝ => ‖psiB b f (p.1 + p.2 * I)‖ ^ 2) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1)) :=
      (((continuousOn_normSq h1).const_mul _).mono (hsub.trans table_subset_upper)).aestronglyMeasurable hmS
    have h4 : IntegrableOn (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)
        (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1) := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
      calc ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1, ENNReal.ofReal (4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)
          = ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 1, {p : ℝ × ℝ | 1 < p.2}.indicator
              (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)) p := by
            refine setLIntegral_congr_fun hmS fun p hp => ?_
            rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 < p.2} from hp.2)]
        _ ≤ ∫⁻ p in table, {p : ℝ × ℝ | 1 < p.2}.indicator
              (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)) p :=
            lintegral_mono_set hsub
        _ ≤ C ^ 2 * ‖f‖ₑ ^ 2 := hM f hf
        _ < ⊤ := by finiteness
    refine IntegrableOn.congr_fun (h4.const_mul (1 / (4 * π ^ 2))) (fun p _ => ?_) hmS
    have hpi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hB' : IntegrableOn (fun p : ℝ × ℝ => ‖py (psiB b f) p‖ ^ 2) table := by
    refine ⟨(((continuousOn_py h1).norm.pow 2).mono table_subset_upper).aestronglyMeasurable measurableSet_table, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
    exact (hG f).2.trans_lt (by finiteness)
  exact hA.add (hB'.mono_set hsub)

/-! ## 3. `EvenCoeffL2` -/

/-- **The smoothed cusp forms of any bump have square-integrable coefficients beyond `y = 1`.** -/
theorem evenCoeffL2_psiB {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    RH.GravityLaw.NoEscapeProof.EvenCoeffL2 (psiB b f) := fun n =>
  RH.WaveSystem.EvenCoeff.integrable_coeff_sq_of (psiB_smooth_top f) (integrableOn_strip_psiB hf)
    (fun x _ hy => by rw [psiB_refl f x hy]) (fun x _ hy => by rw [dI_psiB_refl f x hy]) n

theorem eigen_fun_eqB (μ : ℂ) (x : H) : (fun z => μ⁻¹ * psiB b (KopB b x) z) = psiB b (μ⁻¹ • KopB b x) := by
  funext z
  rw [psiB_smul]

theorem smul_KopB_mem_cusp (μ : ℂ) {x : H} (hx : x ∈ RH.WaveSystem.cusp) :
    μ⁻¹ • KopB b x ∈ RH.WaveSystem.cusp :=
  RH.WaveSystem.cusp.smul_mem _ (KopB_mem_cusp hx)

/-- **The cusp eigenfunctions of any bump have `EvenCoeffL2`.** -/
theorem evenCoeffL2_eigenB (μ : ℂ) {x : H} (hx : x ∈ RH.WaveSystem.cusp) :
    RH.GravityLaw.NoEscapeProof.EvenCoeffL2 (fun z => μ⁻¹ * psiB b (KopB b x) z) := by
  rw [eigen_fun_eqB]
  exact evenCoeffL2_psiB (smul_KopB_mem_cusp μ hx)

/-! ## 4. The symmetries and the constant term on a line -/

omit hB in
theorem psiB_inv (f : H) (γ : SL(2, ℤ)) (z : ℍ) : psiB b f ((γ • z : ℍ) : ℂ) = psiB b f z := by
  obtain ⟨g, -, hg⟩ := exists_W_SL γ
  rw [← hg z]
  exact psiB_even f g z

omit hB in
theorem psiB_negconj (f : H) (z : ℍ) : psiB b f (-(starRingEnd ℂ) (z : ℂ)) = psiB b f z := by
  have h := RH.WaveSystem.TrackJ1.even_J (psiB_even (b := b) f) z
  simp only [UpperHalfPlane.coe_J_smul] at h
  exact h

/-- For `f ∈ cusp`, `psiB b f` has zero constant term on every line. -/
theorem psiB_ct_full {f : H} (hf : f ∈ RH.WaveSystem.cusp) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, psiB b f ((x : ℂ) + (y : ℂ) * I) = 0 := by
  refine (intervalIntegral.integral_congr fun x _ => ?_).trans (psiB_ct_line (b := b) hf hy)
  simp only [coe_cpt hy]

end RH.WaveSystem.Bump
