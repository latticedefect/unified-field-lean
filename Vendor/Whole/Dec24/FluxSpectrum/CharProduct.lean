import Vendor.Whole.Dec23.CubeGlue.FluxSum

/-!
# A product of character series integrates term by term

* **`charSeries_prod_integral`**: for finitely many `SU(2)` class functions `F p`, each the character series `∑_k c_p(k) χ_k` of
  `RH.YangMillsTheta.CharSeries`, and continuous maps `h p` from a compact probability space, `∫ ∏_p F_p(h_p)` is the absolutely
  convergent sum over `k : ι → ℕ` of `∏_p c_p(k_p)` times `∫ ∏_p χ_{k_p}(h_p)`.
* `charSeries_twist`: `F(negOne^v · U)` is the character series with coefficients `(−1)^{k v} c(k)`.
* **`plaqWeight_prod_integral`**: the case `F p = plaqWeight β`: `∫ ∏_p w_β(h_p) / Z_β^{#ι} = ∑_k ∏_p (k_p + 1) κ_{k_p}(β) · ∫ ∏_p χ_{k_p}(h_p)`.

Why it is here: it is the step of `RH.CubeGlue.flux_sum` with the lattice and its faces replaced by any family of holonomies, so the
flux expansion applies to the time plaquettes of one step of the transfer operator and to the six faces of one cube.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxSpectrum

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
open YMIRBasin.ConcreteHaar (negOne)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]

/-- **A product of character series integrates term by term.** If each `F p` is the character series with coefficients `c p`
and each `h p` is continuous, then `∫ ∏_p F_p(h_p) dμ = ∑_{k : ι → ℕ} (∏_p c_p(k_p)) ∫ ∏_p χ_{k_p}(h_p) dμ`, absolutely.
It is the interchange of `RH.CubeGlue.flux_sum` for any family of holonomies on a compact probability space. -/
theorem charSeries_prod_integral {c : ι → ℕ → ℝ} {F : ι → SUN 2 → ℝ} (hF : ∀ p, CharSeries (c p) (F p))
    {h : ι → X → SUN 2} (hh : ∀ p, Continuous (h p)) :
    HasSum (fun k : ι → ℕ => (∏ p, c p (k p)) * ∫ x, ∏ p, chiK (k p) (h p x) ∂μ) (∫ x, ∏ p, F p (h p x) ∂μ) := by
  have hc : ∀ k : ι → ℕ, Continuous fun x => ∏ p, c p (k p) * chiK (k p) (h p x) := fun k =>
    continuous_finsetProd _ fun p _ => continuous_const.mul ((continuous_chiK _).comp (hh p))
  have hb : ∀ (k : ι → ℕ) (x : X), ‖∏ p, c p (k p) * chiK (k p) (h p x)‖ ≤ ∏ p, ‖|c p (k p)| * 3 ^ k p‖ := fun k x => by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => ?_
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ |c p (k p)| * 3 ^ k p by positivity)]
    exact CharSeries.norm_le (c p) (k p) (h p x)
  have hs := (RH.CubeGlue.prodSeries (𝕜 := ℝ) ι (fun p k => |c p k| * 3 ^ k) fun p => (hF p).summable.congr fun k => by
    rw [Real.norm_of_nonneg (by positivity)]).1
  have hI := hasSum_integral_of_summable_integral_norm (μ := μ)
    (F := fun (k : ι → ℕ) (x : X) => ∏ p, c p (k p) * chiK (k p) (h p x))
    (fun k => integrable_of_continuous_of_compact μ (hc k))
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => integral_norm_le_of_le μ (hb k)) hs)
  have e1 : ∀ x, ∑' k : ι → ℕ, ∏ p, c p (k p) * chiK (k p) (h p x) = ∏ p, F p (h p x) := fun x => by
    rw [(RH.CubeGlue.prodSeries (𝕜 := ℝ) ι (fun p k => c p k * chiK k (h p x)) fun p =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => CharSeries.norm_le (c p) k (h p x)) (hF p).summable).2.tsum_eq]
    exact Finset.prod_congr rfl fun p _ => ((hF p).hasSum (h p x)).tsum_eq
  simp only [e1] at hI
  refine hI.congr_fun fun k => ?_
  simp only [Finset.prod_mul_distrib]
  rw [integral_const_mul]

/-- A centre twist of the argument multiplies the `k`-th coefficient by `(−1)^{k v}`: `F(negOne^v U) = ∑_k (−1)^{k v} c_k χ_k(U)`.
It is the one unit of 't Hooft flux that `RH.YangMillsTheta.genusZ` puts on a closed surface. -/
theorem charSeries_twist {c : ℕ → ℝ} {F : SUN 2 → ℝ} (hF : CharSeries c F) (v : ℕ) :
    CharSeries (fun k => (-1) ^ (k * v) * c k) (fun U => F (negOne ^ v * U)) where
  summable := hF.summable.congr fun k => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  hasSum U := (hF.hasSum (negOne ^ v * U)).congr_fun fun k => by rw [chiK_negOne_pow_mul]; ring

/-- **The Wilson weights of finitely many holonomies, in fluxes.** For `β > 0`,
`∫ ∏_p w_β(h_p) / Z_β^{#ι} = ∑_{k : ι → ℕ} ∏_p (k_p + 1) κ_{k_p}(β) · ∫ ∏_p χ_{k_p}(h_p)`. It is the flux sum of
`RH.CubeGlue.flux_sum` for any family of holonomies, the weights being `YMCentre.Toy2D.plaqWeight`. -/
theorem plaqWeight_prod_integral {β : ℝ} (hβ : 0 < β) {h : ι → X → SUN 2} (hh : ∀ p, Continuous (h p)) :
    HasSum (fun k : ι → ℕ => (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * ∫ x, ∏ p, chiK (k p) (h p x) ∂μ)
      ((∫ x, ∏ p, plaqWeight β (h p x) ∂μ) / Zβ β ^ Fintype.card ι) := by
  have hne : Zβ β ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  refine ((charSeries_prod_integral (μ := μ) (fun _ => plaqWeight_series hβ) hh).div_const (Zβ β ^ Fintype.card ι)).congr_fun
    fun k => ?_
  have e : ∏ p, ((k p : ℝ) + 1) * (kappa β (k p) * Zβ β) = (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * Zβ β ^ Fintype.card ι := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [e, mul_right_comm, mul_div_cancel_right₀ _ hne]

end RH.FluxSpectrum
