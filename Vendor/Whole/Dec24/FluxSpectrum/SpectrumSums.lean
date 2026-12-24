import Vendor.Whole.Dec23.CubeGlue.ColourSum
import Vendor.Whole.Dec23.TransferOperator.LatticeGap
import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# One partition function, three expansions

`wilsonPartitionFunction N L β` of the 4D Wilson lattice `(ℤ/L)⁴` has three expansions: as `∑ λ_i^L` over the
nonnegative spectrum of the transfer operator (`RH.TransferOperator.transfer_spectrum_nonneg`), as the flux sum through the faces
for `SU(2)` (`RH.CubeGlue.flux_sum`), and as the sum over lines of colour and anticolour for `SU(N)` (`RH.ColourGlue.colour_sum`);
it is also the box `boxZ N β L L L L` of `RH.OneBox` (`RH.OneBox.boxZ_wilson`).

* `wilson_eq_flux_tsum`, `wilson_eq_colour_tsum`: the partition function is the constant times the flux sum, and times the
  colour-line sum.
* **`spectrum_flux_sum`**: for `SU(2)`, `L ≥ 2`, `β > 0`, the eigenvalues `λ_i ≥ 0` of the transfer operator have
  `∑ λ_i^L = (e^{−β} Z_β)^{#faces} ∑_k ∏_p (k_p + 1) κ_{k_p}(β) · fluxAmp k`.
* **`spectrum_colour_sum`**: for `SU(N)`, `L ≥ 2`, `β ≥ 0`, `∑ λ_i^L = e^{−β · #faces} ∑_k ∏_q (β/2N)^{k_q}/k_q! · colourAmp N k`.
* `boxZ_flux_sum`, **`boxZ_colour_sum`**: the same for the periodic box of `RH.OneBox`.

Why it is here: the transfer operator carries the mass gap (`RH.TransferOperator.UniformGap`), the box carries the
`RH.OneBox` confinement input, and the flux and colour sums carry the strong-coupling expansion and the conservation laws
(`flux_even`, `colour_conserved`). These theorems put the four on one number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxSpectrum

open MeasureTheory StatementsV3 YMCentre.Toy2D

/-- The `SU(2)` partition function is `(e^{−β} Z_β)^{#faces}` times the flux sum of `RH.CubeGlue.flux_sum`. -/
theorem wilson_eq_flux_tsum (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    wilsonPartitionFunction 2 L β = (Real.exp (-β) * Zβ β) ^ Fintype.card (RH.CubeGlue.Face L) *
      ∑' k : RH.CubeGlue.Face L → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * RH.CubeGlue.fluxAmp k := by
  have hne : (Real.exp (-β) * Zβ β) ^ Fintype.card (RH.CubeGlue.Face L) ≠ 0 :=
    pow_ne_zero _ (mul_pos (Real.exp_pos _) (Zβ_pos β)).ne'
  rw [(RH.CubeGlue.flux_sum hβ).tsum_eq]
  field_simp

/-- The `SU(N)` partition function is `e^{−β · #faces}` times the colour-line sum of `RH.ColourGlue.colour_sum`. -/
theorem wilson_eq_colour_tsum (N L : ℕ) [NeZero L] (β : ℝ) :
    ((wilsonPartitionFunction N L β : ℝ) : ℂ) = (Real.exp (-β) : ℂ) ^ Fintype.card (RH.CubeGlue.Face L) *
      ∑' k : RH.CubeGlue.Face L × Bool → ℕ,
        (∏ q, (β / (2 * N) : ℂ) ^ k q / ((k q).factorial : ℂ)) * RH.ColourGlue.colourAmp N k := by
  have hne : (Real.exp (-β) : ℂ) ^ Fintype.card (RH.CubeGlue.Face L) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  rw [(RH.ColourGlue.colour_sum N β).tsum_eq, Complex.ofReal_div, Complex.ofReal_pow]
  field_simp

/-- **The spectrum of the transfer operator is the flux sum.** For `SU(2)`, `L ≥ 2` and `β > 0` there is a countable Hilbert
basis of eigenvectors of `RH.TransferOperator.transfer 2 L β` with eigenvalues `λ_i ≥ 0` and
`∑ λ_i^L = (e^{−β} Z_β)^{#faces} ∑_k ∏_p (k_p + 1) κ_{k_p}(β) · fluxAmp k`. It joins
`RH.TransferOperator.transfer_spectrum_nonneg` with `RH.CubeGlue.flux_sum`. -/
theorem spectrum_flux_sum (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (RH.TransferOperator.L2 (RH.TransferOperator.sliceHaar 2 L)))
      (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, RH.TransferOperator.transfer 2 L β (e i) = lam i • e i) ∧
        HasSum (fun i => lam i ^ L) ((Real.exp (-β) * Zβ β) ^ Fintype.card (RH.CubeGlue.Face L) *
          ∑' k : RH.CubeGlue.Face L → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * RH.CubeGlue.fluxAmp k) := by
  obtain ⟨ι, hι, e, lam, h0, he, hs⟩ := RH.TransferOperator.transfer_spectrum_nonneg 2 L hL hβ.le
  rw [wilson_eq_flux_tsum L hβ] at hs
  exact ⟨ι, hι, e, lam, h0, he, hs⟩

/-- **The spectrum of the transfer operator is the colour-line sum.** For `SU(N)`, `L ≥ 2` and `β ≥ 0` there is a countable
Hilbert basis of eigenvectors of `RH.TransferOperator.transfer N L β` with eigenvalues `λ_i ≥ 0` and
`∑ λ_i^L = e^{−β · #faces} ∑_k ∏_q (β/2N)^{k_q}/k_q! · colourAmp N k`. It joins
`RH.TransferOperator.transfer_spectrum_nonneg` with `RH.ColourGlue.colour_sum`. -/
theorem spectrum_colour_sum (N L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (RH.TransferOperator.L2 (RH.TransferOperator.sliceHaar N L)))
      (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, RH.TransferOperator.transfer N L β (e i) = lam i • e i) ∧
        HasSum (fun i => ((lam i ^ L : ℝ) : ℂ)) ((Real.exp (-β) : ℂ) ^ Fintype.card (RH.CubeGlue.Face L) *
          ∑' k : RH.CubeGlue.Face L × Bool → ℕ,
            (∏ q, (β / (2 * N) : ℂ) ^ k q / ((k q).factorial : ℂ)) * RH.ColourGlue.colourAmp N k) := by
  obtain ⟨ι, hι, e, lam, h0, he, hs⟩ := RH.TransferOperator.transfer_spectrum_nonneg N L hL hβ
  refine ⟨ι, hι, e, lam, h0, he, ?_⟩
  rw [← wilson_eq_colour_tsum N L β]
  exact Complex.hasSum_ofReal.2 hs

/-- The periodic box `L × L × L × L` of `RH.OneBox` is `(e^{−β} Z_β)^{#faces}` times the flux sum, for `SU(2)` and `β > 0`. It
joins `RH.OneBox.boxZ_wilson` with `RH.CubeGlue.flux_sum`. -/
theorem boxZ_flux_sum (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    RH.OneBox.boxZ 2 β L L L L = (Real.exp (-β) * Zβ β) ^ Fintype.card (RH.CubeGlue.Face L) *
      ∑' k : RH.CubeGlue.Face L → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * RH.CubeGlue.fluxAmp k := by
  rw [RH.OneBox.boxZ_wilson]
  exact wilson_eq_flux_tsum L hβ

/-- **The box of `RH.OneBox` is the colour-line sum.** For `SU(N)` and every real `β`, `boxZ N β L L L L / e^{−β · #faces}` is the
absolutely convergent sum over lines of colour and anticolour through the faces of `∏_q (β/2N)^{k_q}/k_q! · colourAmp N k`.
It joins `RH.OneBox.boxZ_wilson` with `RH.ColourGlue.colour_sum`. -/
theorem boxZ_colour_sum (N L : ℕ) [NeZero L] (β : ℝ) :
    HasSum (fun k : RH.CubeGlue.Face L × Bool → ℕ =>
        (∏ q, (β / (2 * N) : ℂ) ^ k q / ((k q).factorial : ℂ)) * RH.ColourGlue.colourAmp N k)
      ((RH.OneBox.boxZ N β L L L L / Real.exp (-β) ^ Fintype.card (RH.CubeGlue.Face L) : ℝ) : ℂ) := by
  rw [RH.OneBox.boxZ_wilson]
  exact RH.ColourGlue.colour_sum N β

end RH.FluxSpectrum
