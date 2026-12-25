import Vendor.Whole.Dec24.DeBruijnStrip.EvenHadamard
import Vendor.Nov05.DeBruijnWired
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_adm_psiT
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_psiT_add
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_norm_integrand_le
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_H_posImag
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_deBruijnContraction_of_hadamard
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_deBruijnStrip_of_hadamard

/-!
# De Bruijn's strip theorem at every start time, with no hypothesis

`H t z = ∫_{u>0} e^{t u²} Φ(u) cos (z u) du` is the de Bruijn–Newman flow in the thesis normalisation. Proved here:

* `hadamardStripApprox : HadamardStripApprox`: for every `t₀` and `δ ≥ 0`, if every zero of `H t₀` lies in `|Im z| ≤ δ` then
  `H t₀` is a locally uniform limit of constants times real polynomials with every root in `|Im z| ≤ δ`;
* `deBruijnContraction : DeBruijnContraction`: the strip `δ` at time `t₀` is `√(δ² - 2 (t - t₀))` at time `t ≥ t₀`;
* `deBruijnStrip : DeBruijnStrip`: `H t` has only real zeros for `t ≥ t₀ + δ²/2`.

The Hadamard factorisation of `H t₀` that `HadamardStripApprox` was waiting for is `stripApprox_of_even` (this folder), and
what it asks of `H t₀` is short: `H t₀` is even (`cos`), real on the real axis (`Φ` is real), nonzero at `0`
(`H_posImag` at `y = 0`), and of growth `exp (o(|z|²))`, because `|z| u ≤ ε |z|² + u² / (4 ε)` turns
`∫ |e^{t₀ u²} Φ(u)| e^{|z| u} du` into `e^{ε |z|²}` times the same integral at time `t₀ + 1/(4ε)` and `z = 0`, which is finite
at every time (`adm_psiT`).

Used by name, all sealed in `Theorems/`: `FillDeBruijn.adm_psiT`, `psiT_add`, `norm_integrand_le`, `H_posImag`,
`deBruijnContraction_of_hadamard`, `deBruijnStrip_of_hadamard`; and `RH.Thesis.Polya.H_differentiable_vendored`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeBruijnStrip

open Complex Filter Topology MeasureTheory Set
open OAI.NumberTheory.HeckeWeil.E1
open RH.Thesis.Polya (H)
open RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn (psiT StripAt StripApprox HadamardStripApprox DeBruijnContraction
  DeBruijnStrip adm_psiT psiT_add norm_integrand_le H_posImag deBruijnContraction_of_hadamard deBruijnStrip_of_hadamard)

/-! ## What the limit theorem asks of `H t` -/

/-- `H t` is even. -/
theorem H_neg (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H
  simp only [neg_mul, Complex.cos_neg]

/-- `H t` is real on the real axis: `H t (conj z) = conj (H t z)`. -/
theorem H_conj (t : ℝ) (z : ℂ) : H t ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H t z) := by
  unfold H
  rw [← integral_conj]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-- `H t 0 ≠ 0`: it is the integral of the positive weight `e^{t u²} Φ(u)`. -/
theorem H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  have h := (H_posImag t 0).1
  rw [Complex.ofReal_zero, mul_zero] at h
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- `H t` is entire and not identically zero. -/
theorem H_entire (t : ℝ) : Entire (H t) :=
  ⟨RH.Thesis.Polya.H_differentiable_vendored t, 0, H_zero_ne_zero t⟩

/-- For every `ε > 0`: `‖H t z‖ ≤ e^{ε ‖z‖²} ∫ |e^{(t + 1/(4ε)) u²} Φ(u)| du`. -/
theorem norm_H_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖H t z‖ ≤ Real.exp (ε * ‖z‖ ^ 2) * ∫ u in Ioi (0 : ℝ), |psiT (t + 1 / (4 * ε)) u| := by
  have hint : IntegrableOn (fun u => |psiT (t + 1 / (4 * ε)) u|) (Ioi 0) := by
    simpa using (adm_psiT (t + 1 / (4 * ε))).2 0
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu : 0 < u := hu
  refine (norm_integrand_le (psiT t) z hu).trans ?_
  have hAMGM : ‖z‖ * u ≤ ε * ‖z‖ ^ 2 + 1 / (4 * ε) * u ^ 2 := by
    have h : 0 ≤ (2 * ε * ‖z‖ - u) ^ 2 / (4 * ε) := by positivity
    have e : (2 * ε * ‖z‖ - u) ^ 2 / (4 * ε) = ε * ‖z‖ ^ 2 + 1 / (4 * ε) * u ^ 2 - ‖z‖ * u := by
      field_simp; ring
    linarith
  rw [psiT_add, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |psiT t u| * Real.exp (‖z‖ * u)
      ≤ |psiT t u| * Real.exp (ε * ‖z‖ ^ 2 + 1 / (4 * ε) * u ^ 2) := by gcongr
    _ = Real.exp (ε * ‖z‖ ^ 2) * (|psiT t u| * Real.exp (1 / (4 * ε) * u ^ 2)) := by
        rw [Real.exp_add]; ring

/-- `H t` has growth `exp (o(|z|²))` at every time `t`. -/
theorem H_smallGrowth (t : ℝ) : SmallGrowth (H t) := by
  intro ε hε
  set I : ℝ := ∫ u in Ioi (0 : ℝ), |psiT (t + 1 / (4 * ε)) u| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun u => abs_nonneg _
  refine ⟨Real.log (I + 1), fun z => (norm_H_le t hε z).trans ?_⟩
  rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
  gcongr
  linarith

/-! ## The strip theorem -/

/-- **`HadamardStripApprox`, proved.** For every start time `t₀` and every `δ ≥ 0`: if every zero of `H t₀` lies in
`|Im z| ≤ δ`, then `H t₀` is a locally uniform limit of constants times real polynomials with every root in `|Im z| ≤ δ`. -/
theorem hadamardStripApprox : HadamardStripApprox := fun t₀ _ _ hS =>
  stripApprox_of_even (H_entire t₀) (H_smallGrowth t₀) (H_zero_ne_zero t₀) (H_neg t₀) (H_conj t₀) hS

/-- **De Bruijn's contraction, proved at every start time.** If every zero of `H t₀` lies in `|Im z| ≤ δ`, then every zero of
`H t` lies in `|Im z| ≤ √(δ² - 2 (t - t₀))` for `t ≥ t₀`. -/
theorem deBruijnContraction : DeBruijnContraction :=
  deBruijnContraction_of_hadamard hadamardStripApprox

/-- **De Bruijn's strip theorem (1950, Theorem 13), proved at every start time.** If every zero of `H t₀` lies in
`|Im z| ≤ δ`, then `H t` has only real zeros for every `t ≥ t₀ + δ²/2`. -/
theorem deBruijnStrip : DeBruijnStrip :=
  deBruijnStrip_of_hadamard hadamardStripApprox

end RH.DeBruijnStrip
