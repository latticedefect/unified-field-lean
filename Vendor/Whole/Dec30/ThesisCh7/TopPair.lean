import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec29.DimensionVelocity.Shells

/-!
# The top over the Higgs is the exponent version's pair at `φ` with exponent `2/3`, off the line

Tom, 2026-12-30: "can you look we should have this in the lean already", "you're not serachign you're too deep this should connect",
then "Write the join / State the top/Higgs pair as pairSum φ (2/3) with the off-line inequality, joined to the named theorems".

Both chapter-7 editions, and the master table of `docs/DERIVATION_CHAIN_CLEAN.md`, have `m_t = m_H φ^{2/3}`. The tree already had every piece of it:
* **The exponent version.** A Hecke value is the pair `q^β + q^{1−β}`, with the exponent `β` multiplying the rung `log q`. In Lean this is
  `RH.HeatRamanujan.pairSum`. The pair meets the Ramanujan bound exactly on the line, `pairSum q β ² ≤ 4q ↔ β = ½`
  (`RH.HeatRamanujan.pairSum_sq_le_iff`). The Hecke step multiplies a window's transform by it (`RH.BoundGivesHeat.lap_heckeW`). Its heat is
  `sinh²((β − ½)t)` (`RH.HeatStep.heat`).
* **The exponent `2/3`** has three readings:
  * the share `(1 + tanh η₂)/2` of the rung `q = 2` (`RH.BoostRotation.tanh_rapidity_two`);
  * the time share of 108 of the 240 roots of `E₈` under the triality projection (`RH.DimensionVelocity.triality_counts`);
  * `cos²([111], [110])`, the time–colour angle of the crystal. This is `color_time_cos_sq_two_thirds` in the thesis framework
    (`intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean`), restated here because that file is not in the build.
* **The rung `log φ`** is the rapidity of `q = φ²` (`RH.BoostRotation.rapidity`). This is the rapidity of every root in `E₈`'s golden fold, whose
  Doppler factor is `φ²` (`RH.DimensionVelocity.golden_doppler`), and the rms rapidity of every half projection (`RH.DimensionVelocity.e8_half`).

**Here.**
* **`top_pair_roots`**: `pairSum φ (2/3) = φ^{2/3} + φ^{1/3}`, and the two roots multiply to `φ`.
* **`top_pair_off_line`**: `4φ < pairSum φ (2/3)²`. The pair is off the line, by `pairSum_sq_le_iff` at `β = 2/3 ≠ ½`.
* **`pairSum_cosh`**, **`pair_heat`**: in general `pairSum q β = 2√q cosh((β − ½) log q)` and `pairSum q β² − 4q = 4q sinh²((β − ½) log q)`.
  **`top_pair_heat`**: for the top the excess is `4φ sinh²(log φ / 6)`.
* **`pair_mass_negative`**, **`top_pair_mass`**: the Higgs-mass expression `4 − a²/q` of `HiggsDepth.lean`, at `a = pairSum q β`, is
  `−4 sinh²((β − ½) log q)`. For the top it is negative.
* **`photon_is_pair`**: the photon of `PairInterference.lean` (`a = q + 1`) is the pair at `β = 0`.
* **`golden_rapidity`**, **`share_rung_two`**, **`top_over_higgs`**: `φ^{2/3} = exp(((1 + tanh η₂)/2) · rapidity(φ²))`. This is "time share times
  rapidity", written with the tree's own rapidity.
* **`e8_two_thirds`**: 108 roots of `E₈` have shares `(16/3, 8/3)` under the triality projection, i.e. time share `2/3`.
  **`colour_time_two_thirds`**: `cos²([111], [110]) = 2/3`.

**What is a reading and not proved here.** These are tested with numbers on the quarks page (`dag/viewer/quarks.html`; with PDG 2024
`log_φ(m_t/m_H) = 0.6668 ± 0.0039`):
* that `m_t/m_H` is the larger root of this pair;
* that the smaller root `φ^{1/3}` is the share-`1/3` class;
* that the three `2/3`s are one number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open Real RH.HeatRamanujan RH.BoostRotation
open scoped goldenRatio

/-- **The top/Higgs pair**: `pairSum φ (2/3) = φ^{2/3} + φ^{1/3}`, and its two roots multiply to `φ`. -/
theorem top_pair_roots :
    pairSum φ (2 / 3) = φ ^ ((2 : ℝ) / 3) + φ ^ ((1 : ℝ) / 3) ∧ φ ^ ((2 : ℝ) / 3) * φ ^ ((1 : ℝ) / 3) = φ := by
  refine ⟨?_, ?_⟩
  · rw [pairSum]; norm_num
  · rw [← rpow_add goldenRatio_pos]; norm_num

/-- **The pair is off the line**: `4φ < pairSum φ (2/3)²`, by `pairSum_sq_le_iff` at `β = 2/3 ≠ ½`. -/
theorem top_pair_off_line : 4 * φ < pairSum φ (2 / 3) ^ 2 := by
  have h := pairSum_sq_le_iff goldenRatio_pos (ne_of_gt one_lt_goldenRatio) (2 / 3)
  by_contra hc
  have := h.1 (not_lt.mp hc)
  norm_num at this

/-- The pair as a step at complex time: `pairSum q β = 2√q cosh((β − ½) log q)`. -/
theorem pairSum_cosh {q : ℝ} (hq : 0 < q) (β : ℝ) :
    pairSum q β = 2 * √q * cosh ((β - 1 / 2) * log q) := by
  rw [pairSum, cosh_eq, sqrt_eq_rpow, rpow_def_of_pos hq, rpow_def_of_pos hq, rpow_def_of_pos hq]
  have e1 : exp (log q * (1 / 2)) * exp ((β - 1 / 2) * log q) = exp (log q * β) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (log q * (1 / 2)) * exp (-((β - 1 / 2) * log q)) = exp (log q * (1 - β)) := by
    rw [← exp_add]; congr 1; ring
  linear_combination -e1 - e2

/-- **The heat of a pair**: `pairSum q β² − 4q = 4q sinh²((β − ½) log q)`; zero exactly on the line. -/
theorem pair_heat {q : ℝ} (hq : 0 < q) (β : ℝ) :
    pairSum q β ^ 2 - 4 * q = 4 * q * sinh ((β - 1 / 2) * log q) ^ 2 := by
  rw [pairSum_cosh hq, mul_pow, mul_pow, sq_sqrt hq.le]
  have := cosh_sq ((β - 1 / 2) * log q)
  linear_combination 4 * q * this

/-- For the top the excess over the bound is `4φ sinh²(log φ / 6)`. -/
theorem top_pair_heat : pairSum φ (2 / 3) ^ 2 - 4 * φ = 4 * φ * sinh (log φ / 6) ^ 2 := by
  have e : ((2 : ℝ) / 3 - 1 / 2) * log φ = log φ / 6 := by ring
  rw [pair_heat goldenRatio_pos, e]

/-- **The Higgs-mass expression of a pair** (`HiggsDepth.lean`'s `4 − a²/q` at `a = pairSum q β`) is `−4 sinh²((β − ½) log q)`. -/
theorem pair_mass_negative {q : ℝ} (hq : 0 < q) (β : ℝ) :
    4 - pairSum q β ^ 2 / q = -4 * sinh ((β - 1 / 2) * log q) ^ 2 := by
  have e : pairSum q β ^ 2 = q * (4 + 4 * sinh ((β - 1 / 2) * log q) ^ 2) := by linear_combination pair_heat hq β
  rw [e, mul_div_cancel_left₀ _ hq.ne']
  ring

/-- For the top pair that expression is negative. -/
theorem top_pair_mass : 4 - pairSum φ (2 / 3) ^ 2 / φ < 0 := by
  have h := top_pair_off_line
  have hφ := goldenRatio_pos
  rw [sub_neg, lt_div_iff₀ hφ]
  linarith

/-- **The photon is the pair at `β = 0`**: `pairSum q 0 = 1 + q`, the trace of `PairInterference.photon_condenses`. -/
theorem photon_is_pair (q : ℝ) : pairSum q 0 = 1 + q := by
  rw [pairSum]; norm_num

/-- `log φ` is the rapidity of the rung `q = φ²`. -/
theorem golden_rapidity : rapidity (φ ^ 2) = log φ := by
  rw [rapidity, log_pow]; push_cast; ring

/-- The share of the rung `q = 2`: `(1 + tanh η₂)/2 = 2/3` (`tanh_rapidity_two`). -/
theorem share_rung_two : (1 + tanh (rapidity 2)) / 2 = 2 / 3 := by
  rw [tanh_rapidity_two]; norm_num

/-- **Time share times rapidity**: `φ^{2/3} = exp(((1 + tanh η₂)/2) · rapidity(φ²))`. -/
theorem top_over_higgs : φ ^ ((2 : ℝ) / 3) = exp ((1 + tanh (rapidity 2)) / 2 * rapidity (φ ^ 2)) := by
  rw [share_rung_two, golden_rapidity, rpow_def_of_pos goldenRatio_pos]; ring_nf

/-- **`E₈`'s time share `2/3`**: 108 roots have shares `(16/3, 8/3)` under the triality projection
(`RH.DimensionVelocity.triality_counts`), so they keep `2/3` of their length² in time. -/
theorem e8_two_thirds :
    RH.GrassmannCluster.rootsDbl.countP (fun y => decide (RH.DimensionVelocity.triShares y = (16 / 3, 8 / 3))) = 108 ∧
      ((16 : ℚ) / 3) / (16 / 3 + 8 / 3) = 2 / 3 :=
  ⟨RH.DimensionVelocity.triality_counts.2.2.1, by norm_num⟩

/-- **`cos²([111], [110]) = 2/3`**, the thesis framework's `color_time_cos_sq_two_thirds`, in its own form
`⟪[110],[111]⟫² · 3 = ⟪[110],[110]⟫ ⟪[111],[111]⟫ · 2`. -/
theorem colour_time_two_thirds :
    (![1, 1, 0] ⬝ᵥ ![1, 1, 1] : ℝ) ^ 2 * 3 = (![1, 1, 0] ⬝ᵥ ![1, 1, 0] : ℝ) * (![1, 1, 1] ⬝ᵥ ![1, 1, 1] : ℝ) * 2 := by
  simp [dotProduct, Fin.sum_univ_three]; norm_num

end RH.ThesisCh7
