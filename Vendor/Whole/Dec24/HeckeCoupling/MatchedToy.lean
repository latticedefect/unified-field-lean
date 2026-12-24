import Vendor.Whole.Dec24.TwoDTransfer.WilsonSlice
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit

/-!
# The 2D transfer operator at the Hecke-matched coupling

`RH.YangMillsTheta.matchedCoupling q = 2 β*(q)` is the lattice coupling at which the fundamental Wilson weight is
`2√q/(q + 1)`, Ramanujan's bound over the trivial eigenvalue of a Hecke operator of degree `q + 1`.

* `heckePow_two`, `edge_spin_one`: Hecke's recursion at spin one, `a₂(λ) = λ² − q`, so the Ramanujan-edge ratio at spin one
  is `a₂(2√q)/a₂(q + 1) = 3q/(q² + q + 1)`.
* `cHat_matched`: Seth's coefficient at the matched coupling is the one-link Wilson ratio at `β*(q)`.
* `cHat_matched_lt_edge`: `ĉ₂(2β*(q)) < 3q/(q² + q + 1)`, from `RH.WilsonEdgeODE.wilson_lt_edge_couplingStar`.
* **`toy_hasRatio_matched`**: `HasRatio (toyS L) ((a₂(2√q)/a₂(q + 1))^L)` at the matched coupling;
  `toy_hasRatio_matched_edge` the same with `3q/(q² + q + 1)`.
* `toy_mass_matched`, `toy_uniformGap_matched`: the toy's mass per site at the matched coupling exceeds
  `log((q² + q + 1)/(3q))`, and that one `δ` serves every side `L`.

Why it is here: it puts Seth's 2D transfer operator (`YMCentre.Toy2D.toyS`, `RH.TwoDTransfer.toyS_hasRatio`) at the
coupling `RH.YangMillsTheta.HeckeLimit` matches to Hecke degree `q + 1`, and bounds its ratio by the Hecke step's spin-one
edge ratio through Seth's chain `W_k < H_k` (`RH.WilsonEdgeODE`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open Real RH.BoostRotation RH.ClassGaugeBridge RH.WilsonEdgeODE RH.YangMillsTheta
open RH.TransferOperator (HasRatio)

/-- Hecke's recursion at spin one: `a₂(λ) = λ² − q`. -/
theorem heckePow_two (q lam : ℝ) : heckePow q lam 2 = lam ^ 2 - q := by
  simp only [heckePow]
  ring

/-- **The spin-one Ramanujan-edge ratio**: `a₂(2√q)/a₂(q + 1) = 3q/(q² + q + 1)` for `q ≥ 0`. -/
theorem edge_spin_one {q : ℝ} (hq : 0 ≤ q) :
    heckePow q (2 * √q) 2 / heckePow q (q + 1) 2 = 3 * q / (q ^ 2 + q + 1) := by
  rw [heckePow_two, heckePow_two, mul_pow, Real.sq_sqrt hq]
  congr 1 <;> ring

theorem edge_spin_one_pos {q : ℝ} (hq : 0 < q) : 0 < 3 * q / (q ^ 2 + q + 1) := by
  have : 0 < q ^ 2 + q + 1 := by positivity
  positivity

/-- The spin-one edge ratio is below one away from `q = 1`: `3q < q² + q + 1` is `(q − 1)² > 0`. -/
theorem edge_spin_one_lt_one {q : ℝ} (hq : 1 < q) : 3 * q / (q ^ 2 + q + 1) < 1 := by
  have h : 0 < q ^ 2 + q + 1 := by positivity
  rw [div_lt_one h]
  nlinarith

/-- **Seth's coefficient at the matched coupling is the one-link Wilson ratio at `β*(q)`**. -/
theorem cHat_matched {q : ℝ} (hq : 1 < q) (k : ℕ) :
    YMCentre.Toy2D.cHat (matchedCoupling q) k = decayRatio k (couplingStar q) := by
  rw [RH.MigdalJoin.cHat_eq_decayRatio (matchedCoupling_pos hq), matchedCoupling,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- **At the matched coupling, Seth's spin-one coefficient is below the Hecke edge**:
`ĉ₂(2β*(q)) < a₂(2√q)/a₂(q + 1)`. -/
theorem cHat_matched_lt_heckePow {q : ℝ} (hq : 1 < q) :
    YMCentre.Toy2D.cHat (matchedCoupling q) 2 < heckePow q (2 * √q) 2 / heckePow q (q + 1) 2 := by
  rw [cHat_matched hq]
  exact (wilson_lt_edge_couplingStar hq le_rfl).1

/-- The same with the edge ratio in closed form: `ĉ₂(2β*(q)) < 3q/(q² + q + 1)`. -/
theorem cHat_matched_lt_edge {q : ℝ} (hq : 1 < q) :
    YMCentre.Toy2D.cHat (matchedCoupling q) 2 < 3 * q / (q ^ 2 + q + 1) := by
  rw [← edge_spin_one (by linarith)]
  exact cHat_matched_lt_heckePow hq

/-- **The 2D transfer operator at the Hecke-matched coupling contracts at least as fast as the Ramanujan-edge spin-one
Hecke ratio**: `HasRatio (toyS L) ((a₂(2√q)/a₂(q + 1))^L)`. -/
theorem toy_hasRatio_matched {q : ℝ} (hq : 1 < q) (L : ℕ) [NeZero L] :
    HasRatio (YMCentre.Toy2D.toyS L (matchedCoupling_pos hq))
      ((heckePow q (2 * √q) 2 / heckePow q (q + 1) 2) ^ L) :=
  (RH.TwoDTransfer.toyS_hasRatio (matchedCoupling_pos hq) L).mono
    (pow_le_pow_left₀ (YMCentre.Toy2D.cHat_pos (matchedCoupling_pos hq) 2).le (cHat_matched_lt_heckePow hq).le L)

/-- The same ratio in closed form, `(3q/(q² + q + 1))^L`. -/
theorem toy_hasRatio_matched_edge {q : ℝ} (hq : 1 < q) (L : ℕ) [NeZero L] :
    HasRatio (YMCentre.Toy2D.toyS L (matchedCoupling_pos hq)) ((3 * q / (q ^ 2 + q + 1)) ^ L) := by
  rw [← edge_spin_one (by linarith)]
  exact toy_hasRatio_matched hq L

/-- **The toy's mass per site at the matched coupling exceeds the Hecke edge's**:
`log((q² + q + 1)/(3q)) < −log ĉ₂(2β*(q))`. -/
theorem toy_mass_matched {q : ℝ} (hq : 1 < q) :
    Real.log ((q ^ 2 + q + 1) / (3 * q)) < -Real.log (YMCentre.Toy2D.cHat (matchedCoupling q) 2) := by
  have h := Real.log_lt_log (YMCentre.Toy2D.cHat_pos (matchedCoupling_pos hq) 2) (cHat_matched_lt_edge hq)
  rw [← inv_div, Real.log_inv]
  linarith

/-- **One gap for every side at the matched coupling**: with `δ = log((q² + q + 1)/(3q)) > 0`,
`HasRatio (toyS L) (e^{−δ})` for every `L`. -/
theorem toy_uniformGap_matched {q : ℝ} (hq : 1 < q) :
    0 < Real.log ((q ^ 2 + q + 1) / (3 * q)) ∧ ∀ (L : ℕ) [NeZero L],
      HasRatio (YMCentre.Toy2D.toyS L (matchedCoupling_pos hq))
        (Real.exp (-Real.log ((q ^ 2 + q + 1) / (3 * q)))) := by
  have hq0 : 0 < q := by linarith
  have he0 := edge_spin_one_pos hq0
  have he1 := edge_spin_one_lt_one hq
  have hexp : Real.exp (-Real.log ((q ^ 2 + q + 1) / (3 * q))) = 3 * q / (q ^ 2 + q + 1) := by
    rw [← Real.log_inv, inv_div, Real.exp_log he0]
  refine ⟨?_, fun L _ => ?_⟩
  · rw [← inv_div, Real.log_inv]
    linarith [Real.log_neg he0 he1]
  · rw [hexp]
    exact (toy_hasRatio_matched_edge hq L).mono (pow_le_of_le_one he0.le he1.le (NeZero.ne L))

end RH.HeckeCoupling
