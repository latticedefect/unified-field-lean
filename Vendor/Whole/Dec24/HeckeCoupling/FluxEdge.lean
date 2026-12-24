import Vendor.Whole.Dec23.CubeGlue.FluxSum
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit

/-!
# The face weights of the 4D flux sum are below the Hecke edge

`RH.CubeGlue.flux_sum` writes the 4D SU(2) Wilson partition function as a sum over fluxes `k : Face L → ℕ` with face
weights `(k_p + 1) κ_{k_p}(β)`.

* **`flux_weight_below_edge`**: at every coupling matched at spin ½, `r₁(β/2) = sech η`, the face weight at spin `k/2 ≥ 1`
  sits in the chain `0 < κ_k(β) < H_k(η) < κ₁(β)^k`, `H_k` the Hecke edge of `RH.WilsonHecke`.
* `kappa_matched`, `kappa_matched_one`: at the Hecke-matched coupling `2β*(q)` the face weight at spin `k/2` is the
  one-link Wilson ratio at `β*(q)`, and the fundamental one is `2√q/(q + 1)`.
* **`flux_weight_matched`**: there, for `k ≥ 2`, `0 < κ_k < a_k(2√q)/a_k(q + 1) < (2√q/(q + 1))^k`.
* **`flux_sum_matched`**: the 4D partition function at the matched coupling is the flux sum with those face weights.

Why it is here: it joins the 4D flux sum (`RH.CubeGlue.flux_sum`, Dec23) to the Hecke step of degree `q + 1` through Seth's
chain `W_k < H_k` (`RH.WilsonEdgeODE.wilson_sandwich`, `wilson_lt_edge_couplingStar`) and `RH.MigdalJoin.kappa_eq_decayRatio`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open Real RH.BoostRotation RH.ClassGaugeBridge RH.WilsonBessel RH.WilsonHecke RH.WilsonEdgeODE RH.YangMillsTheta

/-- **Every face weight of the 4D flux sum is below the Hecke edge**: if `r₁(β/2) = sech η` with `β, η > 0`, then for
every `k ≥ 2`, `0 < κ_k(β) < H_k(η) < κ₁(β)^k`. -/
theorem flux_weight_below_edge {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hr : r1 (β / 2) = 1 / Real.cosh η) {k : ℕ} (hk : 2 ≤ k) :
    0 < YMCentre.Toy2D.kappa β k ∧ YMCentre.Toy2D.kappa β k < heckeEdge k η ∧
      heckeEdge k η < YMCentre.Toy2D.kappa β 1 ^ k := by
  rw [RH.MigdalJoin.kappa_eq_decayRatio hβ, RH.MigdalJoin.kappa_eq_decayRatio hβ]
  exact wilson_sandwich (half_pos hβ) hη hr hk

/-- At the Hecke-matched coupling the face weight is the one-link Wilson ratio at `β*(q)`. -/
theorem kappa_matched {q : ℝ} (hq : 1 < q) (k : ℕ) :
    YMCentre.Toy2D.kappa (matchedCoupling q) k = decayRatio k (couplingStar q) := by
  rw [RH.MigdalJoin.kappa_eq_decayRatio (matchedCoupling_pos hq), matchedCoupling,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The fundamental face weight at the matched coupling is Ramanujan's ratio `2√q/(q + 1)`. -/
theorem kappa_matched_one {q : ℝ} (hq : 1 < q) :
    YMCentre.Toy2D.kappa (matchedCoupling q) 1 = 2 * √q / (q + 1) := by
  rw [kappa_matched hq]
  exact (r1_couplingStar hq).2

/-- **At the matched coupling every face weight past spin ½ is below the Ramanujan-edge ratio**: for `k ≥ 2`,
`0 < κ_k < a_k(2√q)/a_k(q + 1) < (2√q/(q + 1))^k`. -/
theorem flux_weight_matched {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 2 ≤ k) :
    0 < YMCentre.Toy2D.kappa (matchedCoupling q) k ∧
      YMCentre.Toy2D.kappa (matchedCoupling q) k < heckePow q (2 * √q) k / heckePow q (q + 1) k ∧
        heckePow q (2 * √q) k / heckePow q (q + 1) k < (2 * √q / (q + 1)) ^ k := by
  have h := wilson_lt_edge_couplingStar hq hk
  rw [show decayRatio 1 (couplingStar q) = 2 * √q / (q + 1) from (r1_couplingStar hq).2] at h
  rw [kappa_matched hq]
  exact ⟨decayRatio_pos k (RH.WilsonTorus.couplingStar_pos hq), h.1, h.2⟩

/-- **The 4D partition function at the matched coupling as a flux sum**: the face weight at spin `k/2` is
`(k + 1) W_k(β*(q))`. -/
theorem flux_sum_matched {L : ℕ} [NeZero L] {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : RH.CubeGlue.Face L → ℕ =>
        (∏ p, ((k p : ℝ) + 1) * decayRatio (k p) (couplingStar q)) * RH.CubeGlue.fluxAmp k)
      (StatementsV3.wilsonPartitionFunction 2 L (matchedCoupling q) /
        (Real.exp (-matchedCoupling q) * YMCentre.Toy2D.Zβ (matchedCoupling q)) ^ Fintype.card (RH.CubeGlue.Face L)) := by
  have h := RH.CubeGlue.flux_sum (L := L) (matchedCoupling_pos hq)
  simp only [kappa_matched hq] at h
  exact h

end RH.HeckeCoupling
