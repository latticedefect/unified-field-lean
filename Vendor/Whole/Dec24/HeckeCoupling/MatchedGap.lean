import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit
import Vendor.Whole.Dec23.TransferOperator.SmallCoupling

/-!
# At large Hecke degree the matched coupling is in the 4D uniform-gap range

* `couplingStar_lt`: `2√q/(q + 1) < r₁(β₀)` gives `β*(q) < β₀` (`r₁` is strictly increasing).
* `tendsto_ramanujan_ratio`, **`tendsto_couplingStar`**, `tendsto_matchedCoupling`: as `q → ∞`, Ramanujan's ratio
  `2√q/(q + 1)` tends to `0`, so the bridge coupling `β*(q)` and the matched coupling `2β*(q)` tend to `0`.
* `plaq_two`, `exp_neg_plaq_two`: at `N = 2` the plaquette density of `RH.TransferOperator` is `1 − ½ Re tr`, so its weight
  `e^{−β·plaq}` is `e^{−β}` times Seth's `plaqWeight β`: the coupling of the 4D transfer operator at `N = 2` is the lattice
  coupling of `matchedCoupling`.
* **`matched_uniformGap`**: there is `q₀ > 1` such that `UniformGap 2 (matchedCoupling q)` for every `q ≥ q₀`.

Why it is here: it joins the Hecke side of the class–gauge bridge (`RH.ClassGaugeBridge.couplingStar`,
`RH.YangMillsTheta.matchedCoupling`) to the 4D SU(2) Wilson transfer operator's volume-uniform gap at small coupling
(`RH.TransferOperator.uniformGap_small`), the open input `RH.TransferOperator.UniformGap` at the strong end.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open Real Filter Topology RH.ClassGaugeBridge RH.YangMillsTheta

/-- `2√q/(q + 1) < r₁(β₀)` places the bridge coupling below `β₀`. -/
theorem couplingStar_lt {q β₀ : ℝ} (hq : 1 < q) (h : 2 * √q / (q + 1) < r1 β₀) : couplingStar q < β₀ := by
  rw [← (r1_couplingStar hq).2] at h
  exact r1_strictMono.lt_iff_lt.1 h

/-- `2√q/(q + 1) ≤ 2/√q` for `q > 0`. -/
theorem ramanujan_ratio_le {q : ℝ} (hq : 0 < q) : 2 * √q / (q + 1) ≤ 2 / √q := by
  have hs := Real.sqrt_pos.2 hq
  rw [div_le_div_iff₀ (by linarith) hs, mul_assoc, Real.mul_self_sqrt hq.le]
  linarith

/-- **Ramanujan's ratio tends to zero**: `2√q/(q + 1) → 0` as `q → ∞`. -/
theorem tendsto_ramanujan_ratio : Tendsto (fun q : ℝ => 2 * √q / (q + 1)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun q : ℝ => 2 / √q) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2
    rw [mul_zero] at h
    exact h.congr fun q => by simp [div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have := Real.sqrt_nonneg q
    positivity
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact ramanujan_ratio_le hq

/-- **The bridge coupling tends to zero at large Hecke degree**: `β*(q) → 0` as `q → ∞`. -/
theorem tendsto_couplingStar : Tendsto couplingStar atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with q hq
    exact lt_of_lt_of_le ha (r1_couplingStar hq).1
  · filter_upwards [eventually_gt_atTop 1, tendsto_ramanujan_ratio.eventually (gt_mem_nhds (r1_pos ha))] with q hq h
    exact couplingStar_lt hq h

theorem tendsto_matchedCoupling : Tendsto matchedCoupling atTop (𝓝 0) := by
  have h := tendsto_couplingStar.const_mul 2
  rw [mul_zero] at h
  exact h

/-- At `N = 2` the plaquette density of the 4D transfer operator is `1 − ½ Re tr`. -/
theorem plaq_two (g : StatementsV3.SUN 2) : RH.TransferOperator.plaq 2 g = 1 - YMCentre.Compactified.halfReTr g := by
  unfold RH.TransferOperator.plaq YMCentre.Compactified.halfReTr
  norm_num

/-- **At `N = 2` the 4D plaquette weight is Seth's**: `e^{−β·plaq} = e^{−β} · plaqWeight β`. -/
theorem exp_neg_plaq_two (β : ℝ) (g : StatementsV3.SUN 2) :
    Real.exp (-(β * RH.TransferOperator.plaq 2 g)) = Real.exp (-β) * YMCentre.Toy2D.plaqWeight β g := by
  rw [plaq_two, YMCentre.Toy2D.plaqWeight, ← Real.exp_add]
  congr 1
  ring

/-- **At every Hecke degree from some `q₀` on, the 4D SU(2) Wilson transfer operator at the matched coupling has a gap
uniform in the volume**: `UniformGap 2 (matchedCoupling q)` for `q ≥ q₀`. -/
theorem matched_uniformGap : ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
    RH.TransferOperator.UniformGap 2 (matchedCoupling q) := by
  have h : ∀ᶠ q in atTop, 1 < q ∧ couplingStar q < 1 / 320 :=
    (eventually_gt_atTop 1).and (tendsto_couplingStar.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 h
  refine ⟨max Q 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hQ q (le_trans (le_max_left _ _) hq)
  have h0 := (r1_couplingStar h1).1
  refine RH.TransferOperator.uniformGap_small 2 ?_ ?_
  · unfold matchedCoupling; linarith
  · unfold matchedCoupling; linarith

end RH.HeckeCoupling
