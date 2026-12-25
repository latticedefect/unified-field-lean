import Vendor.Whole.Dec25.RootIILimit.RunGap
import Vendor.Whole.Dec25.RootIILimit.SeedRun
import Vendor.Whole.Dec25.RootIILimit.WindowStatement
import Vendor.Whole.Dec25.CircleBox.SpaceGap

/-!
# An upper bound on the gap of the evolution, and what it forces on the coupling factor

The insertions of `RootIIWindow` may have a slope up to `C/√(ħ Z)` (`Normalised`; the window statement calls this reading them in units of their own fluctuation, but `Normalised` is only an
upper bound on the slope: no theorem here relates it to a variance, and the zero insertions satisfy it). `gap_le_scale` (`RunGap.lean`) at the scale `S = 1/√(ħ Z)` says
`ħ Z (n + 1) · gapN ≤ C`. The rate of the evolution is `ħ Z (n + 1)/2L`, so the left side is `2L` times the gap of the evolution in units of the time `τ`. What is proved is a bound from
above, on one side only; it is not an equation for `Z`. Where the limit fields exist, and with `weakGap`, it forces `Z ħ n → 0`.
Everything is at one `ħ > 0` and one `L > 0`, at every time `τ`, for any renormalisation `Z > 0`.

* **`rate_gap_bounded`** (P1): normalised insertions: `rate · gapN ≤ B` for all `n`; `physGap_bounded`: the same for `CircleBox.physGap`, which is `e^τ` times it (`physGap_eq_rate`).
* **`rate_gap_zero`** (P2): insertions of bounded slope: `rate · gapN → 0`.
* **`Z_zero_normalised`** (P3): normalised insertions force `Z ħ n → 0`. `core_Z_zero` said this for bounded slopes only. It is the argument of `core_Z_zero` run along a subsequence, not a new
  mechanism: where `Z` stays above `z > 0` along a subsequence the normalised slopes are bounded there.
* **`coupling_floor`** (P4): bounded slopes, any coupling `g`: one `ε₀ > 0` with `ε₀ < eps g n τ` for all large `n`, at every `τ`. `coupling_floor_normalised`: the same for normalised insertions and `gRen`.
* **`box_time`**, `box_time_bounded` (P5): the time a box of the one-box method needs: at least a constant in units of `τ` for normalised insertions, at least `c (n + 1)` in lattice units for bounded slopes.
* **`log_zero_of_expGap`** (P6), **conditional on `ExpGap T`, which is not proved**: normalised insertions force `ħ Z log(n + 1) → 0`; so the logarithmic point `zLog` is excluded (`zLog_excluded_of_expGap`).
* **`root_gap_bound`** (P7): the last conjunct of `GowdyExistenceWith` with `Normalised Z A` and `Z > 0` gives `Z ħ n → 0` and the bound of P1 at every `ħ > 0`. `exists_gap_bound`: so does
  `GowdyExistenceWith` with `Renormalised'` and `Normalised`; `renWindow_iff_of_limits`: where the limit fields exist, the first clause of `InWindow` inside `RenWindow` is forced by the rest.
  For data already in `RenWindow` the conclusion `Z → 0` is a hypothesis (`InWindow`); what is new there is the bound, and that the clause is redundant.

**Against the static circle.** `CircleBox.CoreAt.gap_bounded` (`CircleBox/Physical.lean`) has a conclusion of the same form, `∃ B, ∀ n, physGap T L g n ≤ B`, as `physGap_bounded` here. The
hypotheses are different and neither set contains the other: there one coupling that does not depend on the time, with the Euclidean bounds `UniformTime`, `UniformField` and the clause
`SpeedOne`, and no slopes; here the couplings of the time `τ`, limit fields in real time, and slopes at most `C/√(ħ Z)`.

Each of P1 to P6 is stated from the limit fields (`HasFields`) and, with the suffix `_core`, from `CoreInputs'`.

**These are necessary conditions.** No instance of `CoreInputs'` is known in the tree and neither `HasFields` nor `RootIIWindow` is known to be satisfiable. For the insertions `f/√Z` with `Z → 0`,
which are not bounded in the number of points, the field `tests` of `CoreInputs'` is not proved: `uniformTests_seed` needs a bound in the sup norm and `not_uniformTests_unbounded` shows
it can fail without one (`SliceTests.lean`). More is proved in `RunTests.lean` (from an independent checker's argument on this module): with a constant test function `UniformTests` forces the
average of each `f v` over the points of the lattice to tend to `0` in probability in the starting states (`tendsto_charFun_of_uniformTests`), so it fails when some `f v ≥ c > 0`
(`not_uniformTests_scaled`), there are no limit fields either (`not_hasFields_scaled`), and `RenWindow` admits such observables (`renWindow_not_core`). For centred insertions it is open. An upper bound on the gap is no gap: nothing here bounds `rate · gapN` from below.

Used by name: `gap_le_scale`, `HasFields`, `hasFields_of_core_gRen`, `hasFields_of_root` (`RunGap.lean`), `core_Z_zero` (`SeedRun.lean`), `gRen_rate` (`Root/LatticeFlow.lean`), `gRen_eps` (`Root/Lattice.lean`),
`leaves_window`, `physGap` (`CircleBox/Physical.lean`), `gap_of_box` (`CircleBox/SpaceGap.lean`), `weakGap` (`FlipGap.lean`), `ExpGap`, `zLog`, `zLog_window`, `InWindow` (`WindowCore.lean`),
`Normalised`, `RenWindow` (`WindowStatement.lean`), `GowdyExistenceWith`, `Renormalised'` (`Statement.lean`), `Real.continuous_mul_log` (Mathlib). The proof of `log_zero_of_expGap` follows
`core_log_of_expGap` with one more term, `z log z → 0`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ}

/-! ## 1. Any coupling, slopes bounded in the number of points -/

/-- **P4. The coupling of neighbouring points stays above one `ε₀ > 0` for all large `n`, at every time**, for any coupling `g` and insertions whose slope is bounded in `n` at every time.
`ε₀` does not depend on the time. -/
theorem coupling_floor {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L) (hV : Laws V)
    (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v)) (H : HasFields T L g A V) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ, ∀ᶠ n in atTop, ε₀ < eps g n τ := by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := weakGap T
  refine ⟨ε₀, h0, fun τ => ?_⟩
  obtain ⟨C, hC⟩ := gap_le_scale (S := fun _ => 1) (τ := τ) hL hV (fun _ => one_pos) (by simpa using hA τ) H
  obtain ⟨M, hM⟩ := exists_nat_gt (C / γ)
  filter_upwards [eventually_ge_atTop M] with n hn
  by_contra h
  push Not at h
  have k := (mul_le_mul_of_nonneg_left (hg n _ (eps_nonneg g n τ) h) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hC n)
  have k3 : (M : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hγ] at hM
  nlinarith

/-- P4 from `CoreInputs'`, for couplings with the flow data. -/
theorem coupling_floor_core {g c : ℕ → ℝ → ℝ} {ε' : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L)
    (hd : ∀ n τ, HasDerivAt (eps g n) (ε' n τ) τ) (hc : ∀ n, Continuous (ε' n)) (hr : ∀ n, Continuous (rate L g c n)) (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L g A V ρ θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ, ∀ᶠ n in atTop, ε₀ < eps g n τ :=
  coupling_floor hL (laws_of_flow hV) hA (hasFields_of_core hL hd hc hr hV I)

/-! ## 2. The Gowdy couplings: two identities -/

/-- **The two units of the gap**: `physGap`, with the scale of the coupling at the time `τ` and no lapse, is `e^τ` times the gap of the evolution in the time `τ`. -/
theorem physGap_eq_rate (Z : ℝ → ℕ → ℝ) (ħ τ : ℝ) (n : ℕ) : CircleBox.physGap T L (fun m => gRen Z ħ m τ) n =
    Real.exp τ * (rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ)) := by
  have e : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  show (scaleL L (fun m => gRen Z ħ m τ) n : ℝ) * gapN T n (eps (gRen Z ħ) n τ) =
    Real.exp τ * (Real.exp (-τ) * (scaleL L (fun m => gRen Z ħ m τ) n : ℝ) * gapN T n (eps (gRen Z ħ) n τ))
  linear_combination (-(scaleL L (fun m => gRen Z ħ m τ) n : ℝ) * gapN T n (eps (gRen Z ħ) n τ)) * e

/-- **A coupling that stays above one `ε₀ > 0` at every time forces `Z → 0`**: at late times `e^{−2τ}/(ħZ)² > ε₀` is a small bound on `ħZ`. -/
theorem Z_zero_of_floor {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (H : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ, ∀ᶠ n in atTop, ε₀ < eps (gRen Z ħ) n τ) :
    Tendsto (fun n => Z ħ n) atTop (𝓝 0) := by
  obtain ⟨e, he, h⟩ := H
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hZ n), fun z hz => ?_⟩
  have ht : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * z) ^ 2) atTop (𝓝 (0 / (ħ * z) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_le_const he).exists
  filter_upwards [h τ] with n hn
  by_contra hlt
  push Not at hlt
  rw [gRen_eps n (mul_pos hħ (hZ n)).le] at hn
  refine absurd (hn.trans_le (le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_) hτ)) (lt_irrefl _)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt hħ.le) 2

section fields

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
include hħ hZ hL hV

/-! ## 3. From the limit fields, normalised insertions -/

section normalised

variable (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n v)) (H : HasFields T L (gRen Z ħ) (fun _ => A) V)
include hA H

/-- **P1. The gap of the evolution in the time `τ` is bounded in the number of points**, at every `τ`, for insertions of slope at most `C/√(ħ Z)`. A bound from above. -/
theorem rate_gap_bounded (τ : ℝ) : ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B := by
  have hs : ∀ n, 0 < 1 / √(ħ * Z ħ n) := fun n => by have := mul_pos hħ (hZ n); positivity
  obtain ⟨C, hC⟩ := gap_le_scale (S := fun n => 1 / √(ħ * Z ħ n)) (τ := τ) hL (laws_of_flow hV) hs (by simpa only [mul_one_div] using hA) H
  refine ⟨C / (2 * L), fun n => ?_⟩
  have hp := mul_pos hħ (hZ n)
  have k := hC n
  rw [div_pow, one_pow, Real.sq_sqrt hp.le, mul_one_div, le_div_iff₀ hp] at k
  rw [gRen_rate n hp hL, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- **P1 in the units of `CircleBox.physGap`.** -/
theorem physGap_bounded (τ : ℝ) : ∃ B : ℝ, ∀ n, CircleBox.physGap T L (fun m => gRen Z ħ m τ) n ≤ B := by
  obtain ⟨B, hB⟩ := rate_gap_bounded hħ hZ hL hV hA H τ
  exact ⟨Real.exp τ * B, fun n => by rw [physGap_eq_rate]; exact mul_le_mul_of_nonneg_left (hB n) (Real.exp_pos τ).le⟩

/-- **P4 for normalised insertions**: the coupling of neighbouring points stays above one `ε₀ > 0` for all large `n`, at every time. -/
theorem coupling_floor_normalised : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ, ∀ᶠ n in atTop, ε₀ < eps (gRen Z ħ) n τ := by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := weakGap T
  refine ⟨ε₀, h0, fun τ => ?_⟩
  obtain ⟨B, hB⟩ := physGap_bounded hħ hZ hL hV hA H τ
  have hpos : ∀ n, 0 < gRen Z ħ n τ := fun n => mul_pos (Real.sqrt_pos.2 (mul_pos hħ (hZ n))) (Real.exp_pos _)
  filter_upwards [CircleBox.leaves_window T hL hpos hB h0 hγ] with n hn
  by_contra h
  push Not at h
  exact absurd (hg n _ (eps_nonneg (gRen Z ħ) n τ) h) (not_le.2 (hn h))

/-- **P3. The renormalisation runs to `0`**, for insertions of slope at most `C/√(ħ Z)`, where the limit fields exist. -/
theorem Z_zero_normalised : Tendsto (fun n => Z ħ n) atTop (𝓝 0) := Z_zero_of_floor hħ hZ (coupling_floor_normalised hħ hZ hL hV hA H)

/-- **P5. A box of the one-box method needs a time bounded below, uniformly in the number of points**: if a box of `N ≤ n + 1` tables has defect at most `u < 1/20` after the time `t`, in
units of `τ`, then `t ≥ c`. -/
theorem box_time (τ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20) : ∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (t : ℝ), 2 ≤ N → Even N → N ≤ n + 1 → 0 < t →
    CircleBox.circleBox T (eps (gRen Z ħ) n τ) (rate L (gRen Z ħ) (cCl ħ) n τ * t) N ≤ u → c ≤ t := by
  obtain ⟨B, hB⟩ := rate_gap_bounded hħ hZ hL hV hA H τ
  have hl : 0 < -Real.log (5 * u) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have hB1 : 0 < |B| + 1 := by positivity
  refine ⟨-Real.log (5 * u) / (|B| + 1), div_pos hl hB1, fun n N t h2 he hN ht hD => ?_⟩
  have hr : 0 < rate L (gRen Z ħ) (cCl ħ) n τ := by
    have := mul_pos hħ (hZ n)
    rw [gRen_rate n this hL]; positivity
  have k := CircleBox.gap_of_box T (eps_nonneg (gRen Z ħ) n τ) (mul_pos hr ht) h2 he hu0 hu hD (n + 1) hN
  have k1 : -Real.log (5 * u) / (rate L (gRen Z ħ) (cCl ħ) n τ * t) ≤ gapN T n (eps (gRen Z ħ) n τ) := k
  rw [div_le_iff₀ (mul_pos hr ht)] at k1
  rw [div_le_iff₀ hB1]
  have k2 := mul_le_mul_of_nonneg_right ((hB n).trans ((le_abs_self B).trans (by linarith : |B| ≤ |B| + 1))) ht.le
  linarith

/-- **P6, conditional on `ExpGap T`: `ħ Z log(n + 1) → 0`** for normalised insertions. `ExpGap` is a named proposition that is not proved in the tree. -/
theorem log_zero_of_expGap (HG : ExpGap T) : Tendsto (fun n : ℕ => ħ * Z ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hg⟩ := HG
  have h0 := (Z_zero_normalised hħ hZ hL hV hA H).const_mul ħ
  rw [mul_zero] at h0
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  have ht : Tendsto (fun τ : ℝ => C * Real.exp (-τ)) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  rw [mul_zero] at ht
  obtain ⟨τ, hτ⟩ := (ht.eventually_lt_const (half_pos hη)).exists
  obtain ⟨B, hB⟩ := rate_gap_bounded hħ hZ hL hV hA H τ
  set K := (|B| + 1) * (2 * L) / c with hKd
  have hK : 0 < K := by positivity
  have h1 : Tendsto (fun n => ħ * Z ħ n * Real.log K - ħ * Z ħ n * Real.log (ħ * Z ħ n)) atTop (𝓝 0) := by
    have a := h0.mul_const (Real.log K)
    have b := (Real.continuous_mul_log.tendsto 0).comp h0
    simpa using a.sub b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hη))
  refine ⟨N, fun n hn => ?_⟩
  have hp := mul_pos hħ (hZ n)
  have hN' := hN n hn
  have k0 := hB n
  rw [gRen_rate n hp hL] at k0
  have k1 := hg n _ (eps_nonneg (gRen Z ħ) n τ)
  have k2 : √(eps (gRen Z ħ) n τ) = Real.exp (-τ) / (ħ * Z ħ n) := by
    rw [gRen_eps n hp.le, Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_sq hp.le]
    congr 1
    rw [show -2 * τ = -τ + -τ by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [k2] at k1
  set z := ħ * Z ħ n with hz
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hp.le (log_nonneg' n))]
  have k3 : ((n : ℝ) + 1) * Real.exp (-(C * (Real.exp (-τ) / z))) ≤ K / z := by
    have a := (mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ z * ((n : ℝ) + 1) / (2 * L))).trans (k0.trans ((le_abs_self B).trans (by linarith : |B| ≤ |B| + 1)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * L)] at a
    rw [hKd, div_div, le_div_iff₀ (mul_pos hc hp)]
    linarith
  have k4 := Real.log_le_log (by positivity) k3
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hK.ne' hp.ne'] at k4
  have k5 := mul_le_mul_of_nonneg_left k4 hp.le
  have e : z * (Real.log ((n : ℝ) + 1) + -(C * (Real.exp (-τ) / z))) = z * Real.log ((n : ℝ) + 1) - C * Real.exp (-τ) := by field_simp; ring
  rw [e] at k5
  linarith

end normalised

/-! ## 4. From the limit fields, insertions of bounded slope -/

section bounded

variable (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (H : HasFields T L (gRen Z ħ) (fun _ => A) V)
include hA H

/-- The renormalisation runs to `0`, from the limit fields: the form of `core_Z_zero` that applies to `GowdyExistenceWith`. -/
theorem Z_zero_bounded : Tendsto (fun n => Z ħ n) atTop (𝓝 0) := Z_zero_of_floor hħ hZ (coupling_floor hL (laws_of_flow hV) (fun _ => hA) H)

/-- **P2. With insertions of bounded slope the gap of the evolution tends to `0`**, at every time. -/
theorem rate_gap_zero (τ : ℝ) : Tendsto (fun n => rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := gap_le_scale (S := fun _ => 1) (τ := τ) hL (laws_of_flow hV) (fun _ => one_pos) (by simpa using hA) H
  have h0 : Tendsto (fun n => ħ * Z ħ n / (2 * L) * C) atTop (𝓝 0) := by
    simpa using (((Z_zero_bounded hħ hZ hL hV hA H).const_mul ħ).div_const (2 * L)).mul_const C
  have hr : ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ = ħ * Z ħ n / (2 * L) * ((n : ℝ) + 1) := fun n => by
    rw [gRen_rate n (mul_pos hħ (hZ n)) hL]; ring
  have hq : ∀ n, 0 ≤ ħ * Z ħ n / (2 * L) := fun n => by have := mul_pos hħ (hZ n); positivity
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h0
  · rw [hr]
    exact mul_nonneg (mul_nonneg (hq n) (by positivity)) (gapN_pos T n (eps_nonneg _ _ _)).le
  · rw [hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hC n) (hq n)

/-- **P5 with bounded slopes**: in lattice units the time of a box grows at least like the number of points. -/
theorem box_time_bounded (τ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20) : ∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (t : ℝ), 2 ≤ N → Even N → N ≤ n + 1 → 0 < t →
    CircleBox.circleBox T (eps (gRen Z ħ) n τ) t N ≤ u → c * ((n : ℝ) + 1) ≤ t := by
  obtain ⟨C, hC⟩ := gap_le_scale (S := fun _ => 1) (τ := τ) hL (laws_of_flow hV) (fun _ => one_pos) (by simpa using hA) H
  have hl : 0 < -Real.log (5 * u) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have hB1 : 0 < |C| + 1 := by positivity
  refine ⟨-Real.log (5 * u) / (|C| + 1), div_pos hl hB1, fun n N t h2 he hN ht hD => ?_⟩
  have k1 : -Real.log (5 * u) / t ≤ gapN T n (eps (gRen Z ħ) n τ) := CircleBox.gap_of_box T (eps_nonneg (gRen Z ħ) n τ) ht h2 he hu0 hu hD (n + 1) hN
  rw [div_le_iff₀ ht] at k1
  have k3 : ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) ≤ |C| + 1 := by
    have := hC n
    rw [one_pow, mul_one] at this
    linarith [le_abs_self C]
  rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
  have k4 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  have k5 := mul_le_mul_of_nonneg_right k3 ht.le
  linarith

end bounded

/-! ## 5. The same from `CoreInputs'` -/

section core

variable {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ)
include I

section normalised

variable (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n v))
include hA

/-- P1 from `CoreInputs'`. -/
theorem rate_gap_bounded_core (τ : ℝ) : ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B :=
  rate_gap_bounded hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) τ

/-- P1 from `CoreInputs'`, in the units of `physGap`. -/
theorem physGap_bounded_core (τ : ℝ) : ∃ B : ℝ, ∀ n, CircleBox.physGap T L (fun m => gRen Z ħ m τ) n ≤ B :=
  physGap_bounded hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) τ

/-- P3 from `CoreInputs'`. -/
theorem Z_zero_normalised_core : Tendsto (fun n => Z ħ n) atTop (𝓝 0) := Z_zero_normalised hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I)

/-- P5 from `CoreInputs'`. -/
theorem box_time_core (τ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20) : ∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (t : ℝ), 2 ≤ N → Even N → N ≤ n + 1 → 0 < t →
    CircleBox.circleBox T (eps (gRen Z ħ) n τ) (rate L (gRen Z ħ) (cCl ħ) n τ * t) N ≤ u → c ≤ t :=
  box_time hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) τ hu0 hu

/-- P6 from `CoreInputs'`. Conditional on `ExpGap T`, which is not proved. -/
theorem log_zero_of_expGap_core (HG : ExpGap T) : Tendsto (fun n : ℕ => ħ * Z ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 0) :=
  log_zero_of_expGap hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) HG

end normalised

section bounded

variable (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v))
include hA

/-- P2 from `CoreInputs'`. -/
theorem rate_gap_zero_core (τ : ℝ) : Tendsto (fun n => rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ)) atTop (𝓝 0) :=
  rate_gap_zero hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) τ

/-- P5 with bounded slopes, from `CoreInputs'`. -/
theorem box_time_bounded_core (τ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20) : ∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (t : ℝ), 2 ≤ N → Even N → N ≤ n + 1 → 0 < t →
    CircleBox.circleBox T (eps (gRen Z ħ) n τ) t N ≤ u → c * ((n : ℝ) + 1) ≤ t :=
  box_time_bounded hħ hZ hL hV hA (hasFields_of_core_gRen hħ hZ hL hV I) τ hu0 hu

end bounded

end core

end fields

/-! ## 6. The logarithmic point -/

/-- **The logarithmic point has no limit fields with normalised insertions. Conditional on `ExpGap T`**, which is not proved. `zLog_excluded` is the case of bounded slopes, from `CoreInputs'`. -/
theorem zLog_excluded_of_expGap (HG : ExpGap T) {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen zLog ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * zLog ħ n)) (A n v)) :
    ¬ HasFields T L (gRen zLog ħ) (fun _ => A) V := fun H => by
  have h1 := log_zero_of_expGap hħ (zLog_pos hħ) hL hV hA H HG
  have h2 := (zLog_window ħ hħ).1
  have h3 : Tendsto (fun n => zLog ħ n + ħ * zLog ħ n * Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have := log_nonneg' n
    rw [zLog]; field_simp
  have := tendsto_nhds_unique h3 (h2.add h1)
  norm_num at this

/-- The same for `CoreInputs'`. Conditional on `ExpGap T`, which is not proved. -/
theorem zLog_excluded_of_expGap_core (HG : ExpGap T) {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen zLog ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * zLog ħ n)) (A n v)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) :
    ¬ CoreInputs' T L (gRen zLog ħ) (fun _ => A) V ρ θ := fun I =>
  zLog_excluded_of_expGap HG hħ hL hV hA (hasFields_of_core_gRen hħ (zLog_pos hħ) hL hV I)

/-! ## 7. The statement for Root II -/

/-- **P7. What any proof of `GowdyExistenceWith` with normalised insertions must satisfy**, at every `ħ > 0`: the renormalisation runs to `0`, and at every time the gap of the evolution is
bounded in the number of points. The hypothesis `H` is the last conjunct of `GowdyExistenceWith`. A necessary condition: no choice that meets `H` is known. -/
theorem root_gap_bound (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (hN : Normalised Z A)
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimit L f Q) {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun n => Z ħ n) atTop (𝓝 0) ∧ ∀ τ, ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B :=
  ⟨Z_zero_normalised hħ (hZ ħ hħ) hL (hV ħ hħ) (hN ħ hħ) (hasFields_of_root H hħ),
    rate_gap_bounded hħ (hZ ħ hħ) hL (hV ħ hħ) (hN ħ hħ) (hasFields_of_root H hħ)⟩

/-- **The data of `GowdyExistenceWith` with `Renormalised'` and `Normalised` have `Z → 0` and the bound of P1**, on every circle. Conditional on that existence, which is not known. -/
theorem exists_gap_bound (H : GowdyExistenceWith (fun Z A f => Renormalised' Z A f ∧ Normalised Z A) T) : ∀ L : ℝ, 0 < L →
    ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
      Separating f ∧ Renormalised' Z A f ∧ Normalised Z A ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
        (∀ ħ, 0 < ħ → HasFields T L (gRen Z ħ) (fun _ => A ħ) (V ħ)) ∧ (∀ ħ, 0 < ħ → Tendsto (fun n => Z ħ n) atTop (𝓝 0)) ∧
          ∀ ħ, 0 < ħ → ∀ τ, ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B := fun L hL => by
  obtain ⟨f, Z, A, V, h1, ⟨h2, h3⟩, h4, h5⟩ := H L hL
  exact ⟨f, Z, A, V, h1, h2, h3, h4, fun ħ hħ => hasFields_of_root h5 hħ, fun ħ hħ => (root_gap_bound hL h2.Z_pos h4 h3 h5 hħ).1,
    fun ħ hħ => (root_gap_bound hL h2.Z_pos h4 h3 h5 hħ).2⟩

/-- **The first clause of the window is forced by the rest**: where the limit fields exist, `RenWindow` is `Renormalised'`, `Normalised` and the lower end `ħ Z (n + 1)² → ∞` of the window.
The lower end is not derived here. -/
theorem renWindow_iff_of_limits (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (H : ∀ ħ, 0 < ħ → HasFields T L (gRen Z ħ) (fun _ => A ħ) (V ħ)) :
    RenWindow Z A f ↔ Renormalised' Z A f ∧ Normalised Z A ∧ ∀ ħ, 0 < ħ → Tendsto (fun n : ℕ => ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) atTop atTop :=
  ⟨fun h => ⟨h.ren, h.unit, fun ħ hħ => (h.window ħ hħ).2⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, fun ħ hħ => ⟨Z_zero_normalised hħ (h1.Z_pos ħ hħ) hL (hV ħ hħ) (h2 ħ hħ) (H ħ hħ), h3 ħ hħ⟩, h2⟩⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.coupling_floor
#print axioms RH.GravityLaw.RootIILimit.coupling_floor_core
#print axioms RH.GravityLaw.RootIILimit.physGap_eq_rate
#print axioms RH.GravityLaw.RootIILimit.Z_zero_of_floor
#print axioms RH.GravityLaw.RootIILimit.rate_gap_bounded
#print axioms RH.GravityLaw.RootIILimit.physGap_bounded
#print axioms RH.GravityLaw.RootIILimit.coupling_floor_normalised
#print axioms RH.GravityLaw.RootIILimit.Z_zero_normalised
#print axioms RH.GravityLaw.RootIILimit.box_time
#print axioms RH.GravityLaw.RootIILimit.log_zero_of_expGap
#print axioms RH.GravityLaw.RootIILimit.Z_zero_bounded
#print axioms RH.GravityLaw.RootIILimit.rate_gap_zero
#print axioms RH.GravityLaw.RootIILimit.box_time_bounded
#print axioms RH.GravityLaw.RootIILimit.rate_gap_bounded_core
#print axioms RH.GravityLaw.RootIILimit.physGap_bounded_core
#print axioms RH.GravityLaw.RootIILimit.Z_zero_normalised_core
#print axioms RH.GravityLaw.RootIILimit.box_time_core
#print axioms RH.GravityLaw.RootIILimit.log_zero_of_expGap_core
#print axioms RH.GravityLaw.RootIILimit.rate_gap_zero_core
#print axioms RH.GravityLaw.RootIILimit.box_time_bounded_core
#print axioms RH.GravityLaw.RootIILimit.zLog_excluded_of_expGap
#print axioms RH.GravityLaw.RootIILimit.zLog_excluded_of_expGap_core
#print axioms RH.GravityLaw.RootIILimit.root_gap_bound
#print axioms RH.GravityLaw.RootIILimit.exists_gap_bound
#print axioms RH.GravityLaw.RootIILimit.renWindow_iff_of_limits
