import Vendor.Whole.Dec29.PatchWide.Gap
import Vendor.Whole.Dec25.YmChainJoins.SliceRatio

/-!
# The gap is the strip, in complex time

Tom, 2026-12-29: "the gap is the strip".

The partition functions of the boxes `n × L³` are read as one function of the length: `Σ_{n ≥ 2} Z(n, L, L, L) zⁿ`, with `z = e^{−s}` and `s` a complex energy. The vacuum, of value `λ = e^E`, puts a pole at `s = E`. **The gap is the width of the strip beside it that holds no other pole.**

* `Strip N β L δ`: past the vacuum's own term `(λz)²/(1 − λz)` the series continues to a function without poles on `|z| < e^δ/λ`, that is `Re s > E − δ`.
* **`ratio_iff_strip`**: the transfer operator has the ratio `e^{−δ}` exactly when there is a strip of width `δ`. Every `N`, every side, every `β ≥ 0`, no hypothesis.
* **`gap_iff_strip`**: `UniformGap N β` is one width for every large side.
* `strip_every_side`: at a fixed side there is always a strip; **`strip_su2`**: for `SU(2)` and `β ≤ 11/25` one width does for every side.

**What kind of statement.** An exact restatement, by the spectrum of the transfer operator one way and Cauchy's coefficients the other. It moves no range. It is the form in which the prime number theorem has its error term: there the pole is that of `ζ` at `1`, and a strip of width `δ` without zeros is the error `x^{1−δ}`; here it is `Z(n) = λⁿ (1 + O(e^{−δ n}))`.

**Not the strip in the coupling.** `Lattice.lean` has that one: no zeros of `Z` at complex `β`. It gives the gap (`RH.ZeroFree.gap_of_noZeros`); the converse is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GapStrip

open MeasureTheory StatementsV3 Filter Topology Set Metric RH.TransferOperator RH.OneBox

/-- The vacuum's term `Σ_{n ≥ 2} (λ z)ⁿ`. -/
def vac (lam : ℝ) (z : ℂ) : ℂ := (lam * z) ^ 2 / (1 - lam * z)

/-- **A strip of width `δ` beside the vacuum's pole.** -/
def Strip (N : ℕ) (β : ℝ) (L : ℕ) (δ : ℝ) : Prop := ∃ lam : ℝ, 0 < lam ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (Real.exp δ / lam)) ∧
  ∀ z : ℂ, ‖z‖ < 1 / lam → HasSum (fun n : ℕ => (boxZ N β (n + 2) L L L : ℂ) * z ^ (n + 2)) (vac lam z + F z)

theorem hasSum_vac {lam : ℝ} (hl : 0 < lam) {z : ℂ} (hz : ‖z‖ < 1 / lam) : HasSum (fun n : ℕ => ((lam ^ (n + 2) : ℝ) : ℂ) * z ^ (n + 2)) (vac lam z) := by
  have h : ‖(lam : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    rwa [lt_div_iff₀ hl, mul_comm] at hz
  have := (hasSum_geometric_of_norm_lt_one h).mul_left (((lam : ℂ) * z) ^ 2)
  refine (this.congr_fun fun n => ?_)
  push_cast; ring

section spectrum

variable {ι : Type*} {ls : ι → ℝ} {i₀ : ι} {Z : ℕ → ℝ} (hnn : ∀ i, 0 ≤ ls i) (h0 : 0 < ls i₀) (hs : ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m) (Z m))
include hnn hs

theorem rest_ge {j : ι} (hj : j ≠ i₀) {m : ℕ} (hm : 2 ≤ m) : ls j ^ m ≤ Z m - ls i₀ ^ m := by
  classical
  have := sum_le_hasSum {i₀, j} (fun i _ => pow_nonneg (hnn i) m) (hs m hm)
  rw [Finset.sum_pair hj.symm] at this
  linarith

include h0

theorem rest_le {r : ℝ} (hr0 : 0 ≤ r) (hle : ∀ i, i ≠ i₀ → ls i ≤ r * ls i₀) (n : ℕ) : |Z (n + 2) - ls i₀ ^ (n + 2)| ≤ (r * ls i₀) ^ n * Z 2 := by
  classical
  have hrem : HasSum (fun i => if i = i₀ then 0 else ls i ^ (n + 2)) (Z (n + 2) - ls i₀ ^ (n + 2)) := by
    refine ((hs (n + 2) (by omega)).sub (hasSum_ite_eq i₀ (ls i₀ ^ (n + 2)))).congr_fun fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  have h1 : 0 ≤ Z (n + 2) - ls i₀ ^ (n + 2) := hrem.nonneg fun i => by split_ifs; exacts [le_rfl, pow_nonneg (hnn i) _]
  rw [abs_of_nonneg h1]
  refine hasSum_le (fun i => ?_) hrem ((hs 2 le_rfl).mul_left ((r * ls i₀) ^ n))
  split_ifs with hi
  · have := h0.le; positivity
  · rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i hi) n) (sq_nonneg _)

/-- **The strip from the ratio.** -/
theorem extend {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hle : ∀ i, i ≠ i₀ → ls i ≤ r * ls i₀) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (1 / (r * ls i₀))) ∧ ∀ z : ℂ, ‖z‖ < 1 / ls i₀ → HasSum (fun n : ℕ => (Z (n + 2) : ℂ) * z ^ (n + 2)) (vac (ls i₀) z + F z) := by
  have hrl : 0 < r * ls i₀ := mul_pos hr0 h0
  have hZ2 : 0 ≤ Z 2 := (hs 2 le_rfl).nonneg fun i => pow_nonneg (hnn i) 2
  set F : ℕ → ℂ → ℂ := fun n z => ((Z (n + 2) - ls i₀ ^ (n + 2) : ℝ) : ℂ) * z ^ (n + 2) with hF
  have bound : ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ n z, ‖z‖ ≤ ρ → ‖F n z‖ ≤ (r * ls i₀ * ρ) ^ n * (Z 2 * ρ ^ 2) := fun hρ n z hz => by
    rw [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    calc _ ≤ (r * ls i₀) ^ n * Z 2 * _ ^ (n + 2) := mul_le_mul (rest_le hnn h0 hs hr0.le hle n) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have sm : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 / (r * ls i₀) → Summable fun n : ℕ => (r * ls i₀ * ρ) ^ n * (Z 2 * ρ ^ 2) := fun hρ h => by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_right _
    rwa [lt_div_iff₀ hrl, mul_comm] at h
  refine ⟨fun z => ∑' n, F n z, fun z hz => ?_, fun z hz => ?_⟩
  · rw [mem_ball_zero_iff] at hz
    obtain ⟨ρ, h1, h2⟩ := exists_between hz
    have hρ : 0 ≤ ρ := (norm_nonneg z).trans h1.le
    have := Complex.differentiableOn_tsum_of_summable_norm (F := F) (sm hρ h2) (fun n => ((differentiable_id.pow (n + 2)).const_mul _).differentiableOn) (isOpen_ball (x := (0 : ℂ)) (ε := ρ)) fun n w hw => bound hρ n w (mem_ball_zero_iff.1 hw).le
    exact (this.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).differentiableWithinAt
  · have hz' : ‖z‖ < 1 / (r * ls i₀) := hz.trans_le (one_div_le_one_div_of_le hrl (by nlinarith))
    have e := (Summable.of_norm_bounded (sm (norm_nonneg z) hz') fun n => bound (norm_nonneg z) n z le_rfl).hasSum
    refine ((hasSum_vac h0 hz).add e).congr_fun fun n => ?_
    rw [hF]; push_cast; ring

end spectrum

/-- **Cauchy**: a power series near `0` that continues to the disc of radius `R` converges there. -/
theorem coeff_bound {a : ℕ → ℂ} {F : ℂ → ℂ} {R ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hF : DifferentiableOn ℂ F (ball 0 R)) (h : ∀ z : ℂ, ‖z‖ < ρ₀ → HasSum (fun n => a n * z ^ n) (F z)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < R) :
    ∃ M : ℝ, ∀ n, ‖a n‖ * ρ ^ n ≤ M := by
  obtain ⟨r, r1, r2⟩ := exists_between h1
  have hr0 : 0 < r := h0.trans r1
  lift r to NNReal using hr0.le
  have p1 : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r) 0 r := (hF.mono (closedBall_subset_ball r2)).hasFPowerSeriesOnBall (by exact_mod_cast hr0)
  have p2 : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ₀] with z hz
    rw [zero_add]
    refine (h z (mem_ball_zero_iff.1 hz)).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  rw [← p2.eq_formalMultilinearSeries p1.hasFPowerSeriesAt] at p1
  have p3 := p1.hasSum (y := (ρ : ℂ)) (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0.le, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 r1)
  obtain ⟨M, hM⟩ := p3.summable.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨M, fun n => ?_⟩
  have := hM (mem_range_self n)
  simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars, norm_mul, norm_pow, Complex.norm_real, abs_of_pos h0, mul_comm] using this

/-- **The ratio from the strip.** -/
theorem ratio_of_extend {ι : Type*} {ls : ι → ℝ} {i₀ : ι} {Z : ℕ → ℝ} (hnn : ∀ i, 0 ≤ ls i) (h0 : 0 < ls i₀) (htop : ∀ i, ls i ≤ ls i₀) (hs : ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m) (Z m))
    {lam δ : ℝ} (hl : 0 < lam) (hδ : 0 < δ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 (Real.exp δ / lam))) (h : ∀ z : ℂ, ‖z‖ < 1 / lam → HasSum (fun n : ℕ => (Z (n + 2) : ℂ) * z ^ (n + 2)) (vac lam z + F z)) (j : ι) (hj : j ≠ i₀) :
    ls j ≤ Real.exp (-δ) * ls i₀ := by
  set a : ℕ → ℂ := fun n => if n < 2 then 0 else ((Z n - lam ^ n : ℝ) : ℂ) with ha
  have h' : ∀ z : ℂ, ‖z‖ < 1 / lam → HasSum (fun n => a n * z ^ n) (F z) := fun z hz => by
    have e := (h z hz).sub (hasSum_vac hl hz)
    rw [add_sub_cancel_left] at e
    have e2 := (hasSum_nat_add_iff (f := fun n => a n * z ^ n) 2).1 (e.congr_fun fun n => by
      simp only [ha, show ¬ n + 2 < 2 by omega, if_false]; push_cast; ring)
    simpa [ha, Finset.sum_range_succ] using e2
  -- the coefficients on every smaller disc
  have cb : ∀ ρ, 0 < ρ → ρ < Real.exp δ / lam → ∃ M : ℝ, ∀ n, 2 ≤ n → |Z n - lam ^ n| * ρ ^ n ≤ M := fun ρ r0 r1 => by
    obtain ⟨M, hM⟩ := coeff_bound (one_div_pos.2 hl) hF h' r0 r1
    refine ⟨M, fun n hn => ?_⟩
    have := hM n
    simp only [ha, show ¬ n < 2 by omega, if_false, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hR : 1 / lam < Real.exp δ / lam := by gcongr; exact Real.one_lt_exp_iff.2 hδ
  obtain ⟨ρ₁, a1, a2⟩ := exists_between hR
  have ρ0 : 0 < ρ₁ := (one_div_pos.2 hl).trans a1
  obtain ⟨M, hM⟩ := cb ρ₁ ρ0 a2
  have hlρ : 1 < lam * ρ₁ := by rwa [div_lt_iff₀' hl] at a1
  -- `Z(n)/λⁿ → 1`
  have lim : Tendsto (fun n => Z n / lam ^ n) atTop (𝓝 1) := by
    have t1 : Tendsto (fun n : ℕ => M * (1 / (lam * ρ₁)) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (lam * ρ₁)) (by positivity) ((div_lt_one (by positivity)).2 hlρ)).const_mul M
      rwa [mul_zero] at this
    have t2 : Tendsto (fun n => Z n / lam ^ n - 1) atTop (𝓝 0) := squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have e : Z n / lam ^ n - 1 = (Z n - lam ^ n) * ρ₁ ^ n * (1 / (lam * ρ₁)) ^ n := by
        rw [one_div, inv_pow, mul_pow]; field_simp
      rw [e, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ρ₁ ^ n by positivity), Real.norm_of_nonneg (show 0 ≤ (1 / (lam * ρ₁)) ^ n by positivity)]
      exact mul_le_mul_of_nonneg_right (hM n hn) (by positivity)) t1
    simpa using t2.add_const 1
  have top : ls i₀ = lam := by
    refine le_antisymm ?_ ?_
    · by_contra hcon
      push Not at hcon
      have t3 : Tendsto (fun n : ℕ => (ls i₀ / lam) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hl).2 hcon)
      refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ t3) 1 lim
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [div_pow]
      exact div_le_div_of_nonneg_right (le_hasSum (hs n hn) i₀ fun i _ => pow_nonneg (hnn i) n) (by positivity)
    · by_contra hcon
      push Not at hcon
      have t3 : Tendsto (fun n : ℕ => Z 2 / ls i₀ ^ 2 * (ls i₀ / lam) ^ n) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hl).2 hcon)).const_mul (Z 2 / ls i₀ ^ 2)
        rwa [mul_zero] at this
      have := le_of_tendsto_of_tendsto lim t3 (by
        filter_upwards [eventually_ge_atTop 2] with n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have b : Z (m + 2) ≤ ls i₀ ^ m * Z 2 := hasSum_le (fun i => by rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (htop i) m) (sq_nonneg _)) (hs (m + 2) hn) ((hs 2 le_rfl).mul_left _)
        have e : Z 2 / ls i₀ ^ 2 * (ls i₀ / lam) ^ (m + 2) = ls i₀ ^ m * Z 2 / lam ^ (m + 2) := by rw [div_pow, pow_add (ls i₀)]; field_simp
        rw [e]
        exact div_le_div_of_nonneg_right b (by positivity))
      linarith
  rw [top]
  -- every other value on every smaller disc
  have key : ∀ ρ, 0 < ρ → ρ < Real.exp δ / lam → ls j * ρ ≤ 1 := fun ρ r0 r1 => by
    obtain ⟨M, hM⟩ := cb ρ r0 r1
    by_contra hcon
    push Not at hcon
    obtain ⟨n, h1, h2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hcon).eventually (eventually_gt_atTop M)).and (eventually_ge_atTop 2)).exists
    have h3 := rest_ge (i₀ := i₀) hnn hs hj h2
    rw [top] at h3
    have h4 := (mul_le_mul_of_nonneg_right (h3.trans (le_abs_self _)) (by positivity : (0 : ℝ) ≤ ρ ^ n)).trans (hM n h2)
    rw [← mul_pow] at h4
    linarith
  rcases (hnn j).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  have hle : Real.exp δ / lam ≤ 1 / ls j := le_of_forall_lt_imp_le_of_dense fun ρ hρ => by
    rcases le_or_gt ρ 0 with h | h
    · exact h.trans (by positivity)
    · rw [le_div_iff₀ hz, mul_comm]; exact key ρ h hρ
  rw [div_le_div_iff₀ hl hz, one_mul] at hle
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos δ), mul_comm]
  exact hle

/-- **At one side, the ratio of the transfer operator is the strip.** -/
theorem ratio_iff_strip {N L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) : HasRatio (transfer N L β) (Real.exp (-δ)) ↔ Strip N β L δ := by
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  constructor
  · intro h
    obtain ⟨ι, e, ls, i₀, hnn, -, h0, hle, hs⟩ := RH.YmChainJoins.spectrum_of_hasRatio hβ hr1 h
    obtain ⟨F, f1, f2⟩ := extend (Z := fun m => boxZ N β m L L L) hnn h0 hs (Real.exp_pos _) hr1 hle
    refine ⟨ls i₀, h0, F, ?_, f2⟩
    have e : 1 / (Real.exp (-δ) * ls i₀) = Real.exp δ / ls i₀ := by rw [Real.exp_neg]; field_simp
    rwa [e] at f1
  · rintro ⟨lam, hl, F, hF, h⟩
    obtain ⟨r, hr0, hr, hR⟩ := transfer_hasRatio N L hβ
    obtain ⟨ι, e, ls, i₀, hnn, he, h0, hle, hs⟩ := RH.YmChainJoins.spectrum_of_hasRatio hβ hr hR
    have htop : ∀ i, ls i ≤ ls i₀ := fun i => by
      by_cases hi : i = i₀
      · rw [hi]
      · exact (hle i hi).trans (mul_le_of_le_one_left h0.le hr.le)
    exact hasRatio_of_eigenbasis e (transfer_symm N L β) he hnn h0 (Real.exp_pos _).le fun j hj => ratio_of_extend (Z := fun m => boxZ N β m L L L) hnn h0 htop hs hl hδ hF h j hj

/-- **The gap is the strip**: the lattice theory has its gap in every volume exactly when one strip of positive width beside the vacuum's pole is free of poles for every large side. -/
theorem gap_iff_strip {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Strip N β L δ := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    exact ⟨δ, hδ, L₀, fun L _ hL => (ratio_iff_strip hβ hδ).1 (h L hL)⟩
  · rintro ⟨δ, hδ, L₀, h⟩
    exact ⟨δ, hδ, L₀, fun L _ hL => (ratio_iff_strip hβ hδ).2 (h L hL)⟩

/-- At a fixed side there is always a strip; its width may depend on the side. -/
theorem strip_every_side (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) : ∃ δ : ℝ, 0 < δ ∧ Strip N β L δ := by
  obtain ⟨r, hr0, hr, lam, Ω, h1, h2, h3, h4⟩ := transfer_hasRatio N L hβ
  have hm : 0 < max r (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hm1 : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  refine ⟨-Real.log (max r (1 / 2)), neg_pos.2 (Real.log_neg hm hm1), (ratio_iff_strip hβ (neg_pos.2 (Real.log_neg hm hm1))).1 ?_⟩
  rw [neg_neg, Real.exp_log hm]
  exact ⟨lam, Ω, h1, h2, h3, fun f hf => (h4 f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1.le) (norm_nonneg _))⟩

/-- **One strip for every volume, for `SU(2)` up to `11/25`.** -/
theorem strip_su2 {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) : ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Strip 2 β L δ := (gap_iff_strip hβ).1 (RH.PatchWide.uniformGap_wide hβ hβ2)

end RH.GapStrip

end

#print axioms RH.GapStrip.ratio_iff_strip
#print axioms RH.GapStrip.gap_iff_strip
#print axioms RH.GapStrip.strip_su2
