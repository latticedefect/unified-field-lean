import Vendor.Whole.Jan01.DeepCentre.CentreIntegral
import Vendor.Whole.Dec31.DeepLine.Moments

/-!
# DeepCentre.CentreMoments: Conrad's condition from sub-Gaussian moments, for any coefficients with `|a(n)| ≤ 2 log n`

`RH.DeepLine.Moments.psiLittleO_of_subGaussian` for `ψ₀(χ, ·)`, with the partial sum `S(x) = Σ_{n ≤ x} a(n)` of any `a` with
`‖a(n)‖ ≤ 2 log n` (an elliptic curve's `Λ_E(n)/√n`, `RH.CurveExplicit.norm_curveC_le`): `S` moves by at most
`2 (u − x + 1) log u` from `x` to `u` (`slow_variationC`), so one exception to `|S(x)| ≤ ε √x log x` still costs an interval of
length `ε √x/8`, and `RH.DeepLine.Moments.growth` closes it as there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepCentre.Centre

open MeasureTheory Filter Topology

variable {a : ℕ → ℂ}

/-- The `2k`-th moment of `S(u)/√u` over `[X, X²]` against `du/u`. -/
def momentC (a : ℕ → ℂ) (k : ℕ) (X : ℝ) : ENNReal :=
  ∫⁻ u in Set.Icc X (X ^ 2), ENNReal.ofReal ((‖Ssum a u‖ / Real.sqrt u) ^ (2 * k) / u)

theorem slow_variationC (ha : ∀ n, ‖a n‖ ≤ 2 * Real.log n) {x u : ℝ} (hx : 1 ≤ x) (hxu : x ≤ u) :
    ‖Ssum a u - Ssum a x‖ ≤ 2 * ((u - x + 1) * Real.log u) := by
  have hu1 : 1 ≤ u := hx.trans hxu
  have hu0 : 0 < u := by linarith
  have hab : ⌊x⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hxu
  unfold Ssum
  rw [RH.DeepLine.Moments.sum_Icc_one_sub _ hab]
  calc _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊u⌋₊, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊u⌋₊, 2 * Real.log u := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ioc] at hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt hn.1)
        have hnu : (n : ℝ) ≤ u := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hu0.le)
        exact (ha n).trans (by linarith [Real.log_le_log (by linarith) hnu])
    _ = ((⌊u⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * (2 * Real.log u) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ (u - x + 1) * (2 * Real.log u) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith [Real.log_nonneg hu1])
        rw [Nat.cast_sub hab]
        have h1 := Nat.floor_le hu0.le
        have h2 := Nat.lt_floor_add_one x
        linarith
    _ = 2 * ((u - x + 1) * Real.log u) := by ring

theorem moment_lowerC (ha : ∀ n, ‖a n‖ ≤ 2 * Real.log n) {ε x : ℝ} (hε : 0 < ε)
    (h8 : 8 ≤ ε * Real.sqrt x) (hL : 1 ≤ Real.log x) (hs1 : 1 ≤ Real.sqrt x)
    (hsx : Real.sqrt x ≤ x - ε * Real.sqrt x / 8)
    (hbig : ε * (Real.sqrt x * Real.log x) < ‖Ssum a x‖) :
    ENNReal.ofReal ((ε * ⌊Real.log (Real.sqrt x)⌋₊) ^ (2 * ⌊Real.log (Real.sqrt x)⌋₊) / x *
        (ε * Real.sqrt x / 8)) ≤ momentC a ⌊Real.log (Real.sqrt x)⌋₊ (Real.sqrt x) := by
  have hs0 : 0 < Real.sqrt x := by linarith
  have hx0 : 0 < x := Real.sqrt_pos.1 hs0
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have hkle : (⌊Real.log (Real.sqrt x)⌋₊ : ℝ) ≤ Real.log x / 2 := by
    have := Nat.floor_le (show 0 ≤ Real.log (Real.sqrt x) by rw [hls]; linarith)
    exact this.trans hls.le
  set k := ⌊Real.log (Real.sqrt x)⌋₊ with hk
  set s := Real.sqrt x with hsdef
  set h := ε * s / 8 with hh
  have hpt : ∀ v ∈ Set.Icc (x - h) x,
      ENNReal.ofReal ((ε * k) ^ (2 * k) / x) ≤ ENNReal.ofReal ((‖Ssum a v‖ / Real.sqrt v) ^ (2 * k) / v) := by
    rintro v ⟨hv1, hv2⟩
    have hv1' : 1 ≤ v := (hs1.trans hsx).trans hv1
    have hv0 : 0 < v := by linarith
    have hsv := slow_variationC ha hv1' hv2
    have hxv : x - v ≤ h := by linarith
    have hL0 : 0 ≤ Real.log x := by linarith
    have hlow : ε * s * Real.log x / 2 ≤ ‖Ssum a v‖ := by
      have h1 := norm_sub_norm_le (Ssum a x) (Ssum a v)
      have h2 : 2 * ((x - v + 1) * Real.log x) ≤ 2 * ((h + 1) * Real.log x) := by nlinarith
      have h3 : 2 * ((h + 1) * Real.log x) ≤ ε * s * Real.log x / 2 := by
        rw [hh]
        nlinarith [mul_nonneg (sub_nonneg.2 h8) hL0]
      have h4 : ε * (s * Real.log x) = ε * s * Real.log x := by ring
      linarith
    have hratio : ε * k ≤ ‖Ssum a v‖ / Real.sqrt v := by
      have hsv' : Real.sqrt v ≤ s := Real.sqrt_le_sqrt hv2
      have hsvp : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
      rw [le_div_iff₀ hsvp]
      calc ε * k * Real.sqrt v ≤ ε * (Real.log x / 2) * s := by gcongr
        _ = ε * s * Real.log x / 2 := by ring
        _ ≤ ‖Ssum a v‖ := hlow
    apply ENNReal.ofReal_le_ofReal
    have hek : 0 ≤ ε * k := by positivity
    calc (ε * k) ^ (2 * k) / x ≤ (‖Ssum a v‖ / Real.sqrt v) ^ (2 * k) / x := by gcongr
      _ ≤ (‖Ssum a v‖ / Real.sqrt v) ^ (2 * k) / v := by gcongr
  calc ENNReal.ofReal ((ε * k) ^ (2 * k) / x * h)
      = ∫⁻ _ in Set.Icc (x - h) x, ENNReal.ofReal ((ε * k) ^ (2 * k) / x) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ∫⁻ v in Set.Icc (x - h) x, ENNReal.ofReal ((‖Ssum a v‖ / Real.sqrt v) ^ (2 * k) / v) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hpt))
    _ ≤ ∫⁻ v in Set.Icc s (s ^ 2), ENNReal.ofReal ((‖Ssum a v‖ / Real.sqrt v) ^ (2 * k) / v) :=
        lintegral_mono_set (by rw [hsq]; exact Set.Icc_subset_Icc hsx le_rfl)
    _ = momentC a k s := rfl

/-- **Conrad's condition at every `x`, from the moments**, for `‖a(n)‖ ≤ 2 log n`. -/
theorem littleO_of_subGaussianC (ha : ∀ n, ‖a n‖ ≤ 2 * Real.log n)
    (h : ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      momentC a ⌊Real.log X⌋₊ X ≤ ENNReal.ofReal (Real.log X * (C * ⌊Real.log X⌋₊) ^ ⌊Real.log X⌋₊)) :
    Tendsto (fun x : ℝ => ‖Ssum a x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨C, X₀, hC⟩ := h
  set C' := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have hup : ∀ X, X₀ ≤ X → 0 ≤ Real.log X → momentC a ⌊Real.log X⌋₊ X ≤
      ENNReal.ofReal ((⌊Real.log X⌋₊ + 1) * (C' * ⌊Real.log X⌋₊) ^ ⌊Real.log X⌋₊) := by
    intro X hX hL
    refine (hC X hX).trans (ENNReal.ofReal_le_ofReal ?_)
    set k := ⌊Real.log X⌋₊ with hk
    have h1 : (C * k) ^ k ≤ (C' * k) ^ k := by
      calc (C * k) ^ k ≤ |C * k| ^ k := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ (C' * k) ^ k := by
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : Real.log X ≤ k + 1 := (Nat.lt_floor_add_one _).le
    calc Real.log X * (C * k) ^ k ≤ Real.log X * (C' * k) ^ k := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ (k + 1) * (C' * k) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hmain : ∀ ε > 0, ∀ᶠ x in atTop, ‖Ssum a x‖ ≤ ε * (Real.sqrt x * Real.log x) := by
    intro ε hε
    obtain ⟨K, hK1, hK⟩ := RH.DeepLine.Moments.growth hε hC'0
    have hs := Real.tendsto_sqrt_atTop
    have hk : Tendsto (fun x => ⌊Real.log (Real.sqrt x)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp hs)
    filter_upwards [hs.eventually_ge_atTop X₀, hs.eventually_ge_atTop (8 / ε),
      hs.eventually_ge_atTop (1 + ε / 8), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hk.eventually_ge_atTop K] with x hX0 h8 h18 hL hKx
    by_contra hbig
    push Not at hbig
    have h8' : 8 ≤ ε * Real.sqrt x := by rw [div_le_iff₀ hε] at h8; linarith
    have hs1 : 1 ≤ Real.sqrt x := by linarith
    have hs0 : 0 < Real.sqrt x := by linarith
    have hx0 : 0 < x := Real.sqrt_pos.1 hs0
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    have hsx : Real.sqrt x ≤ x - ε * Real.sqrt x / 8 := by nlinarith
    have hlow := moment_lowerC ha hε h8' hL hs1 hsx hbig
    have hupx := hup (Real.sqrt x) hX0 (Real.log_nonneg hs1)
    set s := Real.sqrt x with hsdef
    set k := ⌊Real.log s⌋₊ with hkdef
    set R := ((k : ℝ) + 1) * (C' * k) ^ k with hR
    have hR0 : 0 ≤ R := by positivity
    have hreal := (ENNReal.ofReal_le_ofReal_iff hR0).1 (hlow.trans hupx)
    have hsne : s ≠ 0 := hs0.ne'
    set A := (ε * k) ^ (2 * k) with hA
    have e1 : A / x * (ε * s / 8) = A * ε / (8 * s) := by rw [hxs]; field_simp
    rw [e1, div_le_iff₀ (by positivity)] at hreal
    have hse : s ≤ Real.exp (k + 1) := ((Real.log_lt_iff_lt_exp hs0).1 (Nat.lt_floor_add_one _)).le
    have h3 : R * (8 * s) ≤ R * (8 * Real.exp (k + 1)) := by gcongr
    have h4 := hK k hKx
    have h5 : 8 * Real.exp (k + 1) * (k + 1) * (C' * k) ^ k = R * (8 * Real.exp (k + 1)) := by rw [hR]; ring
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hmain (ε / 2) (by positivity), eventually_gt_atTop 1] with x hx h1
  have hd : 0 < Real.sqrt x * Real.log x := mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos h1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hd]
  nlinarith

end RH.DeepCentre.Centre
