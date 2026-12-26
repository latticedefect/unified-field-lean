import Vendor.Whole.Dec26.NFExplicit.ZeroDensity
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_exists_far_point

/-!
# `g′/g` for a continuation of `(s − 1) ζ_K`: the left line and the good heights (2026-12-26)

Tom: "Close both nodes", "Build explicit_formula for ψ_K and zero_density by Jensen, closing von Koch for K".

The two bounds on `g′/g` that the contour of the explicit formula needs, for every number field `K` and every continuation
`g` of `(s − 1) ζ_K`:
* **`logDeriv_left_line`**: `|g′/g(¼ + it)| ≤ C log(|t| + 2)` for every `t`;
* **`good_height`**: in every `[Y, Y + 1]`, `Y ≥ 2`, a height `T` with `|g′/g(σ ± iT)| ≤ C log²(Y + 2)` on `¼ ≤ σ ≤ 2`.

Both come from Zeta23's partial fraction `logDeriv_partial_fraction_disk` on the disc of centre `2 + it`, radius
`R = 2.57`, with the bound of `ZeroDensity` (`disc_data`): there `g′/g(s) = Σ_{|ρ − s₀| ≤ 22R/25} m_ρ/(s − ρ) + O(log)` with
`Σ m_ρ = O(log)`. On `Re s = ¼` every zero is at distance `≥ ¼` (ERH for every continuation, `IsContinuation.zero_re`:
a zero with `Re ρ > 0` has `Re ρ = ½`). At a height chosen by Zeta23's `exists_far_point` from the `O(log Y)` ordinates of
the two discs at `2 ± iY`, every zero is at vertical distance `≥ 1/(2(#S + 1)) ≫ 1/log Y`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NFExplicit

open NumberField Complex

variable (K : Type) [Field K] [NumberField K]

/-- A continuation has finite order everywhere: it is entire and `g(1) ≠ 0`. -/
theorem order_ne_top (g : ℂ → ℂ) (hg : IsContinuation K g) (z : ℂ) : analyticOrderAt g z ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.1.analyticAt z
  refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ z) ?_
  rw [(hg.1.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.2.1]
  exact ENat.zero_ne_top

/-- A zero of a continuation has multiplicity `≥ 1`. -/
theorem one_le_order (g : ℂ → ℂ) (hg : IsContinuation K g) {ρ : ℂ} (hρ : g ρ = 0) :
    1 ≤ analyticOrderNatAt g ρ := by
  by_contra h
  have h0 : analyticOrderNatAt g ρ = 0 := by omega
  have : analyticOrderAt g ρ = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (order_ne_top K g hg ρ), h0]; rfl
  exact ((hg.1.analyticAt ρ).analyticOrderAt_eq_zero.mp this) hρ

/-- ERH for `g`, as the tree proves it for every continuation: a zero with `Re ρ > 0` is on `Re ρ = ½`. -/
theorem zero_re_of (g : ℂ → ℂ) (hg : IsContinuation K g) {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ : g ρ = 0) :
    ρ.re = 1 / 2 :=
  RH.InputJoins.DedekindFE.IsContinuation.zero_re (K := K) ⟨hg.1, hg.2.2⟩ hρ0 hρ

/-- `log max(2, A (|t| + 6)^B) ≤ K' log(|t| + 2)`. -/
theorem log_max_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ t : ℝ,
    Real.log (max 2 (A * (|t| + 6) ^ B)) ≤ K' * Real.log (|t| + 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  have hc3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨(Real.log (2 + A) + B * Real.log 3) / Real.log 2 + B, by positivity, fun t => ?_⟩
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hL : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) ht2
  have hp1 : (1 : ℝ) ≤ (|t| + 6) ^ B := Real.one_le_rpow (by linarith [abs_nonneg t]) hB
  have hmax : max 2 (A * (|t| + 6) ^ B) ≤ (2 + A) * (|t| + 6) ^ B := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hlog1 : Real.log (max 2 (A * (|t| + 6) ^ B)) ≤ Real.log (2 + A) + B * Real.log (|t| + 6) := by
    calc Real.log (max 2 (A * (|t| + 6) ^ B)) ≤ Real.log ((2 + A) * (|t| + 6) ^ B) :=
          Real.log_le_log (by positivity) hmax
      _ = Real.log (2 + A) + B * Real.log (|t| + 6) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  have hlog6 : Real.log (|t| + 6) ≤ Real.log 3 + Real.log (|t| + 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have hconst : Real.log (2 + A) + B * Real.log 3 ≤
      (Real.log (2 + A) + B * Real.log 3) / Real.log 2 * Real.log (|t| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hB3 := mul_le_mul_of_nonneg_left hlog6 hB
  calc Real.log (max 2 (A * (|t| + 6) ^ B)) ≤ Real.log (2 + A) + B * Real.log (|t| + 6) := hlog1
    _ ≤ ((Real.log (2 + A) + B * Real.log 3) / Real.log 2 + B) * Real.log (|t| + 2) := by nlinarith

/-- **The disc at `2 + it`** (Zeta23's partial fraction with the bound of `ZeroDensity`): the zeros `Z` within
`22R/25` of `2 + it`, `R = 2.57`, number `O(log(|t| + 2))` with multiplicity, and within `83R/100` of the centre
`g′/g(s) = Σ_Z m_ρ/(s − ρ) + O(log(|t| + 2))`. -/
theorem disc_data (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, g ρ = 0) ∧
    (∀ ρ : ℂ, g ρ = 0 → ‖ρ - (2 + t * I)‖ ≤ 22 / 25 * (257 / 100) → ρ ∈ Z) ∧
    ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ C * Real.log (|t| + 2) ∧
    ∀ s : ℂ, ‖s - (2 + t * I)‖ ≤ 83 / 100 * (257 / 100) → g s ≠ 0 →
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, B, hC, hB, hgr⟩ := continuation_growth K g hg
  obtain ⟨M, hM⟩ := dedekindZeta_lower K
  set A : ℝ := C * Real.exp M with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K', hK'0, hK'⟩ := log_max_le hA0 hB
  set R : ℝ := 257 / 100 with hR
  set κ : ℝ := 1 / Real.log ((24 / 25) / (22 / 25)) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨(κ + 44795000 / R) * K', by positivity, fun t => ?_⟩
  set s₀ : ℂ := 2 + t * I with hs₀
  have hs₀re : 1 < s₀.re := by simp [hs₀]
  have hzeta := hM t
  have hgs₀ : g s₀ = (s₀ - 1) * dedekindZeta K s₀ := hg.2.2 s₀ hs₀re
  have hn1 : 1 ≤ ‖s₀ - 1‖ := by
    have := Complex.abs_re_le_norm (s₀ - 1); simp [hs₀] at this ⊢; linarith
  have hlow : Real.exp (-M) ≤ ‖g s₀‖ := by
    rw [hgs₀, norm_mul]
    calc Real.exp (-M) = 1 * Real.exp (-M) := (one_mul _).symm
      _ ≤ ‖s₀ - 1‖ * ‖dedekindZeta K s₀‖ := mul_le_mul hn1 hzeta (Real.exp_pos _).le (by positivity)
  have hg0 : g s₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hlow)
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * R), ‖g w‖ ≤ max 2 (A * (|t| + 6) ^ B) * ‖g s₀‖ := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hwre : -1 / 2 ≤ w.re := by
      have := Complex.abs_re_le_norm (w - s₀)
      rw [Complex.sub_re] at this
      have hs : s₀.re = 2 := by simp [hs₀]
      rw [hs] at this
      have := (abs_le.mp (this.trans hw)).1
      norm_num [hR] at this ⊢; linarith
    have hwn : 1 + ‖w‖ ≤ |t| + 6 := by
      have h1 : ‖w‖ ≤ ‖s₀‖ + ‖w - s₀‖ := by
        have := norm_add_le s₀ (w - s₀); simpa using this
      have h2 : ‖s₀‖ ≤ 2 + |t| := by
        rw [hs₀]; refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_real]
      norm_num [hR] at hw; linarith
    have hgw := hgr w hwre
    have hp : (1 + ‖w‖) ^ B ≤ (|t| + 6) ^ B :=
      Real.rpow_le_rpow (by positivity) hwn hB
    have hexp : 1 ≤ Real.exp M * ‖g s₀‖ := by
      have := mul_le_mul_of_nonneg_left hlow (Real.exp_pos M).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc ‖g w‖ ≤ C * (1 + ‖w‖) ^ B := hgw
      _ ≤ C * (|t| + 6) ^ B := mul_le_mul_of_nonneg_left hp hC
      _ = C * (|t| + 6) ^ B * 1 := (mul_one _).symm
      _ ≤ C * (|t| + 6) ^ B * (Real.exp M * ‖g s₀‖) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = A * (|t| + 6) ^ B * ‖g s₀‖ := by rw [hA]; ring
      _ ≤ max 2 (A * (|t| + 6) ^ B) * ‖g s₀‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨Z, hZ, hcount, herr⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := g) (s₀ := s₀) (R := R)
    (B := max 2 (A * (|t| + 6) ^ B)) (by norm_num [hR]) (fun z _ => hg.1.analyticAt z) hg0
    (le_max_left _ _) hfB
  have hlogB := hK' t
  have hlogB0 : 0 ≤ Real.log (max 2 (A * (|t| + 6) ^ B)) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  refine ⟨Z, fun ρ hρ => ?_, fun ρ hρ hd => ?_, ?_, fun s hs hgs => ?_⟩
  · have hmem : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at hmem
    exact hmem.2
  · have hmem : ρ ∈ (↑Z : Set ℂ) := by
      rw [hZ]
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, Complex.dist_eq]
      exact hd
    exact hmem
  · calc ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ κ * Real.log (max 2 (A * (|t| + 6) ^ B)) := hcount
      _ ≤ κ * (K' * Real.log (|t| + 2)) := mul_le_mul_of_nonneg_left hlogB hκ0.le
      _ ≤ (κ + 44795000 / R) * K' * Real.log (|t| + 2) := by
          have : 0 ≤ 44795000 / R * K' * Real.log (|t| + 2) := by positivity
          nlinarith
  · have hsb : s ∈ Metric.closedBall s₀ (83 / 100 * R) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]; exact hs
    calc _ ≤ 44795000 / R * Real.log (max 2 (A * (|t| + 6) ^ B)) := herr s hsb hgs
      _ ≤ 44795000 / R * (K' * Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ ≤ (κ + 44795000 / R) * K' * Real.log (|t| + 2) := by
          have : 0 ≤ κ * K' * Real.log (|t| + 2) := by positivity
          nlinarith

/-- `‖Σ_Z m_ρ/(s − ρ)‖ ≤ (Σ_Z m_ρ)/δ` when every `ρ ∈ Z` is at distance `≥ δ` from `s`. -/
theorem norm_sum_div_le {g : ℂ → ℂ} {Z : Finset ℂ} {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ ρ ∈ Z, δ ≤ ‖s - ρ‖) :
    ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) / δ := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have hd := hfar ρ hρ
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ hd

/-- **`g′/g` on the line `Re s = ¼`**: `g(¼ + it) ≠ 0` and `|g′/g(¼ + it)| ≤ C log(|t| + 2)`. Every zero is at distance
`≥ ¼`: a zero with `Re ρ > 0` has `Re ρ = ½` (`IsContinuation.zero_re`). -/
theorem logDeriv_left_line (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    g ((1 / 4 : ℝ) + t * I) ≠ 0 ∧ ‖logDeriv g ((1 / 4 : ℝ) + t * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hd⟩ := disc_data K g hg
  refine ⟨5 * C, by positivity, fun t => ?_⟩
  obtain ⟨Z, hZ0, -, hZc, hZe⟩ := hd t
  set s : ℂ := (1 / 4 : ℝ) + t * I with hs
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hgs : g s ≠ 0 := by
    intro h
    have := zero_re_of K g hg (by rw [hsre]; norm_num) h
    rw [hsre] at this; norm_num at this
  have hdist : ‖s - (2 + t * I)‖ ≤ 83 / 100 * (257 / 100) := by
    have e : s - (2 + t * I) = ((-7 / 4 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfar : ∀ ρ ∈ Z, (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have h1 := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hsre] at h1
    rcases le_or_gt ρ.re 0 with h | h
    · refine le_trans ?_ h1
      rw [abs_of_pos (by linarith)]; linarith
    · have := zero_re_of K g hg h (hZ0 ρ hρ)
      rw [this] at h1
      refine le_trans ?_ h1
      norm_num
  have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  refine ⟨hgs, ?_⟩
  have h1 := hZe s hdist hgs
  have h2 := norm_sum_div_le (g := g) (by norm_num : (0 : ℝ) < 1 / 4) hfar
  calc ‖logDeriv g s‖ ≤ ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Real.log (|t| + 2) + (C * Real.log (|t| + 2)) / (1 / 4) := by
        refine add_le_add h1 (h2.trans ?_)
        exact div_le_div_of_nonneg_right hZc (by norm_num)
    _ = 5 * C * Real.log (|t| + 2) := by ring

/-- The step of `good_height` at one disc: at a point `s` within `83R/100` of the centre and at vertical distance `≥ δ`
from every zero of the disc, `g(s) ≠ 0` and `|g′/g(s)| ≤ CL + CL/δ`. -/
theorem far_point_bound {g : ℂ → ℂ} {Z : Finset ℂ} {s₀ s : ℂ} {C L δ : ℝ} (hδ : 0 < δ)
    (hZ2 : ∀ ρ : ℂ, g ρ = 0 → ‖ρ - s₀‖ ≤ 22 / 25 * (257 / 100) → ρ ∈ Z)
    (hZc : ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ C * L)
    (hZe : ∀ s : ℂ, ‖s - s₀‖ ≤ 83 / 100 * (257 / 100) → g s ≠ 0 →
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤ C * L)
    (hs : ‖s - s₀‖ ≤ 83 / 100 * (257 / 100)) (hfar : ∀ ρ ∈ Z, δ ≤ |s.im - ρ.im|) :
    g s ≠ 0 ∧ ‖logDeriv g s‖ ≤ C * L + C * L / δ := by
  have hgs : g s ≠ 0 := by
    intro h
    have hmem := hZ2 s h (hs.trans (by norm_num))
    have := hfar s hmem
    rw [sub_self, abs_zero] at this
    linarith
  refine ⟨hgs, ?_⟩
  have hfar' : ∀ ρ ∈ Z, δ ≤ ‖s - ρ‖ := fun ρ hρ =>
    (hfar ρ hρ).trans (by simpa using Complex.abs_im_le_norm (s - ρ))
  calc ‖logDeriv g s‖ ≤ ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * L + C * L / δ :=
        add_le_add (hZe s hs hgs) ((norm_sum_div_le hδ hfar').trans (div_le_div_of_nonneg_right hZc hδ.le))

/-- `‖(σ ± iT) − (2 ± iY)‖ ≤ 83R/100` for `¼ ≤ σ ≤ 2`, `Y ≤ T ≤ Y + 1`. -/
theorem norm_sub_center_le {σ T Y : ℝ} (hσ1 : 1 / 4 ≤ σ) (hσ2 : σ ≤ 2) (hT1 : Y ≤ T) (hT2 : T ≤ Y + 1) :
    ‖((σ : ℂ) + T * I) - (2 + Y * I)‖ ≤ 83 / 100 * (257 / 100) ∧
    ‖((σ : ℂ) - T * I) - (2 + (-Y : ℝ) * I)‖ ≤ 83 / 100 * (257 / 100) := by
  have key : ∀ z : ℂ, z.re = σ - 2 → |z.im| ≤ 1 → ‖z‖ ≤ 83 / 100 * (257 / 100) := by
    intro z hre him
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hb1 : z.re ^ 2 ≤ 49 / 16 := by rw [hre]; nlinarith
    have hb2 : z.im ^ 2 ≤ 1 := by
      have := abs_le.mp him; nlinarith
    have hle : ‖z‖ ^ 2 ≤ (83 / 100 * (257 / 100)) ^ 2 := by rw [hsq]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hle
  constructor
  · refine key _ (by simp) ?_
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.im_ofNat]
    rw [abs_le]; constructor <;> linarith
  · refine key _ (by simp) ?_
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.im_ofNat]
    rw [abs_le]; constructor <;> linarith

/-- **Good heights**: in every `[Y, Y + 1]`, `Y ≥ 2`, there is a `T` with `g(σ ± iT) ≠ 0` and
`|g′/g(σ ± iT)| ≤ C log²(Y + 2)` for `¼ ≤ σ ≤ 2`. The two discs at `2 ± iY` hold `O(log Y)` zeros; Zeta23's
`exists_far_point` puts `T` at distance `≥ 1/(2(#S + 1))` from their ordinates `S`. -/
theorem good_height (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∃ T : ℝ, Y ≤ T ∧ T ≤ Y + 1 ∧ ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
      (g (σ + T * I) ≠ 0 ∧ ‖logDeriv g (σ + T * I)‖ ≤ C * Real.log (Y + 2) ^ 2) ∧
      (g (σ - T * I) ≠ 0 ∧ ‖logDeriv g (σ - T * I)‖ ≤ C * Real.log (Y + 2) ^ 2) := by
  classical
  obtain ⟨C, hC, hd⟩ := disc_data K g hg
  refine ⟨4 * C ^ 2 + 3 * C, by positivity, fun Y hY => ?_⟩
  obtain ⟨Zp, hZp0, hZp2, hZpc, hZpe⟩ := hd Y
  obtain ⟨Zm, hZm0, hZm2, hZmc, hZme⟩ := hd (-Y)
  set L := Real.log (Y + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have habs : |Y| + 2 = Y + 2 := by rw [abs_of_nonneg (by linarith)]
  have habs' : |(-Y)| + 2 = Y + 2 := by rw [abs_neg, habs]
  rw [habs] at hZpc hZpe
  rw [habs'] at hZmc hZme
  set S : Finset ℝ := Zp.image Complex.im ∪ Zm.image (fun ρ => -ρ.im) with hS
  have hcardZ : ∀ Z : Finset ℂ, (∀ ρ ∈ Z, g ρ = 0) → (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := by
    intro Z hZ
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    exact_mod_cast one_le_order K g hg (hZ ρ hρ)
  have hcard : (S.card : ℝ) ≤ 2 * C * L := by
    have h1 : S.card ≤ Zp.card + Zm.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have h2 : (S.card : ℝ) ≤ Zp.card + Zm.card := by exact_mod_cast h1
    linarith [hcardZ Zp hZp0, hcardZ Zm hZm0]
  obtain ⟨T, hT1, hT2, hfar⟩ := Zeta23.WeilEF.exists_far_point S Y
  set δ : ℝ := 1 / (2 * ((S.card : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfinal : C * L + C * L / δ ≤ (4 * C ^ 2 + 3 * C) * L ^ 2 := by
    have e : C * L / δ = C * L * (2 * ((S.card : ℝ) + 1)) := by rw [hδ]; field_simp
    rw [e]
    have hCL : 0 ≤ C * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcard hCL]
  refine ⟨T, hT1, hT2, fun σ hσ1 hσ2 => ?_⟩
  obtain ⟨hdp, hdm⟩ := norm_sub_center_le hσ1 hσ2 hT1 hT2
  constructor
  · have hf : ∀ ρ ∈ Zp, δ ≤ |((σ : ℂ) + T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfar ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ))
      simpa using this
    obtain ⟨h1, h2⟩ := far_point_bound hδ0 hZp2 hZpc hZpe hdp hf
    exact ⟨h1, h2.trans hfinal⟩
  · have hf : ∀ ρ ∈ Zm, δ ≤ |((σ : ℂ) - T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfar (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ))
      have e : ((σ : ℂ) - T * I).im - ρ.im = -(T - -ρ.im) := by simp; ring
      rw [e, abs_neg]
      exact this
    obtain ⟨h1, h2⟩ := far_point_bound hδ0 hZm2 hZmc hZme hdm hf
    exact ⟨h1, h2.trans hfinal⟩

end RH.NFExplicit

end
