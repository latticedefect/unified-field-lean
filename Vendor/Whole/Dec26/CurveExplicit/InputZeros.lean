import Vendor.Whole.Dec26.WaveExplicit.Zeros

/-!
# The explicit-formula input of an `L`-function, and its zeros (2026-12-26)

**`ExplicitInput g a`** names what the Riesz explicit formula of `WaveExplicit/` uses of the wave's `L`, in the normalisation
`L(u) = Λ(u + ½)/G(u + ½)` with the critical line at `Re u = ½`:
`g` entire, `g(1) ≠ 0`, `g(0) ≠ 0`; `‖g(u)‖ ≤ C (1 + ‖u‖)²` on `Re u ≥ −½`; `‖g(2 + it)‖ ≥ e^{−M}`; every zero with `Re ρ > −½` on
`Re ρ = ½`; and `g′/g = −Σ a(n) n^{−u}` on `Re u > 3/2`, the series converging absolutely at `7/4`. The wave
(`InputRiesz.explicitInput_wave`, under its `OnLine ψ`) and the elliptic curve (`CurvePrimeSum.explicitInput_curve`, with no
hypothesis) are instances.

For such `g` (the proofs of `RH.WaveExplicit.disc_data_W`, `zero_density_W`, `logDeriv_left_line_W`, `good_height_W` in
`Vendor/Whole/Dec26/WaveExplicit/Zeros.lean`, with the wave's facts replaced by the fields of `ExplicitInput`):
* **`disc_data`**: Zeta23's Jensen disc at `2 + it`, `R = 2.57`: the zeros within `22R/25` number `O(log(|t| + 2))`, and within
  `83R/100` `g′/g(u) = Σ_Z m_ρ/(u − ρ) + O(log(|t| + 2))`;
* **`zero_density`**: `#{ρ : 0 < Re ρ < 1, |Im ρ − t| ≤ 1} ≤ C log(|t| + 2)`;
* **`logDeriv_left_line`**: `g(−⅛ + it) ≠ 0`, `‖g′/g(−⅛ + it)‖ ≤ C log(|t| + 2)` (the zeros of the disc have
  `Re ρ ≥ −0.262 > −½`, `re_gt_half_of_mem`, so they are on `Re ρ = ½`);
* **`good_height`**: in every `[Y, Y + 1]` a height `T` with `‖g′/g(σ ± iT)‖ ≤ C log²(Y + 3)` on `−⅛ ≤ σ ≤ 2`.

The zeros clause asks `Re ρ > −½`, not the wave's `Re ρ > −1`: an elliptic curve's `L(E, s)` has its trivial zero at `s = 0`,
`u = −½`. Every disc and rectangle used stays in `Re u > −½`.

Used by name: `Zeta23.WeilEF.logDeriv_partial_fraction_disk`, `Zeta23.WeilEF.exists_far_point`; `RH.NFExplicit.log_max_le`,
`far_point_bound`, `norm_sum_div_le`, `countNear_eq_of`, `countNear`, `EntireOne`; `RH.PrimesInAP.one_le_order_of`;
`RH.WaveExplicit.norm_sub_center_le_W`.

**Triviality check.** `ExplicitInput` is a list of analytic facts, none of which is the conclusion: the density and the heights are
consequences of the growth and the lower bound by Jensen's formula, and the left line of the zeros clause. It has instances
(the curve, with no hypothesis).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open Complex RH.NFExplicit

/-- **The explicit-formula input of an `L`-function `g` with von Mangoldt coefficients `a`**, critical line `Re u = ½`. -/
structure ExplicitInput (g : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  diff : Differentiable ℂ g
  one_ne : g 1 ≠ 0
  zero_ne : g 0 ≠ 0
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -1 / 2 ≤ u.re → ‖g u‖ ≤ C * (1 + ‖u‖) ^ 2
  lower : ∃ M : ℝ, ∀ t : ℝ, Real.exp (-M) ≤ ‖g (2 + t * I)‖
  onLine : ∀ ρ : ℂ, -1 / 2 < ρ.re → g ρ = 0 → ρ.re = 1 / 2
  summable : LSeriesSummable a ((7 / 4 : ℝ) : ℂ)
  logDeriv_eq : ∀ u : ℂ, 3 / 2 < u.re → logDeriv g u = -LSeries a u

namespace ExplicitInput

variable {g : ℂ → ℂ} {a : ℕ → ℂ}

theorem entireOne (hI : ExplicitInput g a) : EntireOne g := ⟨hI.diff, hI.one_ne⟩

/-- **The disc at `2 + it`**, `R = 2.57`. -/
theorem disc_data (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, g ρ = 0 ∧ ‖ρ - (2 + t * I)‖ ≤ 22 / 25 * (257 / 100)) ∧
    (∀ ρ : ℂ, g ρ = 0 → ‖ρ - (2 + t * I)‖ ≤ 22 / 25 * (257 / 100) → ρ ∈ Z) ∧
    ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ C * Real.log (|t| + 2) ∧
    ∀ s : ℂ, ‖s - (2 + t * I)‖ ≤ 83 / 100 * (257 / 100) → g s ≠ 0 →
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hgr⟩ := hI.growth
  obtain ⟨M, hM⟩ := hI.lower
  set A : ℝ := C * Real.exp M with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K', hK'0, hK'⟩ := log_max_le hA0 (by norm_num : (0 : ℝ) ≤ 2)
  set R : ℝ := 257 / 100 with hR
  set κ : ℝ := 1 / Real.log ((24 / 25) / (22 / 25)) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨(κ + 44795000 / R) * K', by positivity, fun t => ?_⟩
  set s₀ : ℂ := 2 + t * I with hs₀
  have hlow : Real.exp (-M) ≤ ‖g s₀‖ := hM t
  have hg0 : g s₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hlow)
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * R),
      ‖g w‖ ≤ max 2 (A * (|t| + 6) ^ (2 : ℝ)) * ‖g s₀‖ := by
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
    have hp : (1 + ‖w‖) ^ 2 ≤ (|t| + 6) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (by positivity) hwn 2
    have hexp : 1 ≤ Real.exp M * ‖g s₀‖ := by
      have := mul_le_mul_of_nonneg_left hlow (Real.exp_pos M).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc ‖g w‖ ≤ C * (1 + ‖w‖) ^ 2 := hgw
      _ ≤ C * (|t| + 6) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hp hC
      _ = C * (|t| + 6) ^ (2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ C * (|t| + 6) ^ (2 : ℝ) * (Real.exp M * ‖g s₀‖) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = A * (|t| + 6) ^ (2 : ℝ) * ‖g s₀‖ := by rw [hA]; ring
      _ ≤ max 2 (A * (|t| + 6) ^ (2 : ℝ)) * ‖g s₀‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨Z, hZ, hcount, herr⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := g) (s₀ := s₀) (R := R)
    (B := max 2 (A * (|t| + 6) ^ (2 : ℝ))) (by norm_num [hR]) (fun z _ => hI.diff.analyticAt z) hg0
    (le_max_left _ _) hfB
  have hlogB := hK' t
  refine ⟨Z, fun ρ hρ => ?_, fun ρ hρ hd => ?_, ?_, fun s hs hgs => ?_⟩
  · have hmem : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at hmem
    refine ⟨hmem.2, ?_⟩
    have := hmem.1
    rw [Metric.mem_closedBall, Complex.dist_eq] at this
    exact this
  · have hmem : ρ ∈ (↑Z : Set ℂ) := by
      rw [hZ]
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, Complex.dist_eq]
      exact hd
    exact hmem
  · calc ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ κ * Real.log (max 2 (A * (|t| + 6) ^ (2 : ℝ))) := hcount
      _ ≤ κ * (K' * Real.log (|t| + 2)) := mul_le_mul_of_nonneg_left hlogB hκ0.le
      _ ≤ (κ + 44795000 / R) * K' * Real.log (|t| + 2) := by
          have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
          have : 0 ≤ 44795000 / R * K' * Real.log (|t| + 2) := by positivity
          nlinarith
  · have hsb : s ∈ Metric.closedBall s₀ (83 / 100 * R) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]; exact hs
    have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc _ ≤ 44795000 / R * Real.log (max 2 (A * (|t| + 6) ^ (2 : ℝ))) := herr s hsb hgs
      _ ≤ 44795000 / R * (K' * Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ ≤ (κ + 44795000 / R) * K' * Real.log (|t| + 2) := by
          have : 0 ≤ κ * K' * Real.log (|t| + 2) := by positivity
          nlinarith

/-- **The zero density**: `#{ρ : 0 < Re ρ < 1, |Im ρ − t| ≤ 1} ≤ C log(|t| + 2)`, with multiplicity. -/
theorem zero_density (hI : ExplicitInput g a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, countNear g t ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hd⟩ := hI.disc_data
  refine ⟨C, hC, fun t => ?_⟩
  obtain ⟨Z, -, hZ2, hc, -⟩ := hd t
  rw [countNear_eq_of _ hI.entireOne t]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) hc
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨h0, h1, h2, h3⟩ := hρ
  refine hZ2 ρ h0 ?_
  have hsq : ‖ρ - (2 + t * I)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hb1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
  have hb2 : (ρ.im - t) ^ 2 ≤ 1 := by
    have := abs_le.mp h3; nlinarith
  have hle : ‖ρ - (2 + t * I)‖ ^ 2 ≤ (22 / 25 * (257 / 100)) ^ 2 := by rw [hsq]; norm_num; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hle

/-- A zero within `22R/25` of `2 + it` has `Re ρ > −½` (`Re ρ ≥ 2 − 2.2616`). -/
theorem re_gt_half_of_mem {ρ : ℂ} {t : ℝ} (hd : ‖ρ - (2 + t * I)‖ ≤ 22 / 25 * (257 / 100)) : -1 / 2 < ρ.re := by
  have := Complex.abs_re_le_norm (ρ - (2 + t * I))
  have hre : (ρ - (2 + t * I)).re = ρ.re - 2 := by simp
  rw [hre] at this
  have := (abs_le.mp (this.trans hd)).1
  norm_num at this ⊢; linarith

/-- **`g′/g` on the line `Re u = −⅛`**: `g(−⅛ + it) ≠ 0` and `‖g′/g(−⅛ + it)‖ ≤ C log(|t| + 2)`. -/
theorem logDeriv_left_line (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    g ((-1 / 8 : ℝ) + t * I) ≠ 0 ∧ ‖logDeriv g ((-1 / 8 : ℝ) + t * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hd⟩ := hI.disc_data
  refine ⟨13 / 5 * C, by positivity, fun t => ?_⟩
  obtain ⟨Z, hZ0, -, hZc, hZe⟩ := hd t
  set s : ℂ := (-1 / 8 : ℝ) + t * I with hs
  have hsre : s.re = -1 / 8 := by simp [hs]
  have hgs : g s ≠ 0 := by
    intro h0
    have := hI.onLine s (by rw [hsre]; norm_num) h0
    rw [hsre] at this; norm_num at this
  have hdist : ‖s - (2 + t * I)‖ ≤ 83 / 100 * (257 / 100) := by
    have e : s - (2 + t * I) = ((-17 / 8 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfar : ∀ ρ ∈ Z, (5 / 8 : ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have hre := hI.onLine ρ (re_gt_half_of_mem (hZ0 ρ hρ).2) (hZ0 ρ hρ).1
    have h1 := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hsre, hre] at h1
    refine le_trans ?_ h1
    norm_num
  have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  refine ⟨hgs, ?_⟩
  have h1 := hZe s hdist hgs
  have h2 := norm_sum_div_le (g := g) (by norm_num : (0 : ℝ) < 5 / 8) hfar
  calc ‖logDeriv g s‖
      ≤ ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Real.log (|t| + 2) + (C * Real.log (|t| + 2)) / (5 / 8) := by
        refine add_le_add h1 (h2.trans ?_)
        exact div_le_div_of_nonneg_right hZc (by norm_num)
    _ = 13 / 5 * C * Real.log (|t| + 2) := by ring

/-- **Good heights**: in every `[Y, Y + 1]`, `Y ≥ 2`, a `T` with `g(σ ± iT) ≠ 0` and `‖g′/g(σ ± iT)‖ ≤ C log²(Y + 3)` for
`−⅛ ≤ σ ≤ 2`. -/
theorem good_height (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∃ T : ℝ, Y ≤ T ∧ T ≤ Y + 1 ∧ ∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 →
      (g (σ + T * I) ≠ 0 ∧ ‖logDeriv g (σ + T * I)‖ ≤ C * Real.log (Y + 3) ^ 2) ∧
      (g (σ - T * I) ≠ 0 ∧ ‖logDeriv g (σ - T * I)‖ ≤ C * Real.log (Y + 3) ^ 2) := by
  classical
  obtain ⟨C, hC, hd⟩ := hI.disc_data
  refine ⟨16 * C ^ 2 + 9 * C, by positivity, fun Y hY => ?_⟩
  obtain ⟨Zp, hZp0, hZp2, hZpc, hZpe⟩ := hd (Y + 1 / 8)
  obtain ⟨Zm, hZm0, hZm2, hZmc, hZme⟩ := hd (-(Y + 1 / 8))
  set Lg := Real.log (Y + 1 / 8 + 2) with hL
  have hL1 : 1 ≤ Lg := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    nlinarith [Real.exp_one_lt_d9]
  have hLY : Lg ≤ Real.log (Y + 3) := Real.log_le_log (by linarith) (by linarith)
  have habs : |Y + 1 / 8| + 2 = Y + 1 / 8 + 2 := by rw [abs_of_nonneg (by linarith)]
  have habs' : |(-(Y + 1 / 8))| + 2 = Y + 1 / 8 + 2 := by rw [abs_neg, habs]
  rw [habs] at hZpc hZpe
  rw [habs'] at hZmc hZme
  set S : Finset ℝ := Zp.image Complex.im ∪ Zm.image (fun ρ => -ρ.im) with hS
  set S4 : Finset ℝ := S.image (fun y => 4 * y) with hS4
  have hcardZ : ∀ Z : Finset ℂ, (∀ ρ ∈ Z, g ρ = 0) →
      (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := by
    intro Z hZ
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    exact_mod_cast RH.PrimesInAP.one_le_order_of hI.entireOne (hZ ρ hρ)
  have hcard : (S4.card : ℝ) ≤ 2 * C * Lg := by
    have h1 : S4.card ≤ Zp.card + Zm.card :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le Finset.card_image_le))
    have h2 : (S4.card : ℝ) ≤ Zp.card + Zm.card := by exact_mod_cast h1
    linarith [hcardZ Zp (fun ρ hρ => (hZp0 ρ hρ).1), hcardZ Zm (fun ρ hρ => (hZm0 ρ hρ).1)]
  obtain ⟨R', hR1, hR2, hfar⟩ := Zeta23.WeilEF.exists_far_point S4 (4 * Y)
  set T : ℝ := R' / 4 with hT
  set dl : ℝ := 1 / (8 * ((S4.card : ℝ) + 1)) with hdl
  have hdl0 : 0 < dl := by positivity
  have hfarS : ∀ y ∈ S, dl ≤ |T - y| := by
    intro y hy
    have h := hfar (4 * y) (Finset.mem_image_of_mem _ hy)
    have e : |R' - 4 * y| = 4 * |T - y| := by
      rw [hT, show R' - 4 * y = 4 * (R' / 4 - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [e] at h
    rw [hdl]
    have : 1 / (8 * ((S4.card : ℝ) + 1)) = 1 / (2 * ((S4.card : ℝ) + 1)) / 4 := by
      rw [div_div]; congr 1; ring
    rw [this, div_le_iff₀ (by norm_num)]
    linarith
  have hfinal : C * Lg + C * Lg / dl ≤ (16 * C ^ 2 + 9 * C) * Real.log (Y + 3) ^ 2 := by
    have e : C * Lg / dl = C * Lg * (8 * ((S4.card : ℝ) + 1)) := by rw [hdl]; field_simp
    rw [e]
    have hCL : 0 ≤ C * Lg := by positivity
    have h1 : C * Lg + C * Lg * (8 * ((S4.card : ℝ) + 1)) ≤ (16 * C ^ 2 + 9 * C) * Lg ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcard hCL]
    have h2 : Lg ^ 2 ≤ Real.log (Y + 3) ^ 2 := pow_le_pow_left₀ (by linarith) hLY 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * C ^ 2 + 9 * C)
    linarith
  have hT1 : Y ≤ T := by rw [hT]; linarith
  have hT2 : T ≤ Y + 1 / 4 := by rw [hT]; linarith
  refine ⟨T, hT1, by linarith, fun σ hσ1 hσ2 => ?_⟩
  obtain ⟨hdp, hdm⟩ := RH.WaveExplicit.norm_sub_center_le_W hσ1 hσ2 hT1 hT2
  have hZp2' : ∀ ρ : ℂ, g ρ = 0 → ‖ρ - (2 + ((Y + 1 / 8 : ℝ) : ℂ) * I)‖ ≤ 22 / 25 * (257 / 100) → ρ ∈ Zp :=
    fun ρ h0 hd => hZp2 ρ h0 hd
  have hZm2' : ∀ ρ : ℂ, g ρ = 0 → ‖ρ - (2 + ((-(Y + 1 / 8) : ℝ) : ℂ) * I)‖ ≤ 22 / 25 * (257 / 100) → ρ ∈ Zm :=
    fun ρ h0 hd => hZm2 ρ h0 hd
  constructor
  · have hf : ∀ ρ ∈ Zp, dl ≤ |((σ : ℂ) + T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfarS ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ))
      simpa using this
    obtain ⟨h1, h2⟩ := far_point_bound hdl0 hZp2' hZpc hZpe hdp hf
    exact ⟨h1, h2.trans hfinal⟩
  · have hf : ∀ ρ ∈ Zm, dl ≤ |((σ : ℂ) - T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfarS (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ))
      have e : ((σ : ℂ) - T * I).im - ρ.im = -(T - -ρ.im) := by simp; ring
      rw [e, abs_neg]
      exact this
    obtain ⟨h1, h2⟩ := far_point_bound hdl0 hZm2' hZmc hZme hdm hf
    exact ⟨h1, h2.trans hfinal⟩

end ExplicitInput

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.ExplicitInput.disc_data
#print axioms RH.CurveExplicit.ExplicitInput.zero_density
#print axioms RH.CurveExplicit.ExplicitInput.logDeriv_left_line
#print axioms RH.CurveExplicit.ExplicitInput.good_height
