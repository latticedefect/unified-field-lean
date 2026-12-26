import Vendor.Whole.Dec26.NFExplicit.NFExplicitDefs
import Vendor.Whole.Dec25.InputJoins.DedekindFEWeil
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_logDeriv_partial_fraction_disk

/-!
# The zero density of `ζ_K`, by Jensen's formula (2026-12-26)

Tom: "Close both nodes", "Build explicit_formula for ψ_K and zero_density by Jensen, closing von Koch for K".

**`zero_density`**: for every number field `K` and every continuation `g` of `(s − 1) ζ_K`, the zeros with `0 < Re ρ < 1`,
`|γ − t| ≤ 1`, counted with multiplicity, number at most `C log(|t| + 2)`. The node of `RH.NFExplicit` (intake
`plans_2026-12-13/nf_explicit/NFExplicit.lean`), proved here with no hypothesis beyond the continuation: Hecke's functional
equation and the order are no longer needed, because the tree has what they were for.

Used by name:
* `v648205.w931557` (Alpöge's port, `Ports/AlpogeZeros/AlpogeZeros/P/M54508.lean`): a continuation of `(s − 1) ζ_K` with
  `‖f(s)‖ ≤ C (1 + ‖s‖)^B` on `Re s ≥ −½`; `RH.InputJoins.DedekindFE.IsContinuation.unique` makes it every continuation's
  bound (`continuation_growth`);
* `v648205.v481545.w190263` (`P/M64436.lean`): `ζ_K = exp L(Λ_K/log)` on `Re s > 1`, so `|ζ_K(2 + it)| ≥ e^{−M}`
  (`dedekindZeta_lower`);
* `Zeta23.WeilEF.logDeriv_partial_fraction_disk`: Jensen's count on the disc of radius `22R/25` from the bound `B` on the
  disc of radius `24R/25` (and the partial fraction, used for the explicit formula).

The disc: centre `2 + it`, `R = 2.57`. The zeros with `0 < β < 1`, `|γ − t| ≤ 1` are within `√5 ≤ 22R/25` of the centre, and
the disc of radius `24R/25` stays in `Re s ≥ −0.47`, where the growth holds; there `‖g‖ ≤ C (|t| + 6)^B e^{M} ‖g(2 + it)‖`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NFExplicit

open NumberField Complex

variable (K : Type) [Field K] [NumberField K]

/-- **Every continuation of `(s − 1) ζ_K` has polynomial growth on `Re s ≥ −½`** (Alpöge's `v648205.w931557`). -/
theorem continuation_growth (g : ℂ → ℂ) (hg : IsContinuation K g) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖g s‖ ≤ C * (1 + ‖s‖) ^ B := by
  obtain ⟨-, f, hf, hfe, C, B, hb⟩ := v648205.w931557 K (v648205.w043154.v122109 K)
  have hfK : RH.InputJoins.DedekindFE.IsContinuation K f :=
    ⟨hf, fun s hs => by rw [hfe s hs, v648205.w043154.w618041]⟩
  have hgK : RH.InputJoins.DedekindFE.IsContinuation K g := ⟨hg.1, hg.2.2⟩
  have e : g = f := hgK.unique hfK
  refine ⟨|C|, max B 0, abs_nonneg _, le_max_right _ _, fun s hs => ?_⟩
  rw [e]
  have h1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  calc ‖f s‖ ≤ C * (1 + ‖s‖) ^ B := hb s hs
    _ ≤ |C| * (1 + ‖s‖) ^ (max B 0) :=
        mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
          (by positivity) (abs_nonneg _)

/-- **`|ζ_K(2 + it)| ≥ e^{−M}`** uniformly in `t`: `ζ_K = exp L(Λ_K/log)` (Alpöge's `v648205.v481545.w190263`). -/
theorem dedekindZeta_lower : ∃ M : ℝ, ∀ t : ℝ, Real.exp (-M) ≤ ‖dedekindZeta K (2 + t * I)‖ := by
  set c : ℕ → ℂ := fun n => (v648205.v481545.w253713 K n : ℂ) / (Real.log n : ℂ) with hc
  have hΛ : LSeriesSummable (fun n => (v648205.v481545.w253713 K n : ℂ)) 2 :=
    v648205.v481545.w661222 (K := K) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbd : ∀ n : ℕ, ‖LSeries.term c 2 n‖ ≤
      ‖LSeries.term (fun n => (v648205.v481545.w253713 K n : ℂ)) 2 n‖ / Real.log 2 := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [LSeries.term]
      · simp [LSeries.term, hc]; positivity
    · have hn0 : n ≠ 0 := by omega
      have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hΛ0 := v648205.v481545.w448728 (K := K) n
      have hlogn : 0 < Real.log n := hl2.trans_le hlog
      rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div]
      simp only [hc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0, abs_of_pos hlogn]
      rw [div_right_comm (v648205.v481545.w253713 K n) ‖(n : ℂ) ^ (2 : ℂ)‖ (Real.log 2)]
      gcongr
  have hsum : Summable fun n => ‖LSeries.term c 2 n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbd (hΛ.norm.div_const _)
  refine ⟨∑' n, ‖LSeries.term c 2 n‖, fun t => ?_⟩
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  rw [v648205.v481545.w190263 (K := K) hs, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have heq : (fun n => ‖LSeries.term c (2 + t * I) n‖) = fun n => ‖LSeries.term c 2 n‖ := by
    funext n
    simp only [LSeries.norm_term_eq]
    simp
  have h1 : ‖LSeries c (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term c 2 n‖ := by
    unfold LSeries
    rw [← heq]
    exact norm_tsum_le_tsum_norm (by rw [heq]; exact hsum)
  have h2 := Complex.abs_re_le_norm (LSeries c (2 + t * I))
  have h3 := neg_abs_le (LSeries c (2 + t * I)).re
  simp only [hc] at h1 h2 h3 ⊢
  linarith

/-- **The zero density** (the node `zero_density` of `RH.NFExplicit`, now with no hypothesis beyond the continuation):
`#{ρ : 0 < β < 1, |γ − t| ≤ 1} ≤ C log(|t| + 2)`, with multiplicity. -/
theorem zero_density (g : ℂ → ℂ) (hg : IsContinuation K g) :
    ∃ C : ℝ, ∀ t : ℝ, countNear g t ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, B, hC, hB, hgr⟩ := continuation_growth K g hg
  obtain ⟨M, hM⟩ := dedekindZeta_lower K
  set A : ℝ := C * Real.exp M with hA
  have hA0 : 0 ≤ A := by positivity
  set R : ℝ := 257 / 100 with hR
  set κ : ℝ := 1 / Real.log ((24 / 25) / (22 / 25)) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  -- Jensen at `2 + it`
  have key : ∀ t : ℝ, countNear g t ≤ κ * Real.log (max 2 (A * (|t| + 6) ^ B)) := by
    intro t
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
          simp [Complex.norm_real, abs_two]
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
    obtain ⟨Z, hZ, hcount, -⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := g) (s₀ := s₀) (R := R)
      (B := max 2 (A * (|t| + 6) ^ B)) (by norm_num [hR]) (fun z _ => hg.1.analyticAt z) hg0
      (le_max_left _ _) hfB
    rw [countNear_eq K g hg t]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)) hcount
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨h0, h1, h2, h3⟩ := hρ
    have hmem : ρ ∈ (↑Z : Set ℂ) := by
      rw [hZ]
      refine ⟨?_, h0⟩
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsq : ‖ρ - s₀‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hs₀]; ring
      have hb1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
      have hb2 : (ρ.im - t) ^ 2 ≤ 1 := by
        have := abs_le.mp h3; nlinarith
      have hle : ‖ρ - s₀‖ ^ 2 ≤ (22 / 25 * R) ^ 2 := by rw [hsq, hR]; norm_num; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num [hR]) (by norm_num)).mp hle
    exact hmem
  -- `log max(2, A (|t| + 6)^B) ≤ K' log(|t| + 2)`
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K' : ℝ := κ * ((Real.log (2 + A) + B * Real.log 3) / Real.log 2 + B) with hK'
  refine ⟨K', fun t => (key t).trans ?_⟩
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hL : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) ht2
  have hL0 : 0 ≤ Real.log (|t| + 2) := hl2.le.trans hL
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
  have hc1 : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  have hc3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hconst : Real.log (2 + A) + B * Real.log 3 ≤
      (Real.log (2 + A) + B * Real.log 3) / Real.log 2 * Real.log (|t| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hB3 := mul_le_mul_of_nonneg_left hlog6 hB
  calc κ * Real.log (max 2 (A * (|t| + 6) ^ B))
      ≤ κ * (Real.log (2 + A) + B * Real.log (|t| + 6)) := mul_le_mul_of_nonneg_left hlog1 hκ0.le
    _ ≤ κ * ((Real.log (2 + A) + B * Real.log 3) / Real.log 2 * Real.log (|t| + 2) +
          B * Real.log (|t| + 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        nlinarith
    _ = K' * Real.log (|t| + 2) := by rw [hK']; ring

end RH.NFExplicit

end
