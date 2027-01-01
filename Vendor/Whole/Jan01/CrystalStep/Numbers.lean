import Vendor.Whole.Jan01.CrystalStep.WeakLimit

/-!
# The limit of the traces in closed form

* `rr c`: `7 − 4√3 = (2 − √3)²` for two colours and `31 − 8√15 = (4 − √15)²` for the other two: what one step forward and back does to a gluon.
* **`I1_eq`**: the Gaussian integral of `n` steps is a constant to the power `n` times `DD n = ∏_c (1 − rr c ^ n)^{−4}`.
* **`scaled_trace`**: with one scale `sc β` for each step, the trace of `n` steps tends to `3 DD n`.
* `choose_N`: for `θ` above `7 − 4√3` there is a power at which the limits leave room for a gap `θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology RH.TwistedTorus
open scoped ENNReal

/-- What one step forward and back does to a gluon. -/
def rr : Fin 4 → ℝ := ![31 - 8 * √15, 31 - 8 * √15, 7 - 4 * √3, 7 - 4 * √3]
/-- Its inverse. -/
def yy : Fin 4 → ℝ := ![31 + 8 * √15, 31 + 8 * √15, 7 + 4 * √3, 7 + 4 * √3]

theorem sq3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
theorem sq15 : √15 ^ 2 = 15 := sq_sqrt (by norm_num)

theorem rr_slow : 7 - 4 * √3 = (2 - √3) ^ 2 := by linear_combination -sq3
theorem rr_fast : 31 - 8 * √15 = (4 - √15) ^ 2 := by linear_combination -sq15

theorem rr_yy (c : Fin 4) : rr c * yy c = 1 := by
  have h1 := sq3
  have h2 := sq15
  fin_cases c <;> simp [rr, yy] <;> first | linear_combination -64 * h2 | linear_combination -16 * h1

theorem yy_pos (c : Fin 4) : 1 < yy c := by
  have h1 := sqrt_nonneg 3
  have h2 := sqrt_nonneg 15
  fin_cases c <;> simp [yy] <;> linarith

theorem rr_pos (c : Fin 4) : 0 < rr c := pos_of_mul_pos_left (by rw [rr_yy]; exact one_pos) (by linarith [yy_pos c])

theorem rr_eq (c : Fin 4) : rr c = (yy c)⁻¹ := eq_inv_of_mul_eq_one_left (rr_yy c)

/-- The slow rate. -/
def tt : ℝ := 7 - 4 * √3

theorem tt_pos : 0 < tt := rr_pos 2
theorem tt_lt : tt < 1 := by
  have h : 1.7 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  unfold tt; linarith

theorem rr_le (c : Fin 4) : rr c ≤ tt := by
  have h : √3 < 1.74 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h2 : 3.87 < √15 := by rw [lt_sqrt (by norm_num)]; norm_num
  unfold tt
  fin_cases c <;> simp [rr] <;> linarith

theorem circ_val {n : ℕ} (hn : 0 < n) (c : Fin 4) : (circ n (64 / sS c ^ 2 - 4)).det = (yy c ^ n - 1) ^ 2 / yy c ^ n := by
  refine det_circ hn (by linarith [yy_pos c]) ?_
  have h1 := sq3
  have h2 := sq15
  fin_cases c <;> simp [yy, sS] <;> norm_num <;> first | linear_combination 64 * h2 | linear_combination 16 * h1

/-- The limit of the traces, for one of the three vacua. -/
def DD (n : ℕ) : ℝ := ∏ c, ((1 - rr c ^ n) ^ 4)⁻¹

theorem circ_inv {n : ℕ} (hn : 0 < n) (c : Fin 4) : ((circ n (64 / sS c ^ 2 - 4)).det ^ 2)⁻¹ = (rr c ^ 2) ^ n * ((1 - rr c ^ n) ^ 4)⁻¹ := by
  have hy : 1 < yy c ^ n := one_lt_pow₀ (yy_pos c) hn.ne'
  have h1 : yy c ^ n ≠ 0 := by linarith
  have h2 : yy c ^ n - 1 ≠ 0 := by linarith
  have h3 : 1 - rr c ^ n = (yy c ^ n - 1) / yy c ^ n := by rw [rr_eq, inv_pow]; field_simp
  rw [circ_val hn, h3, ← pow_mul, mul_comm 2 n, pow_mul, rr_eq, inv_pow]
  field_simp

/-! ## The Gaussian integral -/

variable {m : ℕ}

theorem oK_ne (a : ℝ) (ha : 0 < a) : oK a ≠ 0 ∧ oK a ≠ ∞ := by
  have hi := integrable_exp_norm_sq (volume : Measure ℂ) ha
  have h : oK a = ENNReal.ofReal (∫ z : ℂ, exp (-(a * ‖z‖ ^ 2))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le)]; rfl
  rw [h]
  exact ⟨(ENNReal.ofReal_pos.2 (integral_exp_pos hi)).ne', ENNReal.ofReal_ne_top⟩

/-- The Gaussian integral of one complex number. -/
def Gz : ℝ≥0∞ := ∫⁻ z : ℂ, ENNReal.ofReal (exp (-(1 / 2 * ‖z‖ ^ 2)))
theorem Gz_ne : Gz ≠ 0 ∧ Gz ≠ ∞ := oK_ne (1 / 2) (by norm_num)

theorem I0_eq : I0 = Gz.toReal ^ 4 := by
  have h : ∫⁻ ξ : Col, ENNReal.ofReal (exp (-(1 / 2 * ∑ c, ‖ξ c‖ ^ 2))) = Gz ^ 4 := by
    have e : ∀ ξ : Col, ENNReal.ofReal (exp (-(1 / 2 * ∑ c, ‖ξ c‖ ^ 2))) = ∏ c, ENNReal.ofReal (exp (-(1 / 2 * ‖ξ c‖ ^ 2))) := fun ξ => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [e]
    rw [show (volume : Measure Col) = Measure.pi fun _ => volume from rfl, lint_pi volume (f := fun (_ : Fin 4) (z : ℂ) => ENNReal.ofReal (exp (-(1 / 2 * ‖z‖ ^ 2)))) fun _ => by fun_prop,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [I0, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) (by fun_prop : Continuous fun ξ : Col => exp (-(1 / 2 * ∑ c, ‖ξ c‖ ^ 2))).aestronglyMeasurable, h, ENNReal.toReal_pow]

/-- One colour, over the closing change of axes and the layers. -/
def Lc (m : ℕ) (c : Fin 4) : ℝ≥0∞ := ∫⁻ γ : ℂ, ∫⁻ W : Fin (m + 1) ⊕ Fin (m + 1) → T3, ENNReal.ofReal (exp (-qC c γ W))

theorem I1_prod (m : ℕ) : I1 m = ∏ c, (Lc m c).toReal := by
  have h : ∫⁻ ξ : Kap m → Col, ENNReal.ofReal (exp (-∑ c, qC c (gC ξ c) (wC ξ c))) = ∏ c, Lc m c := by
    have e : ∀ ξ : Kap m → Col, ENNReal.ofReal (exp (-∑ c, qC c (gC ξ c) (wC ξ c))) = ∏ c, ENNReal.ofReal (exp (-qC c (ξ (Sum.inl ()) c) fun b j => ξ (Sum.inr (b, j)) c)) := fun ξ => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.sum_neg_distrib]; rfl
    have hf : ∀ c, Measurable fun w : Kap m → ℂ => ENNReal.ofReal (exp (-qC c (w (Sum.inl ())) fun b j => w (Sum.inr (b, j)))) := fun c => by
      have := (continuous_qC (m := m) c).comp (by fun_prop : Continuous fun w : Kap m → ℂ => (w (Sum.inl ()), fun (b : Fin (m + 1) ⊕ Fin (m + 1)) (j : Fin 3) => w (Sum.inr (b, j))))
      exact (Real.continuous_exp.comp this.neg).measurable.ennreal_ofReal
    simp only [e]
    rw [swap_pi (B := Kap m) (C := Fin 4) (G := fun V => ∏ c, ENNReal.ofReal (exp (-qC c (V c (Sum.inl ())) fun b j => V c (Sum.inr (b, j)))))
      (Finset.measurable_fun_prod _ fun c _ => (hf c).comp (measurable_pi_apply c)),
      show (volume : Measure (Fin 4 → Kap m → ℂ)) = Measure.pi fun _ => volume from rfl, lint_pi volume hf]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact kap_split (B := Fin (m + 1) ⊕ Fin (m + 1)) (C := Fin 3) (A := ℂ) (F := fun γ W => ENNReal.ofReal (exp (-qC c γ W))) (Real.continuous_exp.comp (continuous_qC c).neg).measurable.ennreal_ofReal
  have hc : Continuous fun ξ : Kap m → Col => exp (-∑ c, qC c (gC ξ c) (wC ξ c)) := Real.continuous_exp.comp continuous_form.neg
  rw [I1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) hc.aestronglyMeasurable, h, ENNReal.toReal_prod]

/-- The constant of one step, for one colour. -/
def kr (c : Fin 4) : ℝ := rK (3 * nA c) (sS c) * rK (3 * nB c) (sS c) * (oK (3 * (16 - sS c ^ 2))).toReal ^ 2 / (vc (mXe c) * vc (mYe c)).toReal

theorem vv_pos (c : Fin 4) : 0 < (vc (mXe c) * vc (mYe c)).toReal :=
  ENNReal.toReal_pos (mul_ne_zero (vc_ne _).1 (vc_ne _).1) (ENNReal.mul_ne_top (vc_ne _).2 (vc_ne _).2)

theorem kr_pos (c : Fin 4) : 0 < kr c := by
  have hs := sS_mem c
  have h1 := rK_pos (show 0 < 3 * nA c by have := nA_pos c; positivity) hs.1
  have h2 := rK_pos (show 0 < 3 * nB c by have := nB_pos c; positivity) hs.1
  have h3 := oK_ne (3 * (16 - sS c ^ 2)) (by have := kp_pos c; positivity)
  have h4 := ENNReal.toReal_pos h3.1 h3.2
  exact div_pos (by positivity) (vv_pos c)

theorem Lc_eq (m : ℕ) (c : Fin 4) : (Lc m c).toReal = kr c ^ (m + 1) * ((circ (m + 1) (64 / sS c ^ 2 - 4)).det ^ 2)⁻¹ * Gz.toReal := by
  have hs := sS_mem c
  have hd := circ_pos (n := m + 1) hs.1 hs.2
  have h1 := rK_pos (show 0 < 3 * nA c by have := nA_pos c; positivity) hs.1
  have h2 := rK_pos (show 0 < 3 * nB c by have := nB_pos c; positivity) hs.1
  have h := congrArg ENNReal.toReal (colour_int (m := m) c)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  have hv := vv_pos c
  have h3 : (Lc m c).toReal = (rK (3 * nA c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det * (rK (3 * nB c) (sS c) ^ (m + 1) / (circ (m + 1) (64 / sS c ^ 2 - 4)).det) *
      (((oK (3 * (16 - sS c ^ 2))).toReal ^ 2) ^ (m + 1) * Gz.toReal)) / (vc (mXe c) * vc (mYe c)).toReal ^ (m + 1) := by
    rw [eq_div_iff (pow_pos hv _).ne']; exact h
  rw [h3, kr, div_pow, mul_pow, mul_pow]
  field_simp

/-- **The Gaussian integral of the chain in closed form.** -/
theorem I1_eq (m : ℕ) : I1 m / I0 = (∏ c, kr c * rr c ^ 2) ^ (m + 1) * DD (m + 1) := by
  have hG := ENNReal.toReal_pos Gz_ne.1 Gz_ne.2
  rw [I1_prod, I0_eq]
  simp only [Lc_eq, circ_inv (Nat.succ_pos m)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc, div_self (pow_pos hG 4).ne', mul_one, ← Finset.prod_pow, DD, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => by simp only [Nat.succ_eq_add_one, mul_pow]; ring

/-- The scale of one step. -/
def sc (β : ℝ) : ℝ := om1 β ^ 6 / (cS ^ 6 * ∏ c, kr c * rr c ^ 2)

theorem scK_pos : 0 < cS ^ 6 * ∏ c, kr c * rr c ^ 2 := mul_pos (pow_pos cS_pos 6) (Finset.prod_pos fun c _ => mul_pos (kr_pos c) (pow_pos (rr_pos c) 2))

theorem sc_pos {β : ℝ} (hβ : 0 < β) : 0 < sc β := div_pos (pow_pos (om1_pos hβ) 6) scK_pos

theorem sc_pow (β : ℝ) (n : ℕ) : sc β ^ n = ((cS ^ 6 * ∏ c, kr c * rr c ^ 2) ^ n)⁻¹ * om1 β ^ (6 * n) := by rw [sc, div_pow, ← pow_mul, div_eq_inv_mul]

/-- **The trace of `m + 1` steps, scaled, as the coupling goes to zero.** -/
theorem scaled_trace (m : ℕ) : Tendsto (fun β => sc β ^ (m + 1) * ∫ w : Cfg m, exp (-(β * SS 0 w)) ∂hQ (Kap m)) atTop (𝓝 (3 * DD (m + 1))) := by
  have h := (trace_limit m).const_mul (((cS ^ 6 * ∏ c, kr c * rr c ^ 2) ^ (m + 1))⁻¹)
  have hk := (pow_pos scK_pos (m + 1)).ne'
  have e : ((cS ^ 6 * ∏ c, kr c * rr c ^ 2) ^ (m + 1))⁻¹ * (3 * (cS ^ (6 * (m + 1)) * I1 m / I0)) = 3 * DD (m + 1) := by
    rw [mul_div_assoc, I1_eq, inv_mul_eq_iff_eq_mul₀ hk, mul_pow, pow_mul]; ring
  rw [e] at h
  exact h.congr fun β => by rw [sc_pow]; ring

/-- The turned trace, scaled, is nothing in the limit. -/
theorem scaled_twist (m : ℕ) {k : ZMod 3} (hk : k ≠ 0) : Tendsto (fun β => sc β ^ (m + 1) * ∫ w : Cfg m, exp (-(β * SS k w)) ∂hQ (Kap m)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := twist_small m hk
  have h1 := (om1_decay (6 * (m + 1)) hδ).const_mul (((cS ^ 6 * ∏ c, kr c * rr c ^ 2) ^ (m + 1))⁻¹)
  rw [mul_zero] at h1
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun β hβ => mul_nonneg (pow_pos (sc_pos hβ) _).le (h β hβ.le).1) ((eventually_gt_atTop 0).mono fun β hβ => ?_) h1
  rw [← mul_assoc, ← sc_pow]
  exact mul_le_mul_of_nonneg_left (h β hβ.le).2 (pow_pos (sc_pos hβ) _).le

/-! ## Room for a gap -/

theorem DD_ge {n : ℕ} (hn : 0 < n) : 1 ≤ DD n := by
  have h : ∏ _c : Fin 4, (1 : ℝ) ≤ DD n := Finset.prod_le_prod (fun _ _ => zero_le_one) fun c _ => by
    have h1 : rr c ^ n < 1 := pow_lt_one₀ (rr_pos c).le ((rr_le c).trans_lt tt_lt) hn.ne'
    have h2 : 0 < rr c ^ n := pow_pos (rr_pos c) n
    exact (one_le_inv₀ (pow_pos (by linarith) 4)).2 (pow_le_one₀ (by linarith) (by linarith))
  simpa using h

theorem DD_le {n : ℕ} (h : tt ^ n ≤ 1 / 32) : DD n ≤ 1 + 32 * tt ^ n := by
  have h0 : 0 < tt ^ n := pow_pos tt_pos n
  have h1 : DD n ≤ ∏ _c : Fin 4, ((1 - tt ^ n) ^ 4)⁻¹ := Finset.prod_le_prod (fun c _ => by positivity) fun c _ => by
    have h2 : rr c ^ n ≤ tt ^ n := pow_le_pow_left₀ (rr_pos c).le (rr_le c) n
    exact inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul] at h1
  have h3 : 1 - 16 * tt ^ n ≤ (1 - tt ^ n) ^ 16 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -tt ^ n by linarith) 16
    push_cast at this
    calc 1 - 16 * tt ^ n = 1 + 16 * -tt ^ n := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine h1.trans ((inv_anti₀ (by linarith) h3).trans ?_)
  rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- **A power at which the limits leave room for a gap `θ`.** -/
theorem choose_N {θ ε : ℝ} (hθ : tt < θ) (hε : 0 < ε) : ∃ (N : ℕ) (q : ℝ), 2 ≤ N ∧ 0 < q ∧ 1 - ε < q ∧ q * DD N < DD (N + 1) ∧ 2 * (DD N - q ^ N) < (θ * q) ^ N ∧ 2 * DD N - q ^ N < (1 + ε) ^ N := by
  have hθ0 : 0 < θ := tt_pos.trans hθ
  have hx : tt / θ < 1 := (div_lt_one hθ0).2 hθ
  have hx0 : 0 ≤ tt / θ := div_nonneg tt_pos.le hθ0.le
  have l1 : Tendsto (fun N : ℕ => (N : ℝ) * (tt / θ) ^ N) atTop (𝓝 0) := tendsto_self_mul_const_pow_of_lt_one hx0 hx
  have l2 : Tendsto (fun N : ℕ => (N : ℝ) * tt ^ N) atTop (𝓝 0) := tendsto_self_mul_const_pow_of_lt_one tt_pos.le tt_lt
  have l3 : Tendsto (fun N : ℕ => tt ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one tt_pos.le tt_lt
  have l4 : Tendsto (fun N : ℕ => (1 + ε) ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := ((l1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))).and ((l2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))).and
    ((l3.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 1000) (ε / 64) by positivity))).and ((l4.eventually_gt_atTop 3).and (eventually_ge_atTop 2))))).exists
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ht0 : 0 < tt ^ N := pow_pos tt_pos N
  have ht1 := h3.trans_le (min_le_left _ _)
  have ht2 := h3.trans_le (min_le_right _ _)
  have hD := DD_le (n := N) (by linarith)
  have hD1 := DD_ge (n := N) (by omega)
  have hD2 := DD_ge (n := N + 1) (by omega)
  set d := 32 * tt ^ N with hd
  have hd0 : 0 < d := by positivity
  have hq0 : 0 < 1 - 2 * d := by linarith
  have hb : 1 - 2 * N * d ≤ (1 - 2 * d) ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * d) by linarith) N
    calc 1 - 2 * N * d = 1 + N * -(2 * d) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hNd : 2 * N * d < 1 / 10 := by
    have : 2 * N * d = 64 * (N * tt ^ N) := by rw [hd]; ring
    rw [this]; linarith
  refine ⟨N, 1 - 2 * d, h5, hq0, by linarith, ?_, ?_, ?_⟩
  · calc (1 - 2 * d) * DD N ≤ (1 - 2 * d) * (1 + d) := mul_le_mul_of_nonneg_left hD hq0.le
      _ < 1 := by nlinarith
      _ ≤ _ := hD2
  · have hθN : 0 < θ ^ N := pow_pos hθ0 N
    have h6 : tt ^ N = (tt / θ) ^ N * θ ^ N := by rw [← mul_pow, div_mul_cancel₀ _ hθ0.ne']
    have h7 : N * tt ^ N < 1 / 1000 * θ ^ N := by rw [h6, ← mul_assoc]; exact mul_lt_mul_of_pos_right h1 hθN
    have h8 : 2 * (DD N - (1 - 2 * d) ^ N) ≤ 2 * (d + 2 * N * d) := by linarith
    have h9 : d + 2 * N * d ≤ 96 * (N * tt ^ N) := by rw [hd]; nlinarith
    rw [mul_pow]
    have h10 : θ ^ N * (9 / 10) ≤ θ ^ N * (1 - 2 * d) ^ N := mul_le_mul_of_nonneg_left (by linarith) hθN.le
    linarith
  · have : 0 < (1 - 2 * d) ^ N := pow_pos hq0 N
    linarith

end RH.CrystalStep
