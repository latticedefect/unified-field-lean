import Vendor.Whole.Dec29.TwistedTorus.Explicit

/-!
# One power of the side for every condition

* `small_far`: the fields of large action, and those with a second unit of flux, are nothing against the Gaussian of the box once `β ≥ K m⁹`.
* **`box_rate`**: for each `ε` one `K` serves every box: with sides at most `m` and `β ≥ K m³³` the scaled partition function is one number `Λ` of the box up to `5ε`, and with a second unit of flux it is below `ε Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Filter Topology RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-- The twisted partition function with a second unit of flux. -/
def Zb' (t a l : ℕ) (β : ℝ) : ℝ := ∫ u, exp (-(β * act' u)) ∂lkHaar (BX t a l)

theorem om_le {β : ℝ} (hβ : 1 ≤ β) : om β ≤ β ^ 2 * gam 1 := by
  have h : (√β) ^ 4 = β ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by linarith)]
  unfold om; rw [h]
  exact mul_le_mul_of_nonneg_left (gam_le hβ) (by positivity)

theorem wB_le {β : ℝ} (hβ : 1 ≤ β) : wB β ≤ β ^ 6 * gam 1 ^ 3 := by
  have h : (√β) ^ 12 = β ^ 6 := by rw [show 12 = 2 * 6 from rfl, pow_mul, sq_sqrt (by linarith)]
  unfold wB; rw [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gam_pos (by linarith)).le (gam_le hβ) 3) (by positivity)

theorem wB_pos {β : ℝ} (hβ : 0 < β) : 0 < wB β := mul_pos (pow_pos (sqrt_pos.2 hβ) _) (pow_pos (gam_pos hβ) _)

theorem one_le_side {m : ℕ} (hm : ∀ μ, side t a l μ ≤ m) (n : ℕ) : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (m_pos hm)

/-- **The Gaussian of the box is at least `e^{−K m⁵}`.** -/
theorem Iq_exp : ∃ K : ℝ, 0 < K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ c : ℝ, 0 < c → (∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) →
    exp (-(K * m ^ 5)) ≤ Iq t a l := by
  have hk := k₀_pos
  refine ⟨4 * (672 ^ 2 / k₀ + 8), by positivity, fun t a l m _ _ _ hm c hc hlow => le_trans ?_ (Iq_low hc hlow)⟩
  have hM := m_pos hm
  have hKd := Kd_le hm
  have hK : (0 : ℝ) < Fintype.card (Kd t a l) := by
    have : Nonempty (Kd t a l) := ⟨Sum.inr (Sum.inl (0, 0, 0, 0))⟩
    exact_mod_cast Fintype.card_pos
  have h1 := pow_le_exp (A := 672 ^ 2 / k₀) (b := 4) (n := Fintype.card (Fr t a l)) (by positivity) hM (by norm_num) (free_le hm)
  rw [exp_neg]
  refine (inv_anti₀ (by positivity) h1).trans ?_
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h2 : (32 * (Fintype.card (Kd t a l) : ℝ)) ^ 2 ≤ 672 ^ 2 * m ^ 8 := by
    calc (32 * (Fintype.card (Kd t a l) : ℝ)) ^ 2 ≤ (32 * (21 * m ^ 4)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, inv_div]
  exact div_le_div_of_nonneg_left hk.le (by positivity) h2

/-- **The far fields are nothing.** -/
theorem small_far {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ c : ℝ, 0 < c → (∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) →
    ∀ β, K * (m : ℝ) ^ 9 ≤ β → (n₀ + 4 * om β) * wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / m ^ 4))) ≤ ε * Iq t a l := by
  obtain ⟨K₁, hK₁, hI⟩ := Iq_exp
  have hn := n₀_pos
  have hg := gam_pos one_pos
  set g := gam 1 with hgd
  set K₂ := (n₀ + 4 * g) + 1 * (g ^ 3 + 8) + 8 * (16 / σ + 8) + K₁ + |log ε| with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨max 1 (2 * K₂ / σ), le_max_left _ _, fun t a l m _ _ _ hm c hc hlow β hβ => ?_⟩
  have hM := m_pos hm
  set M : ℝ := (m : ℝ) with hMd
  have hM5 : 1 ≤ M ^ 5 := one_le_pow₀ hM
  have hM9 : 1 ≤ M ^ 9 := one_le_pow₀ hM
  have hβ1 : 1 ≤ β := by
    have : 1 * 1 ≤ max 1 (2 * K₂ / σ) * M ^ 9 := mul_le_mul (le_max_left _ _) hM9 (by norm_num) (by positivity)
    linarith
  have hβ0 : 0 < β := by linarith
  set N := Fintype.card (BX t a l) with hN
  have hNM : (N : ℝ) ≤ M ^ 4 := card_le hm
  have hs : 0 < σ / M ^ 4 := by positivity
  -- the powers of `β`
  have a1 : n₀ + 4 * om β ≤ (n₀ + 4 * g) * β ^ 2 := by
    have := om_le hβ1
    have : 1 ≤ β ^ 2 := one_le_pow₀ hβ1
    nlinarith
  have a2 : wB β ^ N ≤ (g ^ 3) ^ N * β ^ (6 * N) := by
    refine (pow_le_pow_left₀ (wB_pos hβ0).le (wB_le hβ1) N).trans (le_of_eq ?_)
    rw [mul_pow, pow_mul]; ring
  have a3 := pow_beta hβ0 hs (n := 6 * N + 2) (by omega)
  have a4 : (2 * ((6 * N + 2 : ℕ) : ℝ) / (σ / M ^ 4)) ^ (6 * N + 2) ≤ exp (8 * (16 / σ + 8) * M ^ 5) := by
    have hn8 : ((6 * N + 2 : ℕ) : ℝ) ≤ 8 * M ^ 4 := by push_cast; have := one_le_pow₀ (n := 4) hM; linarith
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_exp (A := 16 / σ) (b := 8) (by positivity) hM (by norm_num) hn8)
    rw [div_div_eq_mul_div]
    calc 2 * ((6 * N + 2 : ℕ) : ℝ) * M ^ 4 / σ ≤ 2 * (8 * M ^ 4) * M ^ 4 / σ := by gcongr
      _ = _ := by ring
  have a5 : (g ^ 3) ^ N ≤ exp (1 * (g ^ 3 + 8) * M ^ 5) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_exp (A := g ^ 3) (b := 1) (n := N) (by positivity) hM (by norm_num) (by linarith))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)
  have a6 : n₀ + 4 * g ≤ exp ((n₀ + 4 * g) * M ^ 5) := by
    have := add_one_le_exp ((n₀ + 4 * g) * M ^ 5)
    nlinarith
  have a7 := hI t a l m hm c hc hlow
  have a8 : exp (-(|log ε| * M ^ 5)) ≤ ε := by
    rw [← le_log_iff_exp_le hε]
    have := neg_abs_le (log ε)
    nlinarith [abs_nonneg (log ε)]
  have a9 : K₂ * M ^ 5 ≤ β * (σ / M ^ 4) / 2 := by
    have h1 : 2 * K₂ / σ * M ^ 9 ≤ β := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hβ
    rw [le_div_iff₀ two_pos, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc K₂ * M ^ 5 * 2 * M ^ 4 = 2 * K₂ / σ * M ^ 9 * σ := by field_simp
      _ ≤ β * σ := mul_le_mul_of_nonneg_right h1 hσ.le
  have hw0 := pow_pos (wB_pos hβ0) N
  calc (n₀ + 4 * om β) * wB β ^ N * exp (-(β * (σ / M ^ 4)))
      ≤ ((n₀ + 4 * g) * β ^ 2) * ((g ^ 3) ^ N * β ^ (6 * N)) * exp (-(β * (σ / M ^ 4))) := by gcongr
    _ = (n₀ + 4 * g) * (g ^ 3) ^ N * (β ^ (6 * N + 2) * exp (-(β * (σ / M ^ 4)))) := by ring
    _ ≤ exp ((n₀ + 4 * g) * M ^ 5) * exp (1 * (g ^ 3 + 8) * M ^ 5) * (exp (8 * (16 / σ + 8) * M ^ 5) * exp (-(β * (σ / M ^ 4) / 2))) := by
        refine mul_le_mul (mul_le_mul a6 a5 (by positivity) (exp_pos _).le) (a3.trans (mul_le_mul_of_nonneg_right a4 (exp_pos _).le)) (by positivity) (by positivity)
    _ = exp ((n₀ + 4 * g) * M ^ 5 + 1 * (g ^ 3 + 8) * M ^ 5 + (8 * (16 / σ + 8) * M ^ 5 + -(β * (σ / M ^ 4) / 2))) := by rw [exp_add, exp_add, exp_add]
    _ ≤ exp (-(|log ε| * M ^ 5) + -(K₁ * M ^ 5)) := by
        refine exp_le_exp.2 ?_
        have a10 : K₂ * M ^ 5 = (n₀ + 4 * g) * M ^ 5 + 1 * (g ^ 3 + 8) * M ^ 5 + 8 * (16 / σ + 8) * M ^ 5 + K₁ * M ^ 5 + |log ε| * M ^ 5 := by rw [hK₂]; ring
        linarith
    _ = exp (-(|log ε| * M ^ 5)) * exp (-(K₁ * M ^ 5)) := exp_add _ _
    _ ≤ ε * Iq t a l := mul_le_mul a8 a7 (exp_pos _).le hε.le

set_option maxHeartbeats 800000 in
/-- **The box at weak coupling with a rate.** -/
theorem box_rate {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∃ Λ : ℝ, 0 < Λ ∧ ∀ β, K * (m : ℝ) ^ 33 ≤ β →
    |wB β ^ Fintype.card (BX t a l) * Zb t a l β - Λ| ≤ 5 * ε * Λ ∧ wB β ^ Fintype.card (BX t a l) * Zb' t a l β ≤ ε * Λ := by
  have hn := n₀_pos
  have hr₁ := r₁_pos
  obtain ⟨C, hC, hcoer⟩ := coercive
  obtain ⟨s₀, β₁, hs₀, hβ₁, hav⟩ := holAve hε0
  obtain ⟨κ, hκ, hfar⟩ := twice_far
  set σ := min (s₀ / 76832) κ with hσd
  have hσ : 0 < σ := lt_min (by positivity) hκ
  obtain ⟨K₁, hK₁, hsm⟩ := small_far hσ hε0
  set c₃ := 1 / (4 + 2 * C) with hc₃d
  have hc₃ : 0 < c₃ := by positivity
  set ρ := min (1 / 34) (min (r₁ / 3) (ε * c₃ / 102816)) with hρd
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ ≤ 1 / 34 := min_le_left _ _
  have hρ2 : ρ ≤ r₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ε * c₃ / 102816 := (min_le_right _ _).trans (min_le_right _ _)
  set K₃ := 8 * (1344 / c₃ + 8) + |log ε| with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hK4' : 0 ≤ 2 * K₃ / (c₃ * ρ ^ 2) := by positivity
  refine ⟨K₁ + β₁ + 2 * K₃ / (c₃ * ρ ^ 2), by linarith, fun t a l m _ _ _ hm => ?_⟩
  have hM := m_pos hm
  set M : ℝ := (m : ℝ) with hMd
  have hP : ∀ n : ℕ, 1 ≤ M ^ n := fun n => one_le_pow₀ hM
  have hP0 : ∀ n : ℕ, 0 < M ^ n := fun n => by positivity
  set c := c₃ / M ^ 4 with hcd
  have hc : 0 < c := by positivity
  have hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w := fun w => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (fh_low hC (fun u hu => hcoer t a l m hm u hu) w)
    rw [hcd, hc₃d, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [hP 4]
  have hI : 0 < Iq t a l := (qh_form hc hlow).integral_pos _
  refine ⟨4 * Iq t a l / n₀, by positivity, fun β hβ => ?_⟩
  have h33 := hP 33
  have hK4 : 0 ≤ 2 * K₃ / (c₃ * ρ ^ 2) := by positivity
  have e0 : (K₁ + β₁ + 2 * K₃ / (c₃ * ρ ^ 2)) * M ^ 33 = K₁ * M ^ 33 + β₁ * M ^ 33 + 2 * K₃ / (c₃ * ρ ^ 2) * M ^ 33 := by ring
  rw [e0] at hβ
  have p1 : 0 ≤ K₁ * M ^ 33 := mul_nonneg (by linarith) (hP0 33).le
  have p2 : β₁ ≤ β₁ * M ^ 33 := le_mul_of_one_le_right hβ₁.le h33
  have p3 : 0 ≤ 2 * K₃ / (c₃ * ρ ^ 2) * M ^ 33 := mul_nonneg hK4 (hP0 33).le
  have g1 : K₁ * M ^ 9 ≤ β := by
    have : K₁ * M ^ 9 ≤ K₁ * M ^ 33 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by norm_num)) (by linarith)
    linarith
  have g2 : β₁ ≤ β := by linarith
  have g3 : 2 * K₃ / (c₃ * ρ ^ 2) * M ^ 33 ≤ β := by linarith
  have hβ0 : 0 < β := hβ₁.trans_le g2
  have hsmall := hsm t a l m hm c hc hlow β g1
  have hw0 : 0 < wB β ^ Fintype.card (BX t a l) := pow_pos (wB_pos hβ0) _
  constructor
  · -- the box
    have hav' : ∀ u : Lk (BX t a l), (bg t a l).act (cut u) < σ / M ^ 4 → |om β * M₁ β (hub (cut u)) - n₀| ≤ ε * n₀ := fun u hu => by
      refine hav β g2 _ ((hub_small (fun x μ h => cut_tree h) hm).trans_lt ?_)
      rw [lt_div_iff₀ (hP0 4)] at hu
      have : σ ≤ s₀ / 76832 := min_le_left _ _
      rw [le_div_iff₀ (by norm_num)] at this
      calc 76832 * M ^ 4 * (bg t a l).act (cut u) = 76832 * ((bg t a l).act (cut u) * M ^ 4) := by ring
        _ < 76832 * σ := mul_lt_mul_of_pos_left hu (by norm_num)
        _ ≤ s₀ := by linarith
    -- the radius
    set r := ρ / M ^ 12 with hrd
    have hr : 0 < r := by positivity
    have hrρ : r ≤ ρ := div_le_self hρ.le (hP 12)
    have hKd := Kd_le hm
    have hFr := free_le hm
    have hKd0 : (0 : ℝ) ≤ Fintype.card (Kd t a l) := Nat.cast_nonneg _
    have hFr1 : (1 : ℝ) ≤ Fintype.card (Fr t a l) := by exact_mod_cast (by rw [card_free]; omega : 1 ≤ Fintype.card (Fr t a l))
    have q1 : 4 * Fintype.card (Fr t a l) * (306 * r * Fintype.card (Kd t a l) / c) ≤ ε := by
      calc 4 * Fintype.card (Fr t a l) * (306 * r * Fintype.card (Kd t a l) / c) ≤ 4 * (4 * M ^ 4) * (306 * r * (21 * M ^ 4) / c) := by gcongr
        _ = 102816 * ρ / c₃ := by rw [hrd, hcd]; field_simp; ring
        _ ≤ ε := by rw [div_le_iff₀ hc₃]; rw [le_div_iff₀ (by norm_num)] at hρ3; linarith
    have q2 : 306 * r * Fintype.card (Kd t a l) / c ≤ 1 / 2 := by
      have h0 : 0 ≤ 306 * r * Fintype.card (Kd t a l) / c := by positivity
      have h1 : 4 * 1 * (306 * r * Fintype.card (Kd t a l) / c) ≤ 4 * Fintype.card (Fr t a l) * (306 * r * Fintype.card (Kd t a l) / c) := by gcongr
      linarith
    have q3 : exp (-(β * c * r ^ 2 / 2)) * √(2 * (32 * Fintype.card (Kd t a l)) / c) ^ (4 * Fintype.card (Fr t a l)) ≤ ε := by
      have h1 : √(2 * (32 * Fintype.card (Kd t a l)) / c) ^ (4 * Fintype.card (Fr t a l)) ≤ exp (8 * (1344 / c₃ + 8) * M ^ 5) := by
        rw [show 4 * Fintype.card (Fr t a l) = 2 * (2 * Fintype.card (Fr t a l)) by ring, pow_mul, sq_sqrt (by positivity)]
        refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_exp (A := 1344 / c₃) (b := 8) (by positivity) hM (by norm_num) (by push_cast; linarith))
        calc 2 * (32 * (Fintype.card (Kd t a l) : ℝ)) / c ≤ 2 * (32 * (21 * M ^ 4)) / c := by gcongr
          _ = _ := by rw [hcd]; field_simp; ring
      have h2 : K₃ * M ^ 5 ≤ β * c * r ^ 2 / 2 := by
        have e : β * c * r ^ 2 / 2 = β * (c₃ * ρ ^ 2) / (2 * M ^ 28) := by rw [hcd, hrd]; field_simp
        rw [e, le_div_iff₀ (by positivity)]
        calc K₃ * M ^ 5 * (2 * M ^ 28) = 2 * K₃ / (c₃ * ρ ^ 2) * M ^ 33 * (c₃ * ρ ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right g3 (by positivity)
      calc _ ≤ exp (-(β * c * r ^ 2 / 2)) * exp (8 * (1344 / c₃ + 8) * M ^ 5) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
        _ = exp (-(β * c * r ^ 2 / 2) + 8 * (1344 / c₃ + 8) * M ^ 5) := (exp_add _ _).symm
        _ ≤ exp (log ε) := by
            refine exp_le_exp.2 ?_
            have h3 := neg_abs_le (log ε)
            have h4 : |log ε| ≤ |log ε| * M ^ 5 := le_mul_of_one_le_right (abs_nonneg _) (hP 5)
            have h5 : K₃ * M ^ 5 = 8 * (1344 / c₃ + 8) * M ^ 5 + |log ε| * M ^ 5 := by rw [hK₃]; ring
            linarith
        _ = ε := exp_log hε0
    have hJ := fh_rate hc hlow hr (by linarith) (by linarith) (by linarith) q1 q2 hβ0 q3
    exact box_near hβ0 hε0.le hε hI hav' hJ hsmall
  · -- with a second unit of flux
    have h1 : Zb' t a l β ≤ exp (-(β * (σ / M ^ 4))) := by
      have hc' : Continuous fun u : Lk (BX t a l) => exp (-(β * act' u)) := by
        have : Continuous (act' : Lk (BX t a l) → ℝ) := by
          unfold act' Bg.face Bg.T
          refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
          exact (continuous_plaq 2).comp (by fun_prop)
        fun_prop
      have h := integral_mono (compact_integrable (m := lkHaar (BX t a l)) hc') (integrable_const (exp (-(β * (σ / M ^ 4))))) fun u => by
        refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ0.le))
        rw [div_le_iff₀ (hP0 4)]
        have := hfar t a l m hm u
        have : σ ≤ κ := min_le_right _ _
        linarith
      simpa [Zb'] using h
    have h2 : n₀ * (wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4)))) ≤ ε * Iq t a l := by
      refine le_trans ?_ hsmall
      have := om_pos hβ0
      have h3 : 0 < wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4))) := by positivity
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h3.le
    calc wB β ^ Fintype.card (BX t a l) * Zb' t a l β ≤ wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4))) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ ≤ ε * Iq t a l / n₀ := by rw [le_div_iff₀ hn]; linarith
      _ ≤ ε * (4 * Iq t a l / n₀) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hε0 hI]) hn.le

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.small_far
#print axioms RH.TwistedTorus.box_rate
