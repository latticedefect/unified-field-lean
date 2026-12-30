import Vendor.Whole.Dec30.WaveSystem.TrackK1.Count

/-!
# Wave system, Track K1, module 2b: between the band and the vacuum, at most one bound state

## Hits used

* Module 1: **`Gk`**, **`Rk_prod`** (`Rk = u · Π_{i≠i₀} Q_i · Gk` off the cusp modes), `Qk_vac`.
* Module 2: `CellData`, **`f_eq`** (`f = (1 − qu) R`), **`R_vac_pos`**, `Q_pos`, `in_disc`, `edge_sq`, `R_cont`.

## This module (`1 < qu`, `qu² < 1`, i.e. `z ∈ (1/√q, 1)`, energies between the band edge `2√q` and the vacuum `q + 1`)

* **`Qvac_div_Q_le`**: `Q_{i₀}/Q_i` decreases on `0 < u`, `qu² < 1`, for every mode with `λ_i ≤ q + 1`. The identity is
  `Q_α(x₂)Q_β(x₁) − Q_α(x₁)Q_β(x₂) = −(α − β)(x₂ − x₁)(1 − q x₁x₂)` for two Ihara factors with the same `q`.
* **`G_lt`**: `G = (1 − u)/u + w_{i₀} + Σ_{i≠i₀} w_i Q_{i₀}/Q_i` is strictly decreasing there.
* **`above_unique`**: at most one zero of `f`; **`above_exists`**: one if `f(1/√q) > 0`; **`above_none`**: none if `f(1/√q) < 0`.
* **`zero_cases`**: every real zero of `f` inside the circle is the vacuum `u = 1/q`, or lies below the band (`u < 0`), or
  between the band and the vacuum (`1 < qu`).

**What it teaches.** On this side the secular function itself is not monotone (the vacuum's term rises while the cusp terms fall);
dividing by the vacuum's factor makes it so. The vacuum's own factor `(1 − u)(1 − qu)` is the clock against which every cusp
factor is read.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Finset

/-- `Q_{q+1}/Q_λ` decreases on `0 < u`, `qu² < 1`. -/
theorem Qvac_div_Q_le {q l x₁ x₂ : ℝ} (hl : l ≤ q + 1) (hx : x₁ < x₂) (h12 : q * (x₁ * x₂) < 1)
    (hQ1 : 0 < Qk q l x₁) (hQ2 : 0 < Qk q l x₂) :
    Qk q (q + 1) x₂ / Qk q l x₂ ≤ Qk q (q + 1) x₁ / Qk q l x₁ := by
  rw [div_le_div_iff₀ hQ2 hQ1]
  have key : Qk q (q + 1) x₂ * Qk q l x₁ - Qk q (q + 1) x₁ * Qk q l x₂ =
      -((q + 1 - l) * (x₂ - x₁) * (1 - q * (x₁ * x₂))) := by unfold Qk; ring
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hx.le)) (sub_pos.2 h12).le]

namespace CellData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : CellData ι)

/-- The function whose zeros between the band and the vacuum are those of `f`. -/
def G (x : ℝ) : ℝ := Gk d.q d.lam d.w d.i₀ x

theorem A_pos {x : ℝ} (h1 : d.q * x ^ 2 < 1) : 0 < Ak d.q d.lam d.i₀ x :=
  prod_pos fun j hj => Q_pos d.q_pos (d.ram j (mem_erase.1 hj).1) h1

theorem R_eq_G {x : ℝ} (h0 : 0 < x) (h1 : d.q * x ^ 2 < 1) : d.R x = x * Ak d.q d.lam d.i₀ x * d.G x :=
  Rk_prod d.vac h0.ne' fun i hi => (Q_pos d.q_pos (d.ram i hi) h1).ne'

/-- **`G` is strictly decreasing** on `0 < u`, `qu² < 1`. -/
theorem G_lt {x₁ x₂ : ℝ} (h0 : 0 < x₁) (hx : x₁ < x₂) (h1 : d.q * x₂ ^ 2 < 1) : d.G x₂ < d.G x₁ := by
  have hq := d.q_pos
  have h1' : d.q * x₁ ^ 2 < 1 := by nlinarith
  have h12 : d.q * (x₁ * x₂) < 1 := by nlinarith
  have hinv : (1 - x₂) / x₂ < (1 - x₁) / x₁ := by
    rw [div_lt_div_iff₀ (by linarith) h0]
    nlinarith
  have hsum : ∑ i ∈ univ.erase d.i₀, d.w i * (Qk d.q (d.q + 1) x₂ / Qk d.q (d.lam i) x₂) ≤
      ∑ i ∈ univ.erase d.i₀, d.w i * (Qk d.q (d.q + 1) x₁ / Qk d.q (d.lam i) x₁) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Qvac_div_Q_le (d.lam_le i) hx h12
      (Q_pos hq (d.ram i (mem_erase.1 hi).1) h1') (Q_pos hq (d.ram i (mem_erase.1 hi).1) h1)) (d.w_nonneg i)
  unfold G Gk
  rw [d.vac]
  linarith

theorem G_zero_of_f {x : ℝ} (ha : 1 < d.q * x) (h1 : d.q * x ^ 2 < 1) (hf : d.f x = 0) : d.G x = 0 := by
  have h0 : 0 < x := by by_contra h; push Not at h; nlinarith [d.q_pos]
  rw [d.f_eq, d.R_eq_G h0 h1] at hf
  rcases mul_eq_zero.1 hf with h | h
  · linarith
  · exact (mul_eq_zero.1 h).resolve_left (mul_pos h0 (d.A_pos h1)).ne'

/-- **At most one bound state between the band and the vacuum.** -/
theorem above_unique {x₁ x₂ : ℝ} (ha₁ : 1 < d.q * x₁) (h1₁ : d.q * x₁ ^ 2 < 1) (ha₂ : 1 < d.q * x₂)
    (h1₂ : d.q * x₂ ^ 2 < 1) (hf₁ : d.f x₁ = 0) (hf₂ : d.f x₂ = 0) : x₁ = x₂ := by
  have e₁ := d.G_zero_of_f ha₁ h1₁ hf₁
  have e₂ := d.G_zero_of_f ha₂ h1₂ hf₂
  have p₁ : 0 < x₁ := by by_contra h; push Not at h; nlinarith [d.q_pos]
  have p₂ : 0 < x₂ := by by_contra h; push Not at h; nlinarith [d.q_pos]
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · linarith [d.G_lt p₁ h h1₂]
  · exact h
  · linarith [d.G_lt p₂ h h1₁]

omit [DecidableEq ι] in
theorem q_mul_edge : d.q * (1 / √d.q) = √d.q := by rw [mul_one_div, Real.div_sqrt]

omit [DecidableEq ι] in
theorem one_lt_sqrt : 1 < √d.q := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) d.one_lt

omit [DecidableEq ι] in
theorem inv_q_lt_edge : 1 / d.q < 1 / √d.q := by
  have h := d.one_lt_sqrt
  have hs : 0 < √d.q := by linarith
  rw [div_lt_div_iff₀ d.q_pos hs, one_mul, one_mul]
  nlinarith [Real.mul_self_sqrt d.q_pos.le]

theorem R_edge_neg (h : 0 < d.f (1 / √d.q)) : d.R (1 / √d.q) < 0 := by
  rw [d.f_eq, d.q_mul_edge] at h
  have := d.one_lt_sqrt
  nlinarith [mul_neg_of_neg_of_pos (by linarith : 1 - √d.q < 0) (by nlinarith : (0 : ℝ) < 1)]

/-- **One bound state between the band and the vacuum if `f(1/√q) > 0`.** -/
theorem above_exists (h : 0 < d.f (1 / √d.q)) : ∃ x, 1 < d.q * x ∧ d.q * x ^ 2 < 1 ∧ d.f x = 0 := by
  have hR := d.R_edge_neg h
  have hlt := d.inv_q_lt_edge
  obtain ⟨x, hx, hRx⟩ := intermediate_value_Ioo' hlt.le d.R_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (d.R (1 / √d.q)) (d.R (1 / d.q)) from ⟨hR, d.R_vac_pos⟩)
  have hq := d.q_pos
  have hpos : 0 < 1 / d.q := by positivity
  have ha : 1 < d.q * x := by
    have := mul_lt_mul_of_pos_left hx.1 hq
    rwa [mul_one_div_cancel hq.ne'] at this
  exact ⟨x, ha, d.in_disc (by linarith [hx.1]) hx.2, by rw [d.f_eq, hRx, mul_zero]⟩

/-- **No bound state between the band and the vacuum if `f(1/√q) < 0`.** -/
theorem above_none (h : d.f (1 / √d.q) < 0) : ¬ ∃ x, 1 < d.q * x ∧ d.q * x ^ 2 < 1 ∧ d.f x = 0 := by
  rintro ⟨x, ha, h1, hf⟩
  have hq := d.q_pos
  have hRb : 0 < d.R (1 / √d.q) := by
    rw [d.f_eq, d.q_mul_edge] at h
    have := d.one_lt_sqrt
    nlinarith
  have hs : 0 < 1 / √d.q := by have := Real.sqrt_pos.2 hq; positivity
  have p : 0 < x := by by_contra hc; push Not at hc; nlinarith
  have hxb : x < 1 / √d.q := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hc 2) hq.le, d.edge_sq]
  set x' := (x + 1 / √d.q) / 2 with hx'
  have h1' : d.q * x' ^ 2 < 1 := d.in_disc (by linarith) (by linarith)
  have hG : d.G x' < 0 := by linarith [d.G_lt p (by linarith : x < x') h1', d.G_zero_of_f ha h1 hf]
  have hRx' : d.R x' < 0 := by
    rw [d.R_eq_G (by linarith) h1']
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (d.A_pos h1')) hG
  obtain ⟨y, hy, hRy⟩ := intermediate_value_Ioo (by linarith : x' ≤ 1 / √d.q) d.R_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (d.R x') (d.R (1 / √d.q)) from ⟨hRx', hRb⟩)
  have hay : 1 < d.q * y := by nlinarith [hy.1]
  have := d.above_unique hay (d.in_disc (by linarith [hy.1]) hy.2) ha h1 (by rw [d.f_eq, hRy, mul_zero]) hf
  linarith [hy.1]

/-- **Every real zero inside the circle is the vacuum, below the band, or between the band and the vacuum.** -/
theorem zero_cases {x : ℝ} (hf : d.f x = 0) : x = 1 / d.q ∨ x < 0 ∨ 1 < d.q * x := by
  rcases lt_or_ge x 0 with h | h
  · exact Or.inr (Or.inl h)
  rcases lt_trichotomy (d.q * x) 1 with h2 | h2 | h2
  · exact absurd hf (d.f_pos h h2).ne'
  · left
    field_simp [d.q_pos.ne']
    linarith
  · exact Or.inr (Or.inr h2)

end CellData

end RH.WaveSystem.TrackK1
