import Vendor.Whole.Dec30.WaveSystem.TrackK1.Algebra

/-!
# Wave system, Track K1, module 2: the bound states on the real line, counted by the signs at the two band edges

## Hits used

* Module 1: **`fk`**, **`fk_eq`** (the vacuum's factor `1 − qu` splits off), **`fk_prod`** (the secular form), **`Rk_prod`**,
  `Qk_vac`.
* `OpenEnd/ShellJoins.lean`: `ihara_factor_pos` (`λ² < 8 ⇒ 1 − λu + 2u² > 0`); here **`Q_pos`** for every `q`, with `λ² ≤ 4q` and
  `qu² < 1`.
* `Dec14/TreeTrapping/TreeTrapping.lean`: the Koster–Slater picture (`bound_state_iff_green`: one defect binds iff `V G(E) = 1`;
  `bound_state_iff`: above the band iff `V` exceeds the threshold `1/G(2√q)`). The lead's self-energy is a defect
  `V(E) = tz(E) − 1` at the opened cell, and the two band-edge signs below are its thresholds.

## The data

`CellData`: real eigenvalues `λ_i` and weights `w_i ≥ 0` with `Σ w_i = 1` (the spectral measure at the opened cell), one vacuum
mode `λ_{i₀} = q + 1` of positive weight, every other mode Ramanujan, `λ_i² ≤ 4q`, and `q > 1`. Module 4 (`Spectral.lean`)
produces it for every Ramanujan half-step family at every cell. `f = fk` is the opened determinant `D_op` on the real line
(module 3).

## The theorems (in `u = z/√q`; the open unit disc in `z` is `qu² < 1`)

* **`f_pos`**: `f > 0` on `[0, 1/q)`: no bound state above the vacuum's energy.
* **`f_vac`**: `f(1/q) = 0` (the vacuum, `z = 1/√q`); **`R_vac_pos`**: `R(1/q) > 0`, so the vacuum is a simple zero
  (`f = (1 − qu) R`).
* **`f_one_ne`**: `f(1) ≠ 0`: the vacuum's other closed Ihara root `u = 1` is never a root once the cell is opened, so the
  vacuum is a pole of the echo.
* **Below the band** (`u < 0`, `z ∈ (−1, 0)`): **`below_unique`** at most one zero, because the secular function
  `1 + Σ w_i s/Q_i` is strictly increasing there (`s_div_Q_lt`); **`below_exists`**: one if `f(−1/√q) < 0`; **`below_none`**:
  none if `f(−1/√q) > 0`.
* **Between the band and the vacuum** (`1 < qu`, `z ∈ (1/√q, 1)`): **`above_unique`** at most one zero, because
  `G = (1 − u)/u + w_{i₀} + Σ w_i Q_{i₀}/Q_i` is strictly decreasing there (`Qvac_div_Q_le`); **`above_exists`**: one if
  `f(1/√q) > 0`; **`above_none`**: none if `f(1/√q) < 0`.

**What it teaches.** The bound states of an opened Ramanujan network are counted by two signs: the vacuum, always and simple; one
more below the band exactly when `D_op(−1/√q) < 0`; one more between the band and the vacuum exactly when `D_op(1/√q) > 0`.
These are Levinson's count in discrete form, and Koster and Slater's thresholds for the defect `V(E) = tz − 1` that the lead
puts on the cell (module 6 rewrites the signs as `V G > 1` at the band edges). Ramanujan is what makes each side monotone.

What is not here: complex zeros (`Reality.lean`), the matrices (modules 3, 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Finset

/-- **A cusp mode's Ihara factor is positive inside the circle**: `λ² ≤ 4q`, `qx² < 1` ⇒ `1 − λx + qx² > 0`. -/
theorem Q_pos {q l x : ℝ} (hq : 0 < q) (hl : l ^ 2 ≤ 4 * q) (hx : q * x ^ 2 < 1) : 0 < Qk q l x := by
  unfold Qk
  by_contra hneg
  push Not at hneg
  have h1 : (2 * q * x - l) ^ 2 + (4 * q - l ^ 2) = 4 * q * (1 - l * x + q * x ^ 2) := by ring
  have h2 : 4 * q * (1 - l * x + q * x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
  have h3 : (2 * q * x - l) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * q * x - l)]
  have h4 : l = 2 * q * x := by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3]
  have h5 : l ^ 2 = 4 * q := by nlinarith [sq_nonneg (2 * q * x - l)]
  rw [h4] at h5
  have h6 : 4 * q * (q * x ^ 2 - 1) = 0 := by linear_combination h5
  rcases mul_eq_zero.1 h6 with h | h
  · linarith
  · linarith

/-- The data at the opened cell: the spectral measure, one vacuum mode, every other mode Ramanujan. -/
structure CellData (ι : Type*) [Fintype ι] where
  q : ℝ
  lam : ι → ℝ
  w : ι → ℝ
  i₀ : ι
  one_lt : 1 < q
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  vac : lam i₀ = q + 1
  w_vac : 0 < w i₀
  ram : ∀ i, i ≠ i₀ → lam i ^ 2 ≤ 4 * q

namespace CellData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : CellData ι)

/-- The opened determinant on the real line. -/
def f (x : ℝ) : ℝ := fk d.q d.lam d.w x

/-- It, with the vacuum's factor removed. -/
def R (x : ℝ) : ℝ := Rk d.q d.lam d.w d.i₀ x

theorem f_eq (x : ℝ) : d.f x = (1 - d.q * x) * d.R x := fk_eq d.vac x

omit [DecidableEq ι] in
theorem q_pos : 0 < d.q := by linarith [d.one_lt]

theorem lam_lt (i : ι) : d.lam i < d.q + 1 ∨ d.lam i = d.q + 1 := by
  by_cases h : i = d.i₀
  · exact Or.inr (h ▸ d.vac)
  · left
    have := d.ram i h
    nlinarith [d.one_lt]

theorem lam_le (i : ι) : d.lam i ≤ d.q + 1 := (d.lam_lt i).elim le_of_lt le_of_eq

theorem f_cont : Continuous d.f := by unfold f fk Qk sk; fun_prop

theorem R_cont : Continuous d.R := by unfold R Rk Ak Ck Qk; fun_prop

theorem f_zero : d.f 0 = 1 := by simp [f, fk, Qk, sk]

/-- Every Ihara factor is positive on `qx² < 1`, `qx < 1`. -/
theorem Q_pos_all {x : ℝ} (h1 : d.q * x ^ 2 < 1) (h2 : d.q * x < 1) (i : ι) : 0 < Qk d.q (d.lam i) x := by
  by_cases hi : i = d.i₀
  · rw [hi, d.vac, Qk_vac]
    have hx : x < 1 := by by_contra h; push Not at h; nlinarith [d.one_lt]
    exact mul_pos (by linarith) (by linarith)
  · exact Q_pos d.q_pos (d.ram i hi) h1

/-- **No bound state above the vacuum's energy**: `f > 0` on `[0, 1/q)`. -/
theorem f_pos {x : ℝ} (h0 : 0 ≤ x) (h2 : d.q * x < 1) : 0 < d.f x := by
  have h1 : d.q * x ^ 2 < 1 := by nlinarith [d.one_lt]
  have hQ := d.Q_pos_all h1 h2
  have hP : 0 < ∏ i, Qk d.q (d.lam i) x := prod_pos fun i _ => hQ i
  have hs : 0 ≤ sk d.q x := by unfold sk; nlinarith
  have hS : 0 ≤ ∑ i, d.w i * ∏ j ∈ univ.erase i, Qk d.q (d.lam j) x :=
    sum_nonneg fun i _ => mul_nonneg (d.w_nonneg i) (prod_pos fun j _ => hQ j).le
  unfold f fk
  nlinarith [mul_nonneg hs hS]

/-- **The vacuum is a zero**: `f(1/q) = 0`. -/
theorem f_vac : d.f (1 / d.q) = 0 := by
  rw [f_eq, mul_one_div_cancel d.q_pos.ne', sub_self, zero_mul]

/-- **The vacuum is a simple zero**: `R(1/q) > 0`. -/
theorem R_vac_pos : 0 < d.R (1 / d.q) := by
  have hq := d.q_pos
  have hA : 0 < Ak d.q d.lam d.i₀ (1 / d.q) := prod_pos fun j hj =>
    Q_pos hq (d.ram j (mem_erase.1 hj).1) (by rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith [d.one_lt])
  have h0 : 1 - d.q * (1 / d.q) = 0 := by rw [mul_one_div_cancel hq.ne', sub_self]
  have hq1 : 1 / d.q < 1 := by rw [div_lt_one hq]; exact d.one_lt
  unfold R Rk
  rw [h0, mul_zero, zero_mul, add_zero]
  have := d.w_vac
  have : 0 < 1 / d.q := by positivity
  nlinarith [mul_pos (mul_pos this d.w_vac) hA, mul_pos (sub_pos.2 hq1) hA]

/-- **The vacuum is a pole of the echo**: `f(1) ≠ 0`. -/
theorem f_one_ne : d.f 1 ≠ 0 := by
  have hA : 0 < Ak d.q d.lam d.i₀ 1 := prod_pos fun j hj => by
    have := d.ram j (mem_erase.1 hj).1
    unfold Qk
    nlinarith [d.one_lt]
  rw [f_eq]
  unfold R Rk
  have e : (1 - d.q * 1) * ((1 - 1) * Ak d.q d.lam d.i₀ 1 + 1 * d.w d.i₀ * Ak d.q d.lam d.i₀ 1 +
      1 * (1 - 1) * (1 - d.q * 1) * Ck d.q d.lam d.w d.i₀ 1) = (1 - d.q) * (d.w d.i₀ * Ak d.q d.lam d.i₀ 1) := by ring
  rw [e]
  exact mul_ne_zero (by linarith [d.one_lt]) (mul_pos d.w_vac hA).ne'

/-! ## Below the band -/

/-- `s/Q` strictly increases on `u < 0` inside the circle. -/
theorem s_div_Q_lt {q l x₁ x₂ : ℝ} (hq : 0 < q) (hl : l ^ 2 ≤ 4 * q ∨ 1 ≤ l) (hx : x₁ < x₂) (h2 : x₂ < 0)
    (h1 : q * x₁ ^ 2 < 1) (hQ1 : 0 < Qk q l x₁) (hQ2 : 0 < Qk q l x₂) :
    sk q x₁ / Qk q l x₁ < sk q x₂ / Qk q l x₂ := by
  rw [div_lt_div_iff₀ hQ1 hQ2]
  have key : sk q x₂ * Qk q l x₁ - sk q x₁ * Qk q l x₂ =
      (x₂ - x₁) * (1 - q * (x₁ + x₂) + q * (l - 1) * (x₁ * x₂)) := by unfold sk Qk; ring
  have hx12 : 0 < x₁ * x₂ := mul_pos_of_neg_of_neg (by linarith) h2
  have hK : 0 < 1 - q * (x₁ + x₂) + q * (l - 1) * (x₁ * x₂) := by
    rcases hl with hl | hl
    · set r := √q with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hq
      have hrr : r * r = q := Real.mul_self_sqrt hq.le
      have hl2 : -2 * r ≤ l := by
        by_contra h
        push Not at h
        nlinarith [mul_pos (by linarith : 0 < -l - 2 * r) (by linarith : 0 < -l + 2 * r)]
      have hA : 0 < -r * x₁ := by nlinarith
      have hB : 0 < -r * x₂ := by nlinarith
      have hA1 : -r * x₁ < 1 := by nlinarith
      have hB1 : -r * x₂ < 1 := by nlinarith
      have e : 1 - q * (x₁ + x₂) + q * (l - 1) * (x₁ * x₂) =
          1 + r * ((-r * x₁) + (-r * x₂)) + (l - 1) * ((-r * x₁) * (-r * x₂)) := by rw [← hrr]; ring
      rw [e]
      have hAB := mul_pos hA hB
      have h3 : (-2 * r - 1) * ((-r * x₁) * (-r * x₂)) ≤ (l - 1) * ((-r * x₁) * (-r * x₂)) :=
        mul_le_mul_of_nonneg_right (by linarith) hAB.le
      nlinarith [mul_pos hA (sub_pos.2 hB1), mul_pos hB (sub_pos.2 hA1), mul_pos hr0 (mul_pos hA (sub_pos.2 hB1)),
        mul_pos hr0 (mul_pos hB (sub_pos.2 hA1)), mul_lt_one_of_nonneg_of_lt_one_left hA.le hA1 hB1.le]
    · nlinarith [mul_nonneg (mul_nonneg hq.le (sub_nonneg.2 hl)) hx12.le]
  nlinarith [mul_pos (sub_pos.2 hx) hK]

/-- The secular function. -/
def F (x : ℝ) : ℝ := 1 + ∑ i, d.w i * (sk d.q x / Qk d.q (d.lam i) x)

theorem Below_pos {x : ℝ} (h0 : x < 0) (h1 : d.q * x ^ 2 < 1) (i : ι) : 0 < Qk d.q (d.lam i) x :=
  d.Q_pos_all h1 (by nlinarith [d.q_pos]) i

theorem f_eq_F {x : ℝ} (h0 : x < 0) (h1 : d.q * x ^ 2 < 1) : d.f x = (∏ i, Qk d.q (d.lam i) x) * d.F x :=
  fk_prod fun i => (d.Below_pos h0 h1 i).ne'

theorem F_lt {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h2 : x₂ < 0) (h1 : d.q * x₁ ^ 2 < 1) : d.F x₁ < d.F x₂ := by
  have h1' : d.q * x₂ ^ 2 < 1 := by nlinarith [d.q_pos]
  have hl : ∀ i, d.lam i ^ 2 ≤ 4 * d.q ∨ 1 ≤ d.lam i := fun i => by
    by_cases hi : i = d.i₀
    · right; rw [hi, d.vac]; linarith [d.q_pos]
    · exact Or.inl (d.ram i hi)
  have hφ := fun i => s_div_Q_lt d.q_pos (hl i) hx h2 h1 (d.Below_pos (by linarith) h1 i) (d.Below_pos h2 h1' i)
  unfold F
  refine add_lt_add_right (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hφ i).le (d.w_nonneg i))
    ⟨d.i₀, mem_univ _, mul_lt_mul_of_pos_left (hφ d.i₀) d.w_vac⟩) 1

theorem F_zero_of_f {x : ℝ} (h0 : x < 0) (h1 : d.q * x ^ 2 < 1) (h : d.f x = 0) : d.F x = 0 := by
  rw [d.f_eq_F h0 h1] at h
  exact (mul_eq_zero.1 h).resolve_left (prod_pos fun i _ => d.Below_pos h0 h1 i).ne'

/-- **At most one bound state below the band.** -/
theorem below_unique {x₁ x₂ : ℝ} (h0₁ : x₁ < 0) (h1₁ : d.q * x₁ ^ 2 < 1) (h0₂ : x₂ < 0) (h1₂ : d.q * x₂ ^ 2 < 1)
    (hf₁ : d.f x₁ = 0) (hf₂ : d.f x₂ = 0) : x₁ = x₂ := by
  have e₁ := d.F_zero_of_f h0₁ h1₁ hf₁
  have e₂ := d.F_zero_of_f h0₂ h1₂ hf₂
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · linarith [d.F_lt h h0₂ h1₁]
  · exact h
  · linarith [d.F_lt h h0₁ h1₂]

omit [DecidableEq ι] in
theorem edge_sq : d.q * (1 / √d.q) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt d.q_pos.le, mul_one_div_cancel d.q_pos.ne']

omit [DecidableEq ι] in
theorem in_disc {x : ℝ} (ha : -(1 / √d.q) < x) (hb : x < 1 / √d.q) : d.q * x ^ 2 < 1 := by
  have h := d.edge_sq
  have hs : 0 < 1 / √d.q := by have := Real.sqrt_pos.2 d.q_pos; positivity
  nlinarith [d.q_pos, mul_pos (by linarith : 0 < 1 / √d.q - x) (by linarith : 0 < 1 / √d.q + x)]

/-- **One bound state below the band if `f(−1/√q) < 0`.** -/
theorem below_exists (h : d.f (-(1 / √d.q)) < 0) : ∃ x, x < 0 ∧ d.q * x ^ 2 < 1 ∧ d.f x = 0 := by
  have hs : 0 < 1 / √d.q := by have := Real.sqrt_pos.2 d.q_pos; positivity
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by linarith : -(1 / √d.q) ≤ 0) d.f_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (d.f (-(1 / √d.q))) (d.f 0) from ⟨h, by rw [f_zero]; norm_num⟩)
  exact ⟨x, hx.2, d.in_disc hx.1 (by linarith [hx.2]), hfx⟩

/-- **No bound state below the band if `f(−1/√q) > 0`.** -/
theorem below_none (h : 0 < d.f (-(1 / √d.q))) : ¬ ∃ x, x < 0 ∧ d.q * x ^ 2 < 1 ∧ d.f x = 0 := by
  rintro ⟨x, h0, h1, hf⟩
  have hs : 0 < 1 / √d.q := by have := Real.sqrt_pos.2 d.q_pos; positivity
  have ha : -(1 / √d.q) < x := by
    by_contra hc
    push Not at hc
    have hsq : (1 / √d.q) ^ 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ -x - 1 / √d.q) (by linarith : 0 ≤ -x + 1 / √d.q)]
    nlinarith [mul_le_mul_of_nonneg_left hsq d.q_pos.le, d.edge_sq]
  set x' := (-(1 / √d.q) + x) / 2 with hx'
  have h0' : x' < 0 := by linarith
  have h1' : d.q * x' ^ 2 < 1 := d.in_disc (by linarith) (by linarith)
  have hF : d.F x' < 0 := by linarith [d.F_lt (by linarith : x' < x) h0 h1', d.F_zero_of_f h0 h1 hf]
  have hfx' : d.f x' < 0 := by
    rw [d.f_eq_F h0' h1']
    exact mul_neg_of_pos_of_neg (prod_pos fun i _ => d.Below_pos h0' h1' i) hF
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' (by linarith : -(1 / √d.q) ≤ x') d.f_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (d.f x') (d.f (-(1 / √d.q))) from ⟨hfx', h⟩)
  have := d.below_unique (by linarith [hy.2]) (d.in_disc hy.1 (by linarith [hy.2])) h0 h1 hfy hf
  linarith [hy.2]

end CellData

end RH.WaveSystem.TrackK1
