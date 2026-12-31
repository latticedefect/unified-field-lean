import Vendor.Whole.Dec31.SpinningTop.Top
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Taub

/-!
# The flip of the racket: the path, the boost, and which axes are stable

Tom, 2026-12-31: "The Dzhanibekov Effect or Tennis Racket Theorem", "this is deep chase".

For a body with `0 < a < b < c`, spinning about its middle axis at the speed `w`, let `σ² = rate b a c w` (`wobble`).

* **`flip_path`**: `x = X₀ / cosh σt`, `y = w tanh σt`, `z = Z₀ / cosh σt` is a motion of the top. It comes from the spin `−w` and goes to the spin `+w` about the same axis (`flip_ends`).
* **`flip_is_boost`**: on the curve of the steady spin, the split node `y² = x² (x + s²)`, the tree's multiplicative coordinate `u = (t − s)/(t + s)` of this path (`RH.FreyCollapse.uOf`) is `−e^{2σt}`: the flip is the
  walk of a boost along `Kˣ`, from `0` to `∞` through `−1`.
* **`middle_unstable`**: as near as one likes to the steady spin about the middle axis there is a motion that is later as near as one likes to the opposite spin.
* **`first_stable`**, `last_stable`: about the other two axes every motion that starts near the steady spin stays near it for all time.

The half period of every other motion is in `HalfPeriod.lean`.

**Triviality check.** All of this is classical mechanics (Euler, Poinsot). What is new is that it is on the tree's node and its coordinate `u`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real

variable {a b c w : ℝ} {x y z : ℝ → ℝ}

/-! ## 1. The path of the flip -/

/-- The growth rate about the middle axis. -/
def sig (a b c w : ℝ) : ℝ := √(rate b a c w)

/-- The largest spin about the first axis on the way over. -/
def topX (a b c w : ℝ) : ℝ := w * √(b * (c - b) / (a * (c - a)))

/-- The largest spin about the last axis on the way over. -/
def topZ (a b c w : ℝ) : ℝ := w * √(b * (b - a) / (c * (c - a)))

theorem sig_pos (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) : 0 < sig a b c w := Real.sqrt_pos.2 (rate_signs ha hab hbc hw.ne').2.1

theorem sig_sq (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) : sig a b c w ^ 2 = rate b a c w := Real.sq_sqrt (rate_signs ha hab hbc hw.ne').2.1.le

/-- The three relations between the rate and the two largest spins. -/
theorem relations (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) :
    0 < topX a b c w ∧ 0 < topZ a b c w ∧ sig a b c w * topX a b c w = (c - b) / a * w * topZ a b c w ∧ sig a b c w * topZ a b c w = (b - a) / c * w * topX a b c w ∧
      sig a b c w * w = (c - a) / b * (topZ a b c w * topX a b c w) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have hs := sig_pos ha hab hbc hw
  have hs2 := sig_sq ha hab hbc hw
  have hr : rate b a c w = (b - a) * (c - b) * w ^ 2 / (a * c) := by unfold rate; ring
  rw [hr] at hs2
  have hX : 0 < topX a b c w := by unfold topX; positivity
  have hZ : 0 < topZ a b c w := by unfold topZ; positivity
  have hX2 : topX a b c w ^ 2 = w ^ 2 * (b * (c - b) / (a * (c - a))) := by rw [topX, mul_pow, Real.sq_sqrt (by positivity)]
  have hZ2 : topZ a b c w ^ 2 = w ^ 2 * (b * (b - a) / (c * (c - a))) := by rw [topZ, mul_pow, Real.sq_sqrt (by positivity)]
  have key : ∀ {p q : ℝ}, 0 < p → 0 < q → p ^ 2 = q ^ 2 → p = q := fun hp hq h => (pow_left_inj₀ hp.le hq.le two_ne_zero).1 h
  refine ⟨hX, hZ, key (by positivity) (by positivity) ?_, key (by positivity) (by positivity) ?_, key (by positivity) (by positivity) ?_⟩
  · rw [mul_pow, mul_pow, mul_pow, hs2, hX2, hZ2]; field_simp
  · rw [mul_pow, mul_pow, mul_pow, hs2, hX2, hZ2]; field_simp
  · rw [mul_pow, mul_pow, mul_pow, hs2, hX2, hZ2]; field_simp

theorem hasDerivAt_tanh' (k t : ℝ) : HasDerivAt (fun t => tanh (k * t)) (k * (1 / cosh (k * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t => k * t) k t := by simpa using (hasDerivAt_id t).const_mul k
  have hc := (cosh_pos (k * t)).ne'
  have e : (fun t => tanh (k * t)) = fun t => sinh (k * t) / cosh (k * t) := by funext t; rw [tanh_eq_sinh_div_cosh]
  rw [e]
  refine (h1.sinh.fun_div h1.cosh hc).congr_deriv ?_
  have := cosh_sq (k * t)
  field_simp
  linear_combination k * this

theorem hasDerivAt_sech (k t : ℝ) : HasDerivAt (fun t => 1 / cosh (k * t)) (-(k * (tanh (k * t) * (1 / cosh (k * t))))) t := by
  have h1 : HasDerivAt (fun t => k * t) k t := by simpa using (hasDerivAt_id t).const_mul k
  have hc := (cosh_pos (k * t)).ne'
  have e : (fun t => 1 / cosh (k * t)) = fun t => (cosh (k * t))⁻¹ := by funext t; rw [one_div]
  rw [e]
  refine (h1.cosh.fun_inv hc).congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  field_simp

/-- **The path of the flip is a motion of the top.** -/
theorem flip_path (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) :
    Motion a b c (fun t => topX a b c w * (1 / cosh (sig a b c w * t))) (fun t => w * tanh (sig a b c w * t)) fun t => topZ a b c w * (1 / cosh (sig a b c w * t)) := by
  obtain ⟨-, -, r1, r2, r3⟩ := relations ha hab hbc hw
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine ((hasDerivAt_sech _ t).const_mul _).congr_deriv ?_
    linear_combination (-(tanh (sig a b c w * t) * (1 / cosh (sig a b c w * t)))) * r1
  · refine ((hasDerivAt_tanh' _ t).const_mul _).congr_deriv ?_
    linear_combination (1 / cosh (sig a b c w * t)) ^ 2 * r3
  · refine ((hasDerivAt_sech _ t).const_mul _).congr_deriv ?_
    linear_combination (-(tanh (sig a b c w * t) * (1 / cosh (sig a b c w * t)))) * r2

theorem sech_sq (s : ℝ) : (1 / cosh s) ^ 2 = 1 - tanh s ^ 2 := by
  have := cosh_sq s
  have hc := (cosh_pos s).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -this

theorem sech_tendsto {l : Filter ℝ} {f : ℝ → ℝ} {e : ℝ} (he : e ^ 2 = 1) (h : Tendsto (fun t => tanh (f t)) l (𝓝 e)) : Tendsto (fun t => 1 / cosh (f t)) l (𝓝 0) := by
  have h1 : Tendsto (fun t => (1 / cosh (f t)) ^ 2) l (𝓝 0) := by
    simp only [sech_sq]
    simpa [he] using (h.pow 2).const_sub 1
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun t => Real.sqrt_sq (by have := cosh_pos (f t); positivity)

/-- **It comes from the spin `−w` about the middle axis and goes to the spin `+w`.** -/
theorem flip_ends (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) :
    Tendsto (fun t => (topX a b c w * (1 / cosh (sig a b c w * t)), w * tanh (sig a b c w * t), topZ a b c w * (1 / cosh (sig a b c w * t)))) atBot (𝓝 (0, -w, 0)) ∧
      Tendsto (fun t => (topX a b c w * (1 / cosh (sig a b c w * t)), w * tanh (sig a b c w * t), topZ a b c w * (1 / cosh (sig a b c w * t)))) atTop (𝓝 (0, w, 0)) := by
  have hs := sig_pos ha hab hbc hw
  have h1 : Tendsto (fun t => tanh (sig a b c w * t)) atBot (𝓝 (-1)) := RH.GravityLaw.BianchiTwo.tendsto_tanh_atBot'.comp (tendsto_id.const_mul_atBot hs)
  have h2 : Tendsto (fun t => tanh (sig a b c w * t)) atTop (𝓝 1) := RH.GravityLaw.BianchiTwo.tendsto_tanh_atTop'.comp (tendsto_id.const_mul_atTop hs)
  have s1 := sech_tendsto (by norm_num) h1
  have s2 := sech_tendsto (by norm_num) h2
  constructor
  · simpa using (s1.const_mul (topX a b c w)).prodMk_nhds ((h1.const_mul w).prodMk_nhds (s1.const_mul (topZ a b c w)))
  · simpa using (s2.const_mul (topX a b c w)).prodMk_nhds ((h2.const_mul w).prodMk_nhds (s2.const_mul (topZ a b c w)))

/-! ## 2. The flip is a boost on the split node -/

/-- The slope of the two tangents at the node of the middle axis: the growth rate, in the curve's units. -/
def slopeS (a b c w : ℝ) : ℝ := a * b ^ 2 * c * w ^ 2 * sig a b c w

/-- **The flip is the walk of a boost**: on the node `y² = x² (x + s²)` of the steady spin the path of the flip is a smooth point at every time, and its multiplicative coordinate is `−e^{2σt}`. -/
theorem flip_is_boost (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) (t : ℝ) :
    let X := topX a b c w * (1 / cosh (sig a b c w * t))
    let Y := w * tanh (sig a b c w * t)
    let Z := topZ a b c w * (1 / cosh (sig a b c w * t))
    ∃ h : (RH.FreyCollapse.nodal (slopeS a b c w ^ 2)).toAffine.Nonsingular (ptX a b c X Y Z - legA a b c X Y Z) (ptY a b c X Y Z),
      RH.FreyCollapse.uOf (slopeS a b c w) (.some _ _ h) = -exp (2 * (sig a b c w * t)) := by
  intro X Y Z
  obtain ⟨hX, hZ, r1, r2, r3⟩ := relations ha hab hbc hw
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have hs := sig_pos ha hab hbc hw
  have hs2 := sig_sq ha hab hbc hw
  set σ := sig a b c w with hσ
  set S := 1 / cosh (σ * t) with hS
  set T := tanh (σ * t) with hT
  have hS0 : 0 < S := by have := cosh_pos (σ * t); positivity
  have hST : S ^ 2 = 1 - T ^ 2 := sech_sq _
  have hX2 : topX a b c w ^ 2 = w ^ 2 * (b * (c - b) / (a * (c - a))) := by rw [topX, mul_pow, Real.sq_sqrt (by positivity)]
  have hZ2 : topZ a b c w ^ 2 = w ^ 2 * (b * (b - a) / (c * (c - a))) := by rw [topZ, mul_pow, Real.sq_sqrt (by positivity)]
  have hen : en a b c X Y Z = b * w ^ 2 := by
    show a * (topX a b c w * S) ^ 2 + b * (w * T) ^ 2 + c * (topZ a b c w * S) ^ 2 = _
    rw [mul_pow, mul_pow, mul_pow, hX2, hZ2, hST]
    field_simp
    ring
  have hrate : rate b a c w = (b - a) * (c - b) * w ^ 2 / (a * c) := by unfold rate; ring
  have eS2 : slopeS a b c w ^ 2 = a * b ^ 4 * c * w ^ 6 * (b - a) * (c - b) := by
    rw [slopeS, mul_pow, ← hσ, hs2, hrate]; field_simp
  have eX : ptX a b c X Y Z - legA a b c X Y Z = -(slopeS a b c w ^ 2 * S ^ 2) := by
    rw [ptX_sub_A, hen, eS2]
    show -(a * b * c * (b * w ^ 2) ^ 2 * (a * (b - a) * (c - a)) * (topX a b c w * S) ^ 2) = _
    rw [show (topX a b c w * S) ^ 2 = topX a b c w ^ 2 * S ^ 2 from mul_pow _ _ _, hX2]
    field_simp
  have hsl : 0 < slopeS a b c w := by unfold slopeS; positivity
  have eY : ptY a b c X Y Z = slopeS a b c w * T * (slopeS a b c w ^ 2 * S ^ 2) := by
    rw [ptY, hen, eS2, slopeS, ← hσ]
    show (a * b * c) ^ 2 * (b * w ^ 2) ^ 3 * ((b - a) * (c - b) * (c - a)) * (topX a b c w * S * (w * T) * (topZ a b c w * S)) = _
    have r3' : (c - a) * (topZ a b c w * topX a b c w) = σ * w * b := by rw [r3]; field_simp
    linear_combination ((a * b * c) ^ 2 * (b * w ^ 2) ^ 3 * ((b - a) * (c - b)) * S ^ 2 * w * T) * r3'
  have hne : ptX a b c X Y Z - legA a b c X Y Z ≠ 0 := by rw [eX]; exact neg_ne_zero.2 (by positivity)
  have hK : ringChar ℝ ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  have hns : (RH.FreyCollapse.nodal (slopeS a b c w ^ 2)).toAffine.Nonsingular (ptX a b c X Y Z - legA a b c X Y Z) (ptY a b c X Y Z) := by
    refine (RH.FreyCollapse.nodal_nonsingular_iff hK (by positivity)).2 ⟨?_, hne⟩
    rw [eX, eY]
    linear_combination (slopeS a b c w ^ 6 * S ^ 4) * hST
  refine ⟨hns, ?_⟩
  show (ptY a b c X Y Z / (ptX a b c X Y Z - legA a b c X Y Z) - slopeS a b c w) / (ptY a b c X Y Z / (ptX a b c X Y Z - legA a b c X Y Z) + slopeS a b c w) = _
  have et : ptY a b c X Y Z / (ptX a b c X Y Z - legA a b c X Y Z) = -(slopeS a b c w * T) := by rw [eX, eY]; field_simp
  have hT1 : T < 1 := by nlinarith [sq_nonneg (T - 1)]
  have h1T : 1 - T ≠ 0 := by linarith
  rw [et, show -(slopeS a b c w * T) - slopeS a b c w = -(slopeS a b c w * (1 + T)) by ring, show -(slopeS a b c w * T) + slopeS a b c w = slopeS a b c w * (1 - T) by ring,
    neg_div, mul_div_mul_left _ _ hsl.ne', neg_inj, div_eq_iff h1T, hT, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, show 2 * (σ * t) = σ * t + σ * t by ring, exp_add]
  have he := exp_pos (σ * t)
  have he' : exp (-(σ * t)) = (exp (σ * t))⁻¹ := exp_neg _
  rw [he']
  field_simp
  ring

/-! ## 3. Which axes are stable -/

/-- **The racket flips.** For `0 < a < b < c`, as near as one likes to the steady spin `w` about the middle axis there is a motion that is later as near as one likes to the opposite spin. -/
theorem middle_unstable (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y z : ℝ → ℝ, Motion a b c x y z ∧ dist (x 0, y 0, z 0) (0, w, 0) < δ ∧ ∃ T > 0, ∀ t ≥ T, dist (x t, y t, z t) (0, -w, 0) < δ := by
  obtain ⟨h1, h2⟩ := flip_ends ha hab hbc hw
  obtain ⟨s, hs⟩ := (h1.eventually (Metric.ball_mem_nhds _ hδ)).exists
  obtain ⟨r, hr⟩ := eventually_atTop.1 (h2.eventually (Metric.ball_mem_nhds _ hδ))
  have hm := (((flip_path ha hab hbc hw).half_turn).later s)
  refine ⟨_, _, _, hm, ?_, max 1 (r - s), by positivity, fun t ht => ?_⟩
  · have := hs
    simp only [Prod.dist_eq, Real.dist_eq, zero_add] at this ⊢
    simpa [abs_sub_comm, neg_add_eq_sub, ← sub_eq_add_neg, abs_neg, add_comm] using this
  · have := hr (t + s) (by linarith [le_trans (le_max_right 1 (r - s)) ht])
    simp only [Prod.dist_eq, Real.dist_eq] at this ⊢
    simpa [abs_sub_comm, neg_add_eq_sub, ← sub_eq_add_neg, abs_neg, add_comm] using this

/-- **A spin about an end axis is stable**: if the other two moments are on the same side of `a`, every motion that starts near the steady spin about that axis stays near it for all time. -/
theorem first_stable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y z : ℝ → ℝ, Motion a b c x y z → dist (x 0, y 0, z 0) (w, 0, 0) < δ → ∀ t, dist (x t, y t, z t) (w, 0, 0) < ε := by
  -- the size of the wobble
  set P := (a - b) * (a - c) with hP
  have hPb : 0 < b * (a - b) ^ 2 := by have : a - b ≠ 0 := fun h => by rw [hP, h] at hside; simp at hside
                                       positivity
  have hPc : 0 < c * (a - c) ^ 2 := by have : a - c ≠ 0 := fun h => by rw [hP, h] at hside; simp at hside
                                       positivity
  let V : ℝ × ℝ × ℝ → ℝ := fun v => ((a - b) + (a - c)) * off a b c v.1 v.2.1 v.2.2 a
  let E : ℝ × ℝ × ℝ → ℝ := fun v => en a b c v.1 v.2.1 v.2.2
  have hV : ∀ v, V v = b * ((a - b) ^ 2 + P) * v.2.1 ^ 2 + c * ((a - c) ^ 2 + P) * v.2.2 ^ 2 := fun v => by simp only [V, off, en, mo, hP]; ring
  have cV : Continuous V := by simp only [V, off, en, mo]; fun_prop
  have cE : Continuous E := by simp only [E, en]; fun_prop
  have V0 : V (w, 0, 0) = 0 := by rw [hV]; simp
  have E0 : E (w, 0, 0) = a * w ^ 2 := by simp [E, en]
  -- how small the wobble has to be
  have small : ∀ k g : ℝ, 0 < g → ∀ᶠ η in 𝓝[>] (0 : ℝ), k * η < g := fun k g hg => by
    have : Tendsto (fun η : ℝ => k * η) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul k
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hg
  set M := (1 + b / (b * (a - b) ^ 2) + c / (c * (a - c) ^ 2)) / a with hM
  obtain ⟨η, ⟨⟨h1, h2⟩, h3, h4⟩, hη⟩ := (((small (1 / (b * (a - b) ^ 2)) (ε ^ 2) (by positivity)).and (small (1 / (c * (a - c) ^ 2)) (ε ^ 2) (by positivity))).and
    ((small M (w ^ 2) (by positivity)).and (small M (ε * w) (by positivity))) |>.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((cV.continuousAt.eventually_lt_const (V0.trans_lt hη)).and
    ((cE.continuousAt.eventually_lt_const (show E (w, 0, 0) < a * w ^ 2 + η by rw [E0]; linarith)).and (cE.continuousAt.eventually_const_lt (show a * w ^ 2 - η < E (w, 0, 0) by rw [E0]; linarith))))
  refine ⟨min δ w, lt_min hδ hw, fun x y z hm h0 t => ?_⟩
  obtain ⟨v1, v2, v3⟩ := h (lt_of_lt_of_le h0 (min_le_left _ _))
  -- the bounds at every time
  have bd : ∀ t, y t ^ 2 < ε ^ 2 ∧ z t ^ 2 < ε ^ 2 ∧ |x t ^ 2 - w ^ 2| < w ^ 2 ∧ |x t ^ 2 - w ^ 2| < ε * w := fun t => by
    have eE : E (x t, y t, z t) = E (x 0, y 0, z 0) := hm.en_const ha.ne' hb.ne' hc.ne' t 0
    have eV : V (x t, y t, z t) = V (x 0, y 0, z 0) := by
      simp only [V, off, hm.en_const ha.ne' hb.ne' hc.ne' t 0, hm.mo_const ha.ne' hb.ne' hc.ne' t 0]
    rw [← eV, hV] at v1
    rw [← eE] at v2 v3
    simp only [E, en] at v1 v2 v3
    have q1 : 0 ≤ b * P * y t ^ 2 := by positivity
    have q2 : 0 ≤ c * P * z t ^ 2 := by positivity
    have q3 : 0 ≤ b * (a - b) ^ 2 * y t ^ 2 := by positivity
    have q4 : 0 ≤ c * (a - c) ^ 2 * z t ^ 2 := by positivity
    have v1' : b * (a - b) ^ 2 * y t ^ 2 + b * P * y t ^ 2 + (c * (a - c) ^ 2 * z t ^ 2 + c * P * z t ^ 2) < η := lt_of_eq_of_lt (by ring) v1
    have y0 : y t ^ 2 * (b * (a - b) ^ 2) < η := lt_of_eq_of_lt (mul_comm _ _) (by linarith)
    have z0 : z t ^ 2 * (c * (a - c) ^ 2) < η := lt_of_eq_of_lt (mul_comm _ _) (by linarith)
    have y1 : y t ^ 2 < 1 / (b * (a - b) ^ 2) * η := by rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hPb]; exact y0
    have z1 : z t ^ 2 < 1 / (c * (a - c) ^ 2) * η := by rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hPc]; exact z0
    have y2 : b * y t ^ 2 < b / (b * (a - b) ^ 2) * η := (mul_lt_mul_of_pos_left y1 hb).trans_eq (by ring)
    have z2 : c * z t ^ 2 < c / (c * (a - c) ^ 2) * η := (mul_lt_mul_of_pos_left z1 hc).trans_eq (by ring)
    have y3 : 0 ≤ b * y t ^ 2 := by positivity
    have z3 : 0 ≤ c * z t ^ 2 := by positivity
    have hMη : a * (M * η) = η + b / (b * (a - b) ^ 2) * η + c / (c * (a - c) ^ 2) * η := by rw [hM]; field_simp
    have xx : |x t ^ 2 - w ^ 2| < M * η := by
      rw [abs_lt]
      constructor <;> refine lt_of_mul_lt_mul_left ?_ ha.le
      · rw [mul_neg, hMη, mul_sub]; linarith
      · rw [hMη, mul_sub]; linarith
    exact ⟨y1.trans h1, z1.trans h2, xx.trans h3, xx.trans h4⟩
  have xc : Continuous x := continuous_iff_continuousAt.2 fun t => (hm.first t).continuousAt
  have x0 : 0 < x 0 := by
    have : dist (x 0) w < w := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h0 (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at this; linarith
  have xne : ∀ t, x t ≠ 0 := fun t h => by have := (bd t).2.2.1; rw [h] at this; simp [abs_of_pos (pow_pos hw 2)] at this
  have xpos : 0 < x t := by
    by_contra hneg
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := 0) (f := x) xc.continuousOn (show (0 : ℝ) ∈ Set.uIcc (x t) (x 0) from Set.mem_uIcc.2 (Or.inl ⟨not_lt.1 hneg, x0.le⟩))
    exact xne s hs
  obtain ⟨b1, b2, -, b4⟩ := bd t
  have ax : |x t - w| < ε := by
    have e : |x t ^ 2 - w ^ 2| = |x t - w| * (x t + w) := by rw [show x t ^ 2 - w ^ 2 = (x t - w) * (x t + w) by ring, abs_mul, abs_of_pos (by positivity : 0 < x t + w)]
    rw [e] at b4
    have : |x t - w| * w ≤ |x t - w| * (x t + w) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact lt_of_mul_lt_mul_right (this.trans_lt b4) hw.le
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq, sub_zero, sup_lt_iff]
  exact ⟨ax, abs_lt_of_sq_lt_sq b1 hε.le, abs_lt_of_sq_lt_sq b2 hε.le⟩

/-- **Both end axes of `0 < a < b < c` are stable.** -/
theorem ends_stable (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    (∃ δ > 0, ∀ x y z : ℝ → ℝ, Motion a b c x y z → dist (x 0, y 0, z 0) (w, 0, 0) < δ → ∀ t, dist (x t, y t, z t) (w, 0, 0) < ε) ∧
      ∃ δ > 0, ∀ x y z : ℝ → ℝ, Motion a b c x y z → dist (z 0, x 0, y 0) (w, 0, 0) < δ → ∀ t, dist (z t, x t, y t) (w, 0, 0) < ε := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  refine ⟨first_stable ha hb hc (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hw hε, ?_⟩
  obtain ⟨δ, hδ, h⟩ := first_stable hc ha hb (mul_pos (by linarith) (by linarith)) hw hε
  exact ⟨δ, hδ, fun x y z hm h0 t => h z x y hm.cycle.cycle h0 t⟩

end RH.SpinningTop
