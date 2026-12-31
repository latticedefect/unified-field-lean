import Vendor.Whole.Dec31.SpinningTop.RationalSpins
import Vendor.Whole.Dec31.SpinningTop.HalfPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The motion passes through the rational spins of its level

Tom, 2026-12-31: "you should use both and connect it to the lean we have on the physics", "Yes, do that" (prove that the motion itself passes through the rational partners).

* **`Motion.angle`**: while the spin about an end axis stays above `m > 0`, the other two spins are an elliptic rotation of their start by an angle `θ(t)` that starts at `0` and grows at least like `ν m t`: `y = y₀ cos θ + p z₀ sin θ`,
  `z = z₀ cos θ − (1/p) y₀ sin θ` (from the two quantities kept in `HalfPeriod.lean`'s `turn_pos`).
* `ellipse_reach`: such a rotation reaches every point of its ellipse `Y² + p² Z² = y₀² + p² z₀²`.
* **`motion_reaches`**: let `0 < a < b < c` and let a motion be off the level of the middle axis. Then it passes through every spin of its energy and angular momentum, or through one of that spin's two half-turns
  `(−P, −Q, R)`, `(−P, Q, −R)`. The level is two loops, the motion's and its half-turn's.
* **`motion_meets_partners`**: a motion through a rational spin whose point has infinite order passes through infinitely many rational spins (`RationalSpins.lean`). **`top_123_motion`**: so does every motion of the body with moments
  `1, 2, 3` started at `(1, 8, 2)`.

**What it teaches.** The coset of `2E(ℚ)` is not only on the level: it is on the body's own path. Along one motion the body comes back again and again to rational states, infinitely many of them, and they are the odd multiples of where it began.

**Triviality check.** That a free top runs round its whole polhode is classical. The joins are new: the rotation angle of `HalfPeriod.lean` to the coset of `RationalSpins.lean`.

**Not here.** At which times the rational states come, and whether those times have a pattern.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real

/-! ## 1. The rotation reaches its whole ellipse -/

/-- **An elliptic rotation by an unbounded angle reaches every point of its ellipse.** -/
theorem ellipse_reach {θ : ℝ → ℝ} {y₀ z₀ p Y Z κ : ℝ} (hp : 0 < p) (cθ : Continuous θ) (θ0 : θ 0 = 0) (hκ : 0 < κ)
    (grow : ∀ t, 0 ≤ t → κ * t ≤ θ t) (hYZ : Y ^ 2 + p ^ 2 * Z ^ 2 = y₀ ^ 2 + p ^ 2 * z₀ ^ 2) :
    ∃ t, Y = y₀ * cos (θ t) + p * z₀ * sin (θ t) ∧ Z = z₀ * cos (θ t) - 1 / p * y₀ * sin (θ t) := by
  set s := √p with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs : s ^ 2 = p := Real.sq_sqrt hp.le
  set w₀ : ℂ := ⟨y₀ / s, z₀ * s⟩
  set w₁ : ℂ := ⟨Y / s, Z * s⟩
  have hn : ‖w₁‖ = ‖w₀‖ := by
    have e : ‖w₁‖ ^ 2 = ‖w₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
      rw [← hs] at hYZ
      field_simp
      linear_combination hYZ
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e
  set ρ := ‖w₀‖
  set α₀ := Complex.arg w₀
  set α₁ := Complex.arg w₁
  have c1 : ρ * cos α₀ = y₀ / s := Complex.norm_mul_cos_arg w₀
  have s1 : ρ * sin α₀ = z₀ * s := Complex.norm_mul_sin_arg w₀
  have c2 : ρ * cos α₁ = Y / s := by rw [← hn]; exact Complex.norm_mul_cos_arg w₁
  have s2 : ρ * sin α₁ = Z * s := by rw [← hn]; exact Complex.norm_mul_sin_arg w₁
  set φ := α₀ - α₁ + 2 * π with hφ
  have hφ0 : 0 ≤ φ := by have := Complex.arg_le_pi w₁; have := Complex.neg_pi_lt_arg w₀; linarith
  have hL : 0 ≤ φ / κ := div_nonneg hφ0 hκ.le
  obtain ⟨t, -, et⟩ := intermediate_value_Icc hL cθ.continuousOn (show φ ∈ Set.Icc (θ 0) (θ (φ / κ)) from
    ⟨by rw [θ0]; exact hφ0, by have := grow _ hL; rwa [mul_div_cancel₀ _ hκ.ne'] at this⟩)
  have cφ : cos φ = cos α₀ * cos α₁ + sin α₀ * sin α₁ := by rw [hφ, cos_add_two_pi, cos_sub]
  have sφ : sin φ = sin α₀ * cos α₁ - cos α₀ * sin α₁ := by rw [hφ, sin_add_two_pi, sin_sub]
  have hcs := sin_sq_add_cos_sq α₀
  have e2 : y₀ = s * (ρ * cos α₀) := by rw [c1]; field_simp
  have e1 : p * z₀ = s * (ρ * sin α₀) := by rw [s1, ← hs]; ring
  have e3 : Y = s * (ρ * cos α₁) := by rw [c2]; field_simp
  refine ⟨t, ?_, ?_⟩
  · rw [et, cφ, sφ]
    linear_combination e3 - (cos α₀ * cos α₁ + sin α₀ * sin α₁) * e2 - (sin α₀ * cos α₁ - cos α₀ * sin α₁) * e1 - s * ρ * cos α₁ * hcs
  · rw [et, cφ, sφ]
    have f1 : s * (1 / p * y₀) = ρ * cos α₀ := by rw [c1, ← hs]; field_simp
    have f2 : s * z₀ = ρ * sin α₀ := by rw [s1]; ring
    have f3 : s * Z = ρ * sin α₁ := by rw [s2]; ring
    refine mul_left_cancel₀ hs0.ne' ?_
    linear_combination f3 - (cos α₀ * cos α₁ + sin α₀ * sin α₁) * f2 + (sin α₀ * cos α₁ - cos α₀ * sin α₁) * f1 - ρ * sin α₁ * hcs

/-! ## 2. The angle of the motion -/

variable {a b c : ℝ} {x y z : ℝ → ℝ}

namespace Motion

/-- **The angle**: while `x ≥ m > 0`, `(y, z)` is an elliptic rotation of `(y 0, z 0)` by an angle that grows at least like `ν m t`. -/
theorem angle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (h : Motion a b c x y z) {m : ℝ} (hm : 0 < m) (hx : ∀ t, m ≤ x t) :
    ∃ ν > 0, ν ^ 2 = (a - b) * (a - c) / (b * c) ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ (∀ t, 0 ≤ t → ν * m * t ≤ θ t) ∧
      ∀ t, y t = y 0 * cos (θ t) + (c - a) / b / ν * z 0 * sin (θ t) ∧ z t = z 0 * cos (θ t) + (a - b) / c / ν * y 0 * sin (θ t) := by
  obtain ⟨cx, cy, cz⟩ := h.cont
  set ν := √((a - b) * (a - c) / (b * c)) with hν
  have ν0 : 0 < ν := Real.sqrt_pos.2 (by positivity)
  have ν2 : ν ^ 2 = (a - b) * (a - c) / (b * c) := Real.sq_sqrt (by positivity)
  have hk : (c - a) / b * ((a - b) / c) = -ν ^ 2 := by rw [ν2]; field_simp; ring
  set k₁ := (c - a) / b with hk₁
  set k₂ := (a - b) / c with hk₂
  let θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ν * x s
  have dθ : ∀ t, HasDerivAt θ (ν * x t) t := fun t => ((continuous_const.mul cx).integral_hasStrictDerivAt 0 t).hasDerivAt
  have θ0 : θ 0 = 0 := intervalIntegral.integral_same
  have dU : ∀ t, HasDerivAt (fun t => y t * cos (θ t) - k₁ / ν * (z t * sin (θ t))) 0 t := fun t => by
    refine (((h.second t).fun_mul (dθ t).cos).fun_sub (((h.third t).fun_mul (dθ t).sin).const_mul (k₁ / ν))).congr_deriv ?_
    have : k₁ / ν * k₂ = -ν := by rw [div_mul_eq_mul_div, hk]; field_simp
    linear_combination (-(x t * y t * sin (θ t))) * this + (-(z t * cos (θ t) * x t)) * (div_mul_cancel₀ k₁ ν0.ne')
  have dW : ∀ t, HasDerivAt (fun t => z t * cos (θ t) - k₂ / ν * (y t * sin (θ t))) 0 t := fun t => by
    refine (((h.third t).fun_mul (dθ t).cos).fun_sub (((h.second t).fun_mul (dθ t).sin).const_mul (k₂ / ν))).congr_deriv ?_
    have : k₂ / ν * k₁ = -ν := by rw [div_mul_eq_mul_div, mul_comm k₂, hk]; field_simp
    linear_combination (-(x t * z t * sin (θ t))) * this + (-(y t * cos (θ t) * x t)) * (div_mul_cancel₀ k₂ ν0.ne')
  have grow : ∀ t, 0 ≤ t → ν * m * t ≤ θ t := fun t ht => by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht ((continuous_const (y := ν * m)).intervalIntegrable 0 t) ((continuous_const.mul cx).intervalIntegrable 0 t)
      (fun s _ => mul_le_mul_of_nonneg_left (hx s) ν0.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at this
    exact this
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (dθ t).continuousAt
  have hpq : k₁ / ν * (k₂ / ν) = -1 := by rw [div_mul_div_comm, ← sq, hk]; field_simp
  refine ⟨ν, ν0, ν2, θ, cθ, θ0, grow, fun t => ?_⟩
  have hU := is_const_of_deriv_eq_zero (fun t => (dU t).differentiableAt) (fun t => (dU t).deriv) t 0
  have hW := is_const_of_deriv_eq_zero (fun t => (dW t).differentiableAt) (fun t => (dW t).deriv) t 0
  simp only [θ0, cos_zero, sin_zero, mul_one, mul_zero, sub_zero] at hU hW
  have hcs := sin_sq_add_cos_sq (θ t)
  refine ⟨?_, ?_⟩
  · linear_combination cos (θ t) * hU + k₁ / ν * sin (θ t) * hW + y t * sin (θ t) ^ 2 * hpq - y t * hcs
  · linear_combination cos (θ t) * hW + k₂ / ν * sin (θ t) * hU + z t * sin (θ t) ^ 2 * hpq - z t * hcs

/-- **While `x ≥ m > 0` the motion reaches every spin of its level with `P > 0`.** -/
theorem reach (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (h : Motion a b c x y z) {m : ℝ} (hm : 0 < m) (hx : ∀ t, m ≤ x t)
    {P Q R : ℝ} (hP : 0 < P) (he : en a b c P Q R = en a b c (x 0) (y 0) (z 0)) (hmo : mo a b c P Q R = mo a b c (x 0) (y 0) (z 0)) :
    ∃ t, x t = P ∧ y t = Q ∧ z t = R := by
  obtain ⟨ν, ν0, ν2, θ, cθ, θ0, grow, hyz⟩ := h.angle ha hb hc hside hm hx
  set p := (c - a) / b / ν with hpd
  set q := (a - b) / c / ν with hqd
  have hac : a - c ≠ 0 := fun e => by rw [e, mul_zero] at hside; exact lt_irrefl _ hside
  have hab : a - b ≠ 0 := fun e => by rw [e, zero_mul] at hside; exact lt_irrefl _ hside
  have hν2' : b * c * ν ^ 2 = (a - b) * (a - c) := by rw [ν2]; field_simp
  have hpq : p * q = -1 := by
    have k : p * q * (b * c * ν ^ 2) = (c - a) * (a - b) := by rw [hpd, hqd]; field_simp; try ring
    rw [hν2'] at k
    have k2 : (p * q + 1) * ((a - b) * (a - c)) = 0 := by linear_combination k
    linarith [(mul_eq_zero.1 k2).resolve_right (mul_ne_zero hab hac)]
  have hp0 : p ≠ 0 := fun e => by rw [e, zero_mul] at hpq; norm_num at hpq
  have hq : q = -1 / p := (eq_div_iff hp0).2 (by rw [mul_comm]; exact hpq)
  have hp2 : p ^ 2 * (b * (a - b)) = c * (a - c) := by
    have k1 : p ^ 2 * (b * c * ν ^ 2) = (c - a) ^ 2 * c / b := by rw [hpd]; field_simp; try ring
    rw [hν2'] at k1
    have k3 : (p ^ 2 * (b * (a - b)) - c * (a - c)) * (b * (a - c)) = 0 := by
      field_simp at k1; linear_combination b * k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 k3).resolve_right (mul_ne_zero hb.ne' hac))
  -- the invariant of the ellipse
  have hoff : b * (a - b) * Q ^ 2 + c * (a - c) * R ^ 2 = b * (a - b) * y 0 ^ 2 + c * (a - c) * z 0 ^ 2 := by
    have := congrArg (fun E => a * E) he
    simp only [en] at this; simp only [mo] at hmo
    linear_combination this - hmo
  have hYZ : Q ^ 2 + p ^ 2 * R ^ 2 = y 0 ^ 2 + p ^ 2 * z 0 ^ 2 := by
    have hba : b * (a - b) ≠ 0 := mul_ne_zero hb.ne' hab
    refine mul_right_cancel₀ hba ?_
    linear_combination hoff + (R ^ 2 - z 0 ^ 2) * hp2
  have hκ : 0 < ν * m := mul_pos ν0 hm
  obtain ⟨t, eQ, eR⟩ : ∃ t, Q = y 0 * cos (θ t) + p * z 0 * sin (θ t) ∧ R = z 0 * cos (θ t) + q * y 0 * sin (θ t) := by
    rcases lt_or_gt_of_ne hp0 with hn | hpos
    · have hq0 : 0 < q := by rw [hq]; exact div_pos_of_neg_of_neg (by norm_num) hn
      have hYZ' : R ^ 2 + q ^ 2 * Q ^ 2 = z 0 ^ 2 + q ^ 2 * y 0 ^ 2 := by
        have : (p * q) ^ 2 = 1 := by rw [hpq]; norm_num
        linear_combination q ^ 2 * hYZ - (R ^ 2 - z 0 ^ 2) * this
      obtain ⟨t, e1, e2⟩ := ellipse_reach hq0 cθ θ0 hκ grow hYZ'
      refine ⟨t, ?_, e1⟩
      rw [e2]; have : -(1 / q) = p := by rw [(eq_div_iff hq0.ne').2 hpq]; ring
      linear_combination z 0 * sin (θ t) * this
    · obtain ⟨t, e1, e2⟩ := ellipse_reach hpos cθ θ0 hκ grow hYZ
      exact ⟨t, e1, by rw [e2, hq]; ring⟩
  obtain ⟨hy, hz⟩ := hyz t
  have hy' : y t = Q := by rw [hy, eQ]
  have hz' : z t = R := by rw [hz, eR]
  refine ⟨t, ?_, hy', hz'⟩
  have e := h.en_const ha.ne' hb.ne' hc.ne' t 0
  rw [← he, en, en, hy', hz'] at e
  have e2 : x t ^ 2 = P ^ 2 := mul_left_cancel₀ ha.ne' (by linear_combination e)
  exact (pow_left_inj₀ (hm.le.trans (hx t)) hP.le two_ne_zero).1 e2

/-- **While `x² ≥ m > 0` the motion reaches every spin of its level or its half-turn about the last axis.** -/
theorem reach_end (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (h : Motion a b c x y z) {m : ℝ} (hm : 0 < m)
    (hx : ∀ t, m ≤ x t ^ 2) {P Q R : ℝ} (hP : m ≤ P ^ 2) (he : en a b c P Q R = en a b c (x 0) (y 0) (z 0))
    (hmo : mo a b c P Q R = mo a b c (x 0) (y 0) (z 0)) :
    ∃ t, (x t, y t, z t) = (P, Q, R) ∨ (x t, y t, z t) = (-P, -Q, R) := by
  have big : ∀ t, √m ≤ |x t| := fun t => by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hx t)
  have hm' : 0 < √m := Real.sqrt_pos.2 hm
  have bigP : √m ≤ |P| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hP
  have ne : ∀ t, x t ≠ 0 := fun t e => by have := big t; rw [e, abs_zero] at this; linarith
  have hP0 : P ≠ 0 := fun e => by rw [e, abs_zero] at bigP; linarith
  have same : ∀ s t, x s < 0 → 0 < x t → False := fun s t h1 h2 => by
    obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := s) (b := t) (f := x) h.cont.1.continuousOn (show (0 : ℝ) ∈ Set.uIcc (x s) (x t) from Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
    exact ne r hr
  have sym_en : ∀ p q r : ℝ, en a b c (-p) (-q) r = en a b c p q r := fun p q r => by simp only [en]; ring
  have sym_mo : ∀ p q r : ℝ, mo a b c (-p) (-q) r = mo a b c p q r := fun p q r => by simp only [mo]; ring
  rcases lt_or_gt_of_ne (ne 0) with h0 | h0
  · have neg : ∀ t, x t < 0 := fun t => lt_of_le_of_ne (not_lt.1 fun h1 => same 0 t h0 h1) (ne t)
    have hm2 := h.half_turn_last
    have hx' : ∀ t, √m ≤ -x t := fun t => by have := big t; rwa [abs_of_neg (neg t)] at this
    rcases lt_or_gt_of_ne hP0 with hn | hpos
    · obtain ⟨t, e1, e2, e3⟩ := hm2.reach ha hb hc hside hm' hx' (P := -P) (Q := -Q) (R := R) (by linarith)
        (by rw [sym_en, sym_en, he]) (by rw [sym_mo, sym_mo, hmo])
      exact ⟨t, Or.inl (by simp only [Prod.mk.injEq]; exact ⟨by linarith, by linarith, e3⟩)⟩
    · obtain ⟨t, e1, e2, e3⟩ := hm2.reach ha hb hc hside hm' hx' (P := P) (Q := Q) (R := R) hpos
        (by rw [sym_en, he]) (by rw [sym_mo, hmo])
      exact ⟨t, Or.inr (by simp only [Prod.mk.injEq]; exact ⟨by linarith, by linarith, e3⟩)⟩
  · have pos : ∀ t, 0 < x t := fun t => lt_of_le_of_ne (not_lt.1 fun h1 => same t 0 h1 h0) (ne t).symm
    have hx' : ∀ t, √m ≤ x t := fun t => by have := big t; rwa [abs_of_pos (pos t)] at this
    rcases lt_or_gt_of_ne hP0 with hn | hpos
    · obtain ⟨t, e1, e2, e3⟩ := h.reach ha hb hc hside hm' hx' (P := -P) (Q := -Q) (R := R) (by linarith)
        (by rw [sym_en, he]) (by rw [sym_mo, hmo])
      exact ⟨t, Or.inr (by simp only [Prod.mk.injEq]; exact ⟨e1, e2, e3⟩)⟩
    · obtain ⟨t, e1, e2, e3⟩ := h.reach ha hb hc hside hm' hx' hpos he hmo
      exact ⟨t, Or.inl (by simp only [Prod.mk.injEq]; exact ⟨e1, e2, e3⟩)⟩

end Motion

/-- **The motion passes through every spin of its level, or one of its half-turns.** For `0 < a < b < c` and a motion off the level of the middle axis. -/
theorem motion_reaches (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) (hD : off a b c (x 0) (y 0) (z 0) b ≠ 0)
    {P Q R : ℝ} (he : en a b c P Q R = en a b c (x 0) (y 0) (z 0)) (hmo : mo a b c P Q R = mo a b c (x 0) (y 0) (z 0)) :
    ∃ t, (x t, y t, z t) = (P, Q, R) ∨ (x t, y t, z t) = (-P, -Q, R) ∨ (x t, y t, z t) = (-P, Q, -R) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have e : ∀ t, a * (b - a) * x t ^ 2 - c * (c - b) * z t ^ 2 = off a b c (x 0) (y 0) (z 0) b := fun t => by
    rw [off, ← h.en_const ha.ne' hb.ne' hc.ne' t 0, ← h.mo_const ha.ne' hb.ne' hc.ne' t 0, en, mo]; ring
  have eP : a * (b - a) * P ^ 2 - c * (c - b) * R ^ 2 = off a b c (x 0) (y 0) (z 0) b := by
    rw [off, ← he, ← hmo, en, mo]; ring
  rcases lt_or_gt_of_ne hD with hD | hD
  · -- the spin about the last axis stays away from `0`
    set m := -off a b c (x 0) (y 0) (z 0) b / (c * (c - b)) with hm
    have hm0 : 0 < m := div_pos (neg_pos.2 hD) (by positivity)
    have bound : ∀ {r p : ℝ}, a * (b - a) * p ^ 2 - c * (c - b) * r ^ 2 = off a b c (x 0) (y 0) (z 0) b → m ≤ r ^ 2 := fun {r p} hr => by
      have h4 : 0 ≤ a * (b - a) * p ^ 2 := by positivity
      rw [hm, div_le_iff₀ (by positivity)]; linarith
    obtain ⟨t, k | k⟩ := h.cycle.cycle.reach_end hc ha hb (mul_pos h3 h2) hm0 (fun t => bound (e t)) (bound eP) (P := R) (Q := P) (R := Q)
      (by simp only [en] at he ⊢; linear_combination he) (by simp only [mo] at hmo ⊢; linear_combination hmo)
    · simp only [Prod.mk.injEq] at k
      exact ⟨t, Or.inl (by simp only [Prod.mk.injEq]; exact ⟨k.2.1, k.2.2, k.1⟩)⟩
    · simp only [Prod.mk.injEq] at k
      exact ⟨t, Or.inr (Or.inr (by simp only [Prod.mk.injEq]; exact ⟨k.2.1, k.2.2, k.1⟩))⟩
  · set m := off a b c (x 0) (y 0) (z 0) b / (a * (b - a)) with hm
    have hm0 : 0 < m := by positivity
    have bound : ∀ {r p : ℝ}, a * (b - a) * p ^ 2 - c * (c - b) * r ^ 2 = off a b c (x 0) (y 0) (z 0) b → m ≤ p ^ 2 := fun {r p} hr => by
      have h4 : 0 ≤ c * (c - b) * r ^ 2 := by positivity
      rw [hm, div_le_iff₀ (by positivity)]; linarith
    obtain ⟨t, k | k⟩ := h.reach_end ha hb hc (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hm0 (fun t => bound (e t)) (bound eP) he hmo
    · exact ⟨t, Or.inl k⟩
    · exact ⟨t, Or.inr (Or.inl k)⟩

/-! ## 3. The motion through a rational spin of infinite order -/

/-- **A motion through a rational spin whose point has infinite order passes through infinitely many rational spins.** -/
theorem motion_meets_partners {a b c x y z : ℚ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hF : legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0) (hP : ¬ IsOfFinAddOrder (spinPt hF))
    {X Y Z : ℝ → ℝ} (hm : Motion a b c X Y Z) (h0 : X 0 = x ∧ Y 0 = y ∧ Z 0 = z) :
    Set.Infinite {v : ℚ × ℚ × ℚ | ∃ t, (X t, Y t, Z t) = ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))} := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hS := infinitely_many_spins ha.ne' hb.ne' hc.ne' (sub_ne_zero.2 hab.ne') (sub_ne_zero.2 hbc.ne') (sub_ne_zero.2 (hab.trans hbc).ne')
    hx hy hz hF hP
  have ce : ∀ p q r : ℚ, ((en a b c p q r : ℚ) : ℝ) = en (a : ℝ) b c p q r := fun p q r => by simp only [en]; push_cast; rfl
  have cm : ∀ p q r : ℚ, ((mo a b c p q r : ℚ) : ℝ) = mo (a : ℝ) b c p q r := fun p q r => by simp only [mo]; push_cast; rfl
  obtain ⟨hx0, hy0, hz0⟩ := h0
  have hoff : off (a : ℝ) b c (X 0) (Y 0) (Z 0) b ≠ 0 := by
    rw [hx0, hy0, hz0, off, ← ce, ← cm, ← Rat.cast_mul, ← Rat.cast_sub, Rat.cast_ne_zero]
    intro h0'
    apply hF
    rw [legs_add, off, h0']; ring
  set T := {v : ℚ × ℚ × ℚ | ∃ t, (X t, Y t, Z t) = ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))}
  let f₁ : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun v => (-v.1, -v.2.1, v.2.2)
  let f₂ : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun v => (-v.1, v.2.1, -v.2.2)
  have i₁ : Function.Injective f₁ := fun u v e => by
    simp only [f₁, Prod.mk.injEq, neg_inj] at e; exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  have i₂ : Function.Injective f₂ := fun u v e => by
    simp only [f₂, Prod.mk.injEq, neg_inj] at e; exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  intro hT
  apply hS
  refine ((hT.union (hT.preimage i₁.injOn)).union (hT.preimage i₂.injOn)).subset ?_
  rintro v ⟨ve, vm⟩
  obtain ⟨t, k | k | k⟩ := motion_reaches (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) hm hoff
    (P := v.1) (Q := v.2.1) (R := v.2.2) (by rw [← ce, ve, ce, hx0, hy0, hz0]) (by rw [← cm, vm, cm, hx0, hy0, hz0])
  · exact Or.inl (Or.inl ⟨t, k⟩)
  · exact Or.inl (Or.inr ⟨t, by rw [k]; simp [f₁]⟩)
  · exact Or.inr ⟨t, by rw [k]; simp [f₂]⟩

/-- **The body with moments `1, 2, 3` started at `(1, 8, 2)` passes through infinitely many rational spins.** -/
theorem top_123_motion {X Y Z : ℝ → ℝ} (hm : Motion 1 2 3 X Y Z) (h0 : X 0 = 1 ∧ Y 0 = 8 ∧ Z 0 = 2) :
    Set.Infinite {v : ℚ × ℚ × ℚ | ∃ t, (X t, Y t, Z t) = ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))} := by
  have hF : Free 1 2 3 1 8 2 := by simp only [Free, legA, legB, off, en, mo]; norm_num
  have hv : padicValRat 2 (((1 : ℤ) * 2 * 3 * en 1 2 3 1 8 2 ^ 2 * off 1 2 3 1 8 2 1 * off 1 2 3 1 8 2 3 : ℤ) : ℚ) <
      padicValRat 2 (((2 : ℤ) * 8 ^ 2 : ℤ) : ℚ) := by
    have e1 : ((1 : ℤ) * 2 * 3 * en 1 2 3 1 8 2 ^ 2 * off 1 2 3 1 8 2 1 * off 1 2 3 1 8 2 3 : ℤ) = -(((2 ^ 5 * 73659105 : ℕ) : ℤ)) := by
      simp only [off, en, mo]; norm_num
    have e2 : ((2 : ℤ) * 8 ^ 2 : ℤ) = ((2 ^ 7 * 1 : ℕ) : ℤ) := by norm_num
    rw [e1, e2, Int.cast_neg, padicValRat.neg, val_two_pow_mul (by norm_num), val_two_pow_mul (by norm_num)]
    norm_num
  exact motion_meets_partners (a := ((1 : ℤ) : ℚ)) (b := ((2 : ℤ) : ℚ)) (c := ((3 : ℤ) : ℚ)) (x := ((1 : ℤ) : ℚ)) (y := ((8 : ℤ) : ℚ)) (z := ((2 : ℤ) : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (free_q hF) (two_adic_racket hF (by norm_num) hv)
    (by norm_num; exact hm) (by norm_num; exact h0)

end RH.SpinningTop
