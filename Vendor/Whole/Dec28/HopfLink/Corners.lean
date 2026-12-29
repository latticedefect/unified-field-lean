import Vendor.Whole.Dec28.HopfLink.Homotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The linking number jumps by one when two curves with corners cross

Tom, 2026-12-28: "Prove it for curves with sharp corners".

* `CornerCrossing Γ Δ S t₀ u₀`: two closed curves with corners, any number of them, that move continuously. During `|s| ≤ S` they touch at `s = 0` only, in the one point `Γ 0 t₀ = Δ 0 u₀`, and that point is not itself a corner:
  near it the curves and the motion are of class `C²`. Nothing is asked of the rest of the curves but a finite length.
* `rounded`: the curve near the meeting point, and its average over a short time (`avg`, twice) everywhere else, joined by a smooth cut-off. It is of class `C²` as a whole (`rounded_smooth`), it is the old curve near the
  meeting point (`rounded_same`), and it is close to the old curve everywhere (`rounded_near`).
* So the rounded curves are a `Crossing` with the same speed, and by `link_close` they have the same linking number at every other time.
* **`CornerCrossing.corner_jump`**: after the crossing minus before it is the sign of the speed. **`CornerCrossing.corner_jump_one`**: it is `1` in size.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology
open scoped NNReal

/-! ## 1. Times near the meeting point -/

theorem around (t₀ t : ℝ) : ∃ m : ℤ, |t + m * (2 * Real.pi) - t₀| ≤ Real.pi := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t (t₀ - Real.pi)
  rw [zsmul_eq_mul] at hm
  exact ⟨m, abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩

theorem turns {γ : ℝ → V3} (h : ∀ t, γ (t + 2 * Real.pi) = γ t) (m : ℤ) (t : ℝ) : γ (t + m * (2 * Real.pi)) = γ t := (show Function.Periodic γ (2 * Real.pi) from h).int_mul m t

/-- How far `t` is from `t₀` on the circle: `1 − cos (t − t₀)`. -/
def gap (t₀ t : ℝ) : ℝ := 1 - Real.cos (t - t₀)

theorem gap_smooth (t₀ : ℝ) : ContDiff ℝ 2 (gap t₀) := contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))

theorem gap_self (t₀ : ℝ) : gap t₀ t₀ = 0 := by simp [gap]

theorem gap_turns (t₀ t : ℝ) (m : ℤ) : gap t₀ (t + m * (2 * Real.pi)) = gap t₀ t := by
  rw [gap, gap, show t + m * (2 * Real.pi) - t₀ = (t - t₀) + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

theorem gap_low {t₀ t : ℝ} (h : |t - t₀| ≤ Real.pi) : 2 / Real.pi ^ 2 * (t - t₀) ^ 2 ≤ gap t₀ t := by
  have := Real.cos_le_one_sub_mul_cos_sq h
  rw [gap]; linarith

/-- Two closed curves that touch once keep a distance away from that point. -/
theorem far {γ δ : ℝ → V3} (h₁ : Continuous γ) (h₂ : Continuous δ) (c₁ : ∀ t, γ (t + 2 * Real.pi) = γ t) (c₂ : ∀ t, δ (t + 2 * Real.pi) = δ t) {t₀ u₀ : ℝ}
    (once : ∀ x y, |x| ≤ Real.pi → |y| ≤ Real.pi → γ (t₀ + x) = δ (u₀ + y) → x = 0 ∧ y = 0) {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α') : ∃ d > 0, ∀ t u, (α ≤ gap t₀ t ∨ α' ≤ gap u₀ u) → d ≤ ‖γ t - δ u‖ := by
  let K : Set (ℝ × ℝ) := (Icc (t₀ - Real.pi) (t₀ + Real.pi) ×ˢ Icc (u₀ - Real.pi) (u₀ + Real.pi)) ∩ {p | α ≤ gap t₀ p.1 ∨ α' ≤ gap u₀ p.2}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const ((gap_smooth t₀).continuous.comp continuous_fst)).union (isClosed_le continuous_const ((gap_smooth u₀).continuous.comp continuous_snd)))
  have c : Continuous fun p : ℝ × ℝ => ‖γ p.1 - δ p.2‖ := ((h₁.comp continuous_fst).sub (h₂.comp continuous_snd)).norm
  obtain ⟨d, hd, hm⟩ := hK.exists_forall_le' c.continuousOn (a := 0) fun p hp => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨x0, y0⟩ := once (p.1 - t₀) (p.2 - u₀) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩) (by rw [add_sub_cancel, add_sub_cancel]; exact e)
    rw [mem_ofPred_eq, sub_eq_zero.1 x0, sub_eq_zero.1 y0, gap_self, gap_self] at h3
    rcases h3 with h3 | h3 <;> linarith
  refine ⟨d, hd, fun t u h => ?_⟩
  obtain ⟨m, a⟩ := around t₀ t
  obtain ⟨n, b⟩ := around u₀ u
  have k := hm (t + m * (2 * Real.pi), u + n * (2 * Real.pi)) ⟨⟨⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩, ⟨by linarith [(abs_le.1 b).1], by linarith [(abs_le.1 b).2]⟩⟩, by
    simp only [mem_ofPred_eq, gap_turns]; exact h⟩
  simp only [turns c₁, turns c₂] at k
  exact k

/-- The cut-off: `1` near `t₀`, `0` away from it. -/
def cut (β t₀ t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * gap t₀ t / β)

theorem cut_one {β t₀ t : ℝ} (hβ : 0 < β) (h : gap t₀ t ≤ β / 4) : cut β t₀ t = 1 := Real.smoothTransition.one_of_one_le (by
  have : 4 * gap t₀ t / β ≤ 1 := by rw [div_le_one hβ]; linarith
  linarith)

theorem cut_zero {β t₀ t : ℝ} (hβ : 0 < β) (h : β / 2 ≤ gap t₀ t) : cut β t₀ t = 0 := Real.smoothTransition.zero_of_nonpos (by
  have : 2 ≤ 4 * gap t₀ t / β := by rw [le_div_iff₀ hβ]; linarith
  linarith)

theorem cut_smooth (β t₀ : ℝ) : ContDiff ℝ 2 (cut β t₀) := by
  have s : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact s.comp (contDiff_const.sub ((contDiff_const.mul (gap_smooth t₀)).div_const β))

/-- The time of the motion, kept between `−S` and `S`. -/
def slow (S s : ℝ) : ℝ := S * Real.sin (s / S)

theorem slow_le {S : ℝ} (hS : 0 < S) (s : ℝ) : |slow S s| ≤ S := by
  rw [slow, abs_mul, abs_of_pos hS]
  exact mul_le_of_le_one_right hS.le (Real.abs_sin_le_one _)

theorem slow_zero (S : ℝ) : slow S 0 = 0 := by simp [slow]

theorem slow_neg (S s : ℝ) : slow S (-s) = -slow S s := by simp [slow, neg_div]

theorem slow_pos {S s : ℝ} (hS : 0 < S) (h0 : 0 < s) (h1 : s ≤ S) : 0 < slow S s := by
  refine mul_pos hS (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  have : s / S ≤ 1 := by rw [div_le_one hS]; exact h1
  linarith [Real.pi_gt_three]

theorem slow_ne {S s : ℝ} (hS : 0 < S) (h0 : s ≠ 0) (h1 : |s| ≤ S) : slow S s ≠ 0 := by
  obtain ⟨a, b⟩ := abs_le.1 h1
  rcases lt_or_gt_of_ne h0 with h | h
  · have := slow_pos hS (neg_pos.2 h) (by linarith)
    rw [slow_neg] at this; linarith
  · exact (slow_pos hS h b).ne'

theorem slow_smooth (S : ℝ) : ContDiff ℝ 2 (slow S) := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const S))

theorem slow_deriv {S : ℝ} (hS : 0 < S) : HasDerivAt (slow S) 1 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).div_const S).sin).const_mul S
  have e : S * (Real.cos (id 0 / S) * (1 / S)) = 1 := by simp [hS.ne']
  rw [e] at h; exact h

/-! ## 2. The rounded curve -/

/-- The curve near the meeting point, its average elsewhere. -/
def rounded (Γ : ℝ → ℝ → V3) (β S h t₀ : ℝ) (s t : ℝ) : V3 := cut β t₀ t • Γ (slow S s) t + (1 - cut β t₀ t) • avg h (avg h (Γ 0)) t

theorem rounded_same (Γ : ℝ → ℝ → V3) {β t₀ t : ℝ} (S h s : ℝ) (hβ : 0 < β) (ht : gap t₀ t ≤ β / 4) : rounded Γ β S h t₀ s t = Γ (slow S s) t := by
  rw [rounded, cut_one hβ ht]; simp

theorem rounded_closed {Γ : ℝ → ℝ → V3} (c : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t) (β S h t₀ s t : ℝ) : rounded Γ β S h t₀ s (t + 2 * Real.pi) = rounded Γ β S h t₀ s t := by
  have g := gap_turns t₀ t 1
  rw [Int.cast_one, one_mul] at g
  rw [rounded, rounded, c, avg_periodic (avg_periodic (c 0) h) h, cut, cut, g]

/-- It is as close to the curve as the average is. -/
theorem rounded_near (Γ : ℝ → ℝ → V3) (β S h t₀ s t : ℝ) : ‖rounded Γ β S h t₀ s t - Γ (slow S s) t‖ ≤ ‖avg h (avg h (Γ 0)) t - Γ (slow S s) t‖ := by
  have e : rounded Γ β S h t₀ s t - Γ (slow S s) t = (1 - cut β t₀ t) • (avg h (avg h (Γ 0)) t - Γ (slow S s) t) := by rw [rounded]; module
  have a : 0 ≤ cut β t₀ t := Real.smoothTransition.nonneg _
  have b : cut β t₀ t ≤ 1 := Real.smoothTransition.le_one _
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- A curve that is of class `C²` at one time of its course is so for all times that are near on the circle. -/
theorem good {Γ : ℝ → ℝ → V3} (c : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t) {t₀ : ℝ} (h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γ p.1 p.2) (0, t₀)) :
    ∃ β > 0, ∃ ρ > 0, ∀ s t, |s| < ρ → gap t₀ t < β → ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γ p.1 p.2) (s, t) := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (h.eventually (by simp))
  have hπ := Real.pi_pos
  refine ⟨2 / Real.pi ^ 2 * ρ ^ 2, by positivity, ρ, hρ, fun s t hs ht => ?_⟩
  obtain ⟨m, hm⟩ := around t₀ t
  have g := gap_low hm
  rw [gap_turns] at g
  have k : |t + m * (2 * Real.pi) - t₀| < ρ := abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left (g.trans_lt ht) (by positivity)) hρ.le
  have d := @hb (s, t + m * (2 * Real.pi)) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨by simpa using hs, k⟩)
  have tr : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1, p.2 + m * (2 * Real.pi))) (s, t) := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffAt
  exact (ContDiffAt.comp (s, t) (g := fun p : ℝ × ℝ => Γ p.1 p.2) d tr).congr_of_eventuallyEq (Eventually.of_forall fun p => (turns (c p.1) m p.2).symm)

theorem rounded_smooth {Γ : ℝ → ℝ → V3} (hc : Continuous fun p : ℝ × ℝ => Γ p.1 p.2) {β ρ S t₀ : ℝ} (h : ℝ) (hβ : 0 < β)
    (g : ∀ s t, |s| < ρ → gap t₀ t < β → ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γ p.1 p.2) (s, t)) (hS : 0 < S) (hρ : S < ρ) : ContDiff ℝ 2 fun p : ℝ × ℝ => rounded Γ β S h t₀ p.1 p.2 := by
  have cs : ContDiff ℝ 2 fun p : ℝ × ℝ => cut β t₀ p.2 := (cut_smooth β t₀).comp contDiff_snd
  have av : ContDiff ℝ 2 fun p : ℝ × ℝ => avg h (avg h (Γ 0)) p.2 := (avg_smooth₂ (avg_smooth (hc.comp (continuous_const.prodMk continuous_id)) h) h).comp contDiff_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s, t⟩
  refine ContDiffAt.add ?_ ((contDiff_const.sub cs).smul av).contDiffAt
  by_cases ht : gap t₀ t < β
  · have sl : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (slow S p.1, p.2)) (s, t) := (((slow_smooth S).comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact cs.contDiffAt.smul (ContDiffAt.comp (s, t) (g := fun p : ℝ × ℝ => Γ p.1 p.2) (g (slow S s) t ((slow_le hS s).trans_lt hρ) ht) sl)
  · have o : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), β / 2 < gap t₀ p.2 := ((gap_smooth t₀).continuous.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (by simp only [Function.comp]; linarith))
    refine (contDiffAt_const (c := (0 : V3))).congr_of_eventuallyEq ?_
    filter_upwards [o] with p hp
    rw [cut_zero hβ hp.le, zero_smul]

/-- A closed curve of class `C¹` has a greatest speed. -/
theorem lip_of_smooth {γ : ℝ → V3} (h : ContDiff ℝ 1 γ) (c : ∀ t, γ (t + 2 * Real.pi) = γ t) : ∃ L : ℝ≥0, LipschitzWith L γ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn (h.continuous_deriv le_rfl).continuousOn
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_deriv_le (h.differentiable one_ne_zero) fun t => ?_⟩
  obtain ⟨s, hs, e⟩ := back (γ := deriv γ) (deriv_periodic c) t
  rw [e]; exact NNReal.le_toNNReal_of_coe_le (hC s hs)

/-! ## 3. Two curves with corners that cross -/

/-- Two closed curves with corners that move and touch once, at a point that is not a corner. -/
structure CornerCrossing (Γ Δ : ℝ → ℝ → V3) (S t₀ u₀ : ℝ) : Prop where
  cont₁ : Continuous fun p : ℝ × ℝ => Γ p.1 p.2
  cont₂ : Continuous fun p : ℝ × ℝ => Δ p.1 p.2
  lip₁ : ∀ s, ∃ L : ℝ≥0, LipschitzWith L (Γ s)
  lip₂ : ∀ s, ∃ L : ℝ≥0, LipschitzWith L (Δ s)
  closed₁ : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t
  closed₂ : ∀ s t, Δ s (t + 2 * Real.pi) = Δ s t
  smooth₁ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γ p.1 p.2) (0, t₀)
  smooth₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀)
  pos : 0 < S
  apart : ∀ s, |s| ≤ S → s ≠ 0 → ∀ t u, Γ s t ≠ Δ s u
  meet : Γ 0 t₀ = Δ 0 u₀
  once : ∀ x y, |x| ≤ Real.pi → |y| ≤ Real.pi → Γ 0 (t₀ + x) = Δ 0 (u₀ + y) → x = 0 ∧ y = 0

namespace CornerCrossing

variable {Γ Δ : ℝ → ℝ → V3} {S t₀ u₀ : ℝ} (H : CornerCrossing Γ Δ S t₀ u₀)
include H

/-- Rounding does not change the speed of the crossing. -/
theorem speed_rounded {β β' S' : ℝ} (h : ℝ) (hβ : 0 < β) (hβ' : 0 < β') (hS' : 0 < S') : speed (rounded Γ β S' h t₀) (rounded Δ β' S' h u₀) t₀ u₀ = speed Γ Δ t₀ u₀ := by
  have side : ∀ (Ω : ℝ → ℝ → V3) (b v : ℝ), 0 < b → deriv (rounded Ω b S' h v 0) v = deriv (Ω 0) v := fun Ω b v hb => by
    refine EventuallyEq.deriv_eq ?_
    have o : ∀ᶠ t in 𝓝 v, gap v t < b / 4 := (gap_smooth v).continuous.continuousAt.eventually (gt_mem_nhds (by rw [gap_self]; positivity))
    filter_upwards [o] with t ht
    rw [rounded_same Ω S' h 0 hb ht.le, slow_zero]
  have e : (fun s => rounded Γ β S' h t₀ s t₀ - rounded Δ β' S' h u₀ s u₀) = (fun s => Γ s t₀ - Δ s u₀) ∘ slow S' := funext fun s => by
    rw [rounded_same Γ S' h s hβ (by rw [gap_self]; positivity), rounded_same Δ S' h s hβ' (by rw [gap_self]; positivity)]; rfl
  have d : DifferentiableAt ℝ (fun s => Γ s t₀ - Δ s u₀) 0 := by
    have a : DifferentiableAt ℝ (fun s : ℝ => Γ s t₀) 0 := DifferentiableAt.comp (0 : ℝ) (f := fun s : ℝ => (s, t₀)) (H.smooth₁.differentiableAt (by norm_num)) (by fun_prop)
    have b : DifferentiableAt ℝ (fun s : ℝ => Δ s u₀) 0 := DifferentiableAt.comp (0 : ℝ) (f := fun s : ℝ => (s, u₀)) (H.smooth₂.differentiableAt (by norm_num)) (by fun_prop)
    exact a.sub b
  have m : deriv (fun s => rounded Γ β S' h t₀ s t₀ - rounded Δ β' S' h u₀ s u₀) 0 = deriv (fun s => Γ s t₀ - Δ s u₀) 0 := by
    rw [e]
    have k := HasDerivAt.scomp (0 : ℝ) (g₁ := fun s => Γ s t₀ - Δ s u₀) (by rw [slow_zero]; exact d.hasDerivAt) (slow_deriv hS')
    rw [one_smul] at k; exact k.deriv
  rw [speed, speed, m, side Γ β t₀ hβ, side Δ β' u₀ hβ']

/-- **The jump, at two times close to the crossing.** -/
theorem jump_near (hD : speed Γ Δ t₀ u₀ ≠ 0) : ∃ s, 0 < s ∧ s ≤ S ∧ gaussLink (Γ s) (Δ s) - gaussLink (Γ (-s)) (Δ (-s)) = sgn (speed Γ Δ t₀ u₀) := by
  obtain ⟨β, hβ, ρ, hρ, g₁⟩ := good H.closed₁ H.smooth₁
  obtain ⟨β', hβ', ρ', hρ', g₂⟩ := good H.closed₂ H.smooth₂
  obtain ⟨d, hd, hf⟩ := far (γ := Γ 0) (δ := Δ 0) (H.cont₁.comp (continuous_const.prodMk continuous_id)) (H.cont₂.comp (continuous_const.prodMk continuous_id)) (H.closed₁ 0) (H.closed₂ 0) H.once (show 0 < β / 4 by positivity) (show 0 < β' / 4 by positivity)
  have he : 0 < d / 16 := by positivity
  obtain ⟨r, hr, hn⟩ := Metric.eventually_nhds_iff.1 ((near_all H.cont₁ H.closed₁ 0 he).and (near_all H.cont₂ H.closed₂ 0 he))
  -- the time of the motion
  obtain ⟨S', hS', hm⟩ := exists_between (lt_min H.pos (lt_min hρ (lt_min hρ' hr)))
  obtain ⟨hSS, hm⟩ := lt_min_iff.1 hm
  obtain ⟨hSρ, hm⟩ := lt_min_iff.1 hm
  obtain ⟨hSρ', hSr⟩ := lt_min_iff.1 hm
  have nr : ∀ s, (∀ t, ‖Γ 0 t - Γ (slow S' s) t‖ < d / 16) ∧ ∀ t, ‖Δ 0 t - Δ (slow S' s) t‖ < d / 16 := fun s => hn (by rw [Real.dist_eq, sub_zero]; exact (slow_le hS' s).trans_lt hSr)
  -- the time of the average
  obtain ⟨A, hA⟩ := H.lip₁ 0
  obtain ⟨B, hB⟩ := H.lip₂ 0
  obtain ⟨h, hh, hh'⟩ := exists_between (show (0 : ℝ) < d / 16 / (2 * A + 2 * B + 1) by positivity)
  rw [lt_div_iff₀ (by positivity)] at hh'
  have hAh : 0 ≤ (A : ℝ) * h := by positivity
  have hBh : 0 ≤ (B : ℝ) * h := by positivity
  have a₁ : ∀ t, ‖avg h (avg h (Γ 0)) t - Γ 0 t‖ ≤ d / 16 := fun t => by
    have := norm_add_le (avg h (avg h (Γ 0)) t - avg h (Γ 0) t) (avg h (Γ 0) t - Γ 0 t)
    rw [sub_add_sub_cancel] at this
    linarith [avg_close (avg_lip hA hh) hh t, avg_close hA hh t]
  have a₂ : ∀ t, ‖avg h (avg h (Δ 0)) t - Δ 0 t‖ ≤ d / 16 := fun t => by
    have := norm_add_le (avg h (avg h (Δ 0)) t - avg h (Δ 0) t) (avg h (Δ 0) t - Δ 0 t)
    rw [sub_add_sub_cancel] at this
    linarith [avg_close (avg_lip hB hh) hh t, avg_close hB hh t]
  let Γ' := rounded Γ β S' h t₀
  let Δ' := rounded Δ β' S' h u₀
  have n₁ : ∀ s t, ‖Γ' s t - Γ (slow S' s) t‖ ≤ d / 8 := fun s t => by
    have := norm_add_le (avg h (avg h (Γ 0)) t - Γ 0 t) (Γ 0 t - Γ (slow S' s) t)
    rw [sub_add_sub_cancel] at this
    linarith [rounded_near Γ β S' h t₀ s t, a₁ t, (nr s).1 t]
  have n₂ : ∀ s t, ‖Δ' s t - Δ (slow S' s) t‖ ≤ d / 8 := fun s t => by
    have := norm_add_le (avg h (avg h (Δ 0)) t - Δ 0 t) (Δ 0 t - Δ (slow S' s) t)
    rw [sub_add_sub_cancel] at this
    linarith [rounded_near Δ β' S' h u₀ s t, a₂ t, (nr s).2 t]
  have w : ∀ s t u, (β / 4 ≤ gap t₀ t ∨ β' / 4 ≤ gap u₀ u) → 7 * d / 8 ≤ ‖Γ (slow S' s) t - Δ (slow S' s) u‖ := fun s t u hc => by
    have k : ‖Γ 0 t - Δ 0 u‖ ≤ ‖Γ 0 t - Γ (slow S' s) t‖ + ‖Γ (slow S' s) t - Δ (slow S' s) u‖ + ‖Δ 0 u - Δ (slow S' s) u‖ := by
      rw [show Γ 0 t - Δ 0 u = (Γ 0 t - Γ (slow S' s) t) + (Γ (slow S' s) t - Δ (slow S' s) u) - (Δ 0 u - Δ (slow S' s) u) by abel]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    linarith [hf t u hc, (nr s).1 t, (nr s).2 u]
  have w' : ∀ s t u, (β / 4 ≤ gap t₀ t ∨ β' / 4 ≤ gap u₀ u) → Γ' s t ≠ Δ' s u := fun s t u hc e => by
    have k : ‖Γ (slow S' s) t - Δ (slow S' s) u‖ ≤ ‖Γ' s t - Γ (slow S' s) t‖ + ‖Δ' s u - Δ (slow S' s) u‖ := by
      rw [show Γ (slow S' s) t - Δ (slow S' s) u = (Δ' s u - Δ (slow S' s) u) - (Γ' s t - Γ (slow S' s) t) by rw [e]; abel]
      exact (norm_sub_le _ _).trans (add_comm _ _).le
    linarith [w s t u hc, n₁ s t, n₂ s u]
  -- the rounded curves cross
  have C : Crossing Γ' Δ' S' t₀ u₀ :=
    { smooth₁ := rounded_smooth H.cont₁ h hβ g₁ hS' hSρ
      smooth₂ := rounded_smooth H.cont₂ h hβ' g₂ hS' hSρ'
      closed₁ := rounded_closed H.closed₁ β S' h t₀
      closed₂ := rounded_closed H.closed₂ β' S' h u₀
      pos := hS'
      apart := fun s hs h0 t u => by
        by_cases hc : β / 4 ≤ gap t₀ t ∨ β' / 4 ≤ gap u₀ u
        · exact w' s t u hc
        · obtain ⟨c1, c2⟩ := not_or.1 hc
          simp only [Γ', Δ']
          rw [rounded_same Γ S' h s hβ (not_le.1 c1).le, rounded_same Δ S' h s hβ' (not_le.1 c2).le]
          exact H.apart _ ((slow_le hS' s).trans hSS.le) (slow_ne hS' h0 hs) t u
      meet := by
        simp only [Γ', Δ']
        rw [rounded_same Γ S' h 0 hβ (by rw [gap_self]; positivity), rounded_same Δ S' h 0 hβ' (by rw [gap_self]; positivity), slow_zero]; exact H.meet
      once := fun x y hx hy e => by
        by_cases hc : β / 4 ≤ gap t₀ (t₀ + x) ∨ β' / 4 ≤ gap u₀ (u₀ + y)
        · exact absurd e (w' 0 _ _ hc)
        · obtain ⟨c1, c2⟩ := not_or.1 hc
          simp only [Γ', Δ'] at e
          rw [rounded_same Γ S' h 0 hβ (not_le.1 c1).le, rounded_same Δ S' h 0 hβ' (not_le.1 c2).le, slow_zero] at e
          exact H.once x y hx hy e }
  have sp : speed Γ' Δ' t₀ u₀ = speed Γ Δ t₀ u₀ := H.speed_rounded h hβ hβ' hS'
  -- and have the same linking number as the curves
  have same : ∀ s, |s| ≤ S' → s ≠ 0 → gaussLink (Γ' s) (Δ' s) = gaussLink (Γ (slow S' s)) (Δ (slow S' s)) := fun s hs h0 => by
    obtain ⟨ε, hε, hdist⟩ := (LPair.mk (H.lip₁ (slow S' s)) (H.lip₂ (slow S' s)) (H.closed₁ _) (H.closed₂ _) (H.apart _ ((slow_le hS' s).trans hSS.le) (slow_ne hS' h0 hs))).dist
    refine link_close _ _ _ _ trivial trivial trivial trivial (H.lip₁ _) (lip_of_smooth ((slice C.smooth₁ s).of_le (by norm_num)) (C.closed₁ s)) (H.lip₂ _) (lip_of_smooth ((slice C.smooth₂ s).of_le (by norm_num)) (C.closed₂ s))
      (H.closed₁ _) (C.closed₁ s) (H.closed₂ _) (C.closed₂ s) (min ε (d / 2)) (lt_min hε (by positivity)) fun t u => ?_
    by_cases hc : β / 4 ≤ gap t₀ t ∨ β' / 4 ≤ gap u₀ u
    · have a := n₁ s t
      have b := n₂ s u
      rw [norm_sub_rev] at a b
      linarith [w s t u hc, min_le_right ε (d / 2)]
    · obtain ⟨c1, c2⟩ := not_or.1 hc
      simp only [Γ', Δ']
      rw [rounded_same Γ S' h s hβ (not_le.1 c1).le, rounded_same Δ S' h s hβ' (not_le.1 c2).le, sub_self, sub_self, norm_zero, zero_add, zero_add]
      exact (min_le_left _ _).trans (hdist t u)
  have J := C.jump (by rw [sp]; exact hD) hS' le_rfl (neg_lt_zero.2 hS') le_rfl
  rw [same S' (abs_of_pos hS').le hS'.ne', same (-S') (by rw [abs_neg, abs_of_pos hS']) (neg_ne_zero.2 hS'.ne'), slow_neg, sp] at J
  exact ⟨slow S' S', slow_pos hS' hS' le_rfl, ((le_abs_self _).trans (slow_le hS' S')).trans hSS.le, J⟩

/-- **When two curves with corners cross, the linking number jumps by the sign of the speed.** -/
theorem corner_jump (hD : speed Γ Δ t₀ u₀ ≠ 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = sgn (speed Γ Δ t₀ u₀) := by
  obtain ⟨r, hr, hr1, J⟩ := H.jump_near hD
  have a : gaussLink (Γ s) (Δ s) = gaussLink (Γ r) (Δ r) := link_homotopy H.cont₁ H.cont₂ H.closed₁ H.closed₂ (I := Ioc 0 S) isPreconnected_Ioc (fun s _ => H.lip₁ s) (fun s _ => H.lip₂ s)
    (fun s h => H.apart s (by rw [abs_of_pos h.1]; exact h.2) h.1.ne') ⟨hr, hr1⟩ ⟨hs, hs1⟩
  have b : gaussLink (Γ s') (Δ s') = gaussLink (Γ (-r)) (Δ (-r)) := link_homotopy H.cont₁ H.cont₂ H.closed₁ H.closed₂ (I := Ico (-S) 0) isPreconnected_Ico (fun s _ => H.lip₁ s) (fun s _ => H.lip₂ s)
    (fun s h => H.apart s (by rw [abs_of_neg h.2]; linarith [h.1]) h.2.ne) ⟨by linarith, by linarith⟩ ⟨hs2, hs'⟩
  rw [a, b, J]

/-- **It jumps by one.** -/
theorem corner_jump_one (hD : speed Γ Δ t₀ u₀ ≠ 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : |gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s')| = 1 := by
  rw [H.corner_jump hD hs hs1 hs' hs2, sgn]; split <;> norm_num

end CornerCrossing

end RH.HopfLink
