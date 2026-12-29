import Vendor.Whole.Dec28.HopfLink.Corners

/-!
# When the corner itself goes through

Tom, 2026-12-28: "Prove it for curves with sharp corners".

* `CornerPass Γ Γl Γr Δ S η t₀ u₀`: as in `CornerCrossing`, but the first curve has a corner at the meeting point. It follows the smooth curve `Γl` up to `t₀` and the smooth curve `Γr` after it. So there are two speeds,
  one for each arm of the corner.
* `arm`: the straight part decides on which side of the corner two nearby curves meet.
* **`CornerPass.corner_half`**: the linking number jumps by half the sign of the one speed and half the sign of the other. When the arms agree this is one (`jump_agree`). When they do not, the second curve comes in and goes out on
  the same side of the corner, and the number stays the same (`jump_differ`).

The proof slides the second curve a little along one arm. If the arms agree the curves then meet once, beside the corner, and `CornerCrossing.corner_jump` applies; if they do not agree they do not meet at all.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology
open scoped NNReal

/-! ## 1. The straight part -/

theorem det3_line (c a b : V3) (p : ℝ × ℝ × ℝ) : det3 c (linP c a b p) b = p.2.1 * det3 c a b := by simp only [det3, linP, lin]; ring
theorem det3_sub_mid (c v w b : V3) : det3 c (v - w) b = det3 c v b - det3 c w b := by simp only [det3, Pi.sub_apply]; ring
theorem det3_add_mid (c v w b : V3) : det3 c (v + w) b = det3 c v b + det3 c w b := by simp only [det3, Pi.add_apply]; ring
theorem det3_smul_mid (c v b : V3) (k : ℝ) : det3 c (k • v) b = k * det3 c v b := by simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem slope_in {Ω : ℝ → ℝ → V3} {s t : ℝ} (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (s, t)) : HasDerivAt (Ω s) (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (s, t) (0, 1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
theorem speed_in {Ω : ℝ → ℝ → V3} {s t : ℝ} (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (s, t)) : HasDerivAt (fun s => Ω s t) (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (s, t) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt s (f := fun x : ℝ => (x, t)) h.hasFDerivAt ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

theorem speed_eq {Ω Δ : ℝ → ℝ → V3} {t u : ℝ} (h₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t)) (h₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u)) :
    speed Ω Δ t u = det3 (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t) (1, 0) - fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u) (1, 0)) (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t) (0, 1)) (fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u) (0, 1)) := by
  rw [speed, (HasDerivAt.fun_sub (speed_in h₁) (speed_in h₂)).deriv, (slope_in h₁).deriv, (slope_in h₂).deriv]

/-- The speed of the crossing changes little along the curve. -/
theorem speed_cont {Ω Δ : ℝ → ℝ → V3} {t₀ u₀ : ℝ} (h₁ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀)) (h₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀)) : ContinuousAt (fun l => speed Ω Δ (t₀ + l) u₀) 0 := by
  have g : Continuous fun l : ℝ => ((0 : ℝ), t₀ + l) := by fun_prop
  have e : ∀ᶠ l in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l) := g.continuousAt.eventually (by simp only [add_zero]; exact h₁.eventually (by simp))
  have c : ContinuousAt (fun l : ℝ => fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l)) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) (f := fun l : ℝ => ((0 : ℝ), t₀ + l)) (by simp only [add_zero]; exact (h₁.fderiv_right (m := 1) (by norm_num)).continuousAt) g.continuousAt
  have k : ContinuousAt (fun l : ℝ => det3 (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l) (1, 0) - fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀) (1, 0)) (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l) (0, 1)) (fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀) (0, 1))) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) (f := fun l : ℝ => (fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l) (1, 0) - fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀) (1, 0), fderiv ℝ (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀ + l) (0, 1), fderiv ℝ (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀) (0, 1)))
      det3_cont.continuousAt (((c.clm_apply continuousAt_const).sub continuousAt_const).prodMk ((c.clm_apply continuousAt_const).prodMk continuousAt_const))
  refine k.congr ?_
  filter_upwards [e] with l hl
  exact (speed_eq (hl.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))).symm

/-- The difference of two curves near the meeting point, and its straight part. -/
theorem straight_part {Ω Δ : ℝ → ℝ → V3} {t₀ u₀ : ℝ} (h₁ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Ω p.1 p.2) (0, t₀)) (h₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀)) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] V3, HasStrictFDerivAt (Crossing.R Ω Δ t₀ u₀) L 0 ∧ ∀ p, L p = linP (deriv (fun s => Ω s t₀ - Δ s u₀) 0) (deriv (Ω 0) t₀) (deriv (Δ 0) u₀) p := by
  have a₁ : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => (p.1, t₀ + p.2.1) := contDiff_fst.prodMk (contDiff_const.add (contDiff_fst.comp contDiff_snd))
  have a₂ : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => (p.1, u₀ + p.2.2) := contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.comp contDiff_snd))
  have r : ContDiffAt ℝ 2 (Crossing.R Ω Δ t₀ u₀) 0 :=
    (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := fun p : ℝ × ℝ => Ω p.1 p.2) (by simpa using h₁) a₁.contDiffAt).sub (ContDiffAt.comp (0 : ℝ × ℝ × ℝ) (g := fun p : ℝ × ℝ => Δ p.1 p.2) (by simpa using h₂) a₂.contDiffAt)
  refine ⟨fderiv ℝ (Crossing.R Ω Δ t₀ u₀) 0, r.hasStrictFDerivAt (by norm_num), fun p => ?_⟩
  have d := r.differentiableAt (by norm_num)
  have d₁ := h₁.differentiableAt (by norm_num)
  have d₂ := h₂.differentiableAt (by norm_num)
  have k1 : fderiv ℝ (Crossing.R Ω Δ t₀ u₀) 0 (1, 0, 0) = deriv (fun s => Ω s t₀ - Δ s u₀) 0 := by
    have a := (along' d (1, 0, 0)).deriv
    rw [← a]; congr 1; funext τ; simp [Crossing.R]
  have k2 : fderiv ℝ (Crossing.R Ω Δ t₀ u₀) 0 (0, 1, 0) = deriv (Ω 0) t₀ := by
    have a := along' d (0, 1, 0)
    have b := (HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact slope_in d₁)).sub_const (Δ 0 u₀)
    have e : (fun τ : ℝ => Crossing.R Ω Δ t₀ u₀ (0 + τ • (0, 1, 0))) = fun τ => Ω 0 (t₀ + τ) - Δ 0 u₀ := funext fun τ => by simp [Crossing.R]
    rw [e] at a
    rw [a.unique b, (slope_in d₁).deriv]
  have k3 : fderiv ℝ (Crossing.R Ω Δ t₀ u₀) 0 (0, 0, 1) = -deriv (Δ 0) u₀ := by
    have a := along' d (0, 0, 1)
    have b := (HasDerivAt.comp_const_add u₀ 0 (by rw [add_zero]; exact slope_in d₂)).const_sub (Ω 0 t₀)
    have e : (fun τ : ℝ => Crossing.R Ω Δ t₀ u₀ (0 + τ • (0, 0, 1))) = fun τ => Ω 0 t₀ - Δ 0 (u₀ + τ) := funext fun τ => by simp [Crossing.R]
    rw [e] at a
    rw [a.unique b, (slope_in d₂).deriv]
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + p.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_add, map_smul, map_smul, map_smul, k1, k2, k3]
  funext i
  simp only [linP, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

/-- **On which side they meet.** `F` is the difference of the curves, with the straight part `c`, `a`, `b`; the second curve is moved by `w l`, a short way in the direction `w'`. Then near the meeting point the curves meet only at
an `x` with the sign of the two determinants, and never twice. -/
theorem arm {F : ℝ × ℝ × ℝ → V3} {L : ℝ × ℝ × ℝ →L[ℝ] V3} {c a b w' : V3} {w : ℝ → V3} (hF : HasStrictFDerivAt F L 0) (hL : ∀ p, L p = linP c a b p) (F0 : F 0 = 0) (hD : det3 c a b ≠ 0) (w0 : w 0 = 0) (hw : HasDerivAt w w' 0)
    (hκ : det3 c w' b ≠ 0) : ∃ δ > 0, (∀ p q, ‖p‖ < δ → ‖q‖ < δ → F p = F q → p = q) ∧ ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ p, ‖p‖ < δ → F p = w l → 0 < det3 c a b * det3 c w' b * p.2.1 := by
  obtain ⟨m, hm, hl⟩ := lin_lower hD
  set κ := det3 c w' b with hκd
  have hκ0 : 0 < |κ| := abs_pos.2 hκ
  let N : ℝ := 6 * (‖c‖ * ‖b‖) + 1
  let C : ℝ := 2 / m * (‖w'‖ + 1)
  have hN : 0 < N := by positivity
  have hC : 0 < C := by positivity
  have he₁ : 0 < min (m / 2) (|κ| / (4 * N * C)) := lt_min (by positivity) (by positivity)
  have he₂ : 0 < min 1 (|κ| / (4 * N)) := lt_min one_pos (by positivity)
  obtain ⟨δ, hδ, hf⟩ := Metric.eventually_nhds_iff.1 (hF.isLittleO.def he₁)
  have f : ∀ p q, ‖p‖ < δ → ‖q‖ < δ → ‖F p - F q - L (p - q)‖ ≤ min (m / 2) (|κ| / (4 * N * C)) * ‖p - q‖ := fun p q hp hq =>
    @hf (p, q) (by rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]; exact ⟨hp, hq⟩)
  refine ⟨δ, hδ, fun p q hp hq e => ?_, ?_⟩
  · have k := f p q hp hq
    rw [e, sub_self, zero_sub, norm_neg, hL] at k
    have k2 := hl (p - q)
    have k3 : min (m / 2) (|κ| / (4 * N * C)) * ‖p - q‖ ≤ m / 2 * ‖p - q‖ := by gcongr; exact min_le_left _ _
    have : ‖p - q‖ ≤ 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · have g := (hasDerivAt_iff_isLittleO.1 hw).def he₂
    filter_upwards [nhdsWithin_le_nhds g, self_mem_nhdsWithin] with l hg hl0 p hp e
    have hl0 : 0 < l := hl0
    simp only [w0, sub_zero] at hg
    rw [Real.norm_of_nonneg hl0.le] at hg
    have k := f p 0 hp (by simpa using hδ)
    rw [F0, sub_zero, sub_zero, hL] at k
    have g1 : ‖w l - l • w'‖ ≤ l := hg.trans (by have := min_le_left 1 (|κ| / (4 * N)); nlinarith)
    have g2 : ‖w l - l • w'‖ ≤ |κ| / (4 * N) * l := hg.trans (by gcongr; exact min_le_right _ _)
    have k1 : ‖F p - linP c a b p‖ ≤ m / 2 * ‖p‖ := k.trans (by gcongr; exact min_le_left _ _)
    have k2 : ‖F p - linP c a b p‖ ≤ |κ| / (4 * N * C) * ‖p‖ := k.trans (by gcongr; exact min_le_right _ _)
    have wl : ‖w l‖ ≤ (‖w'‖ + 1) * l := by
      have := norm_add_le (w l - l • w') (l • w')
      rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hl0.le] at this
      linarith
    have pl : ‖p‖ ≤ C * l := by
      have a1 := norm_sub_le (F p) (F p - linP c a b p)
      rw [sub_sub_cancel, e] at a1
      rw [e] at k1
      have a2 := hl p
      have a3 : m / 2 * ‖p‖ ≤ (‖w'‖ + 1) * l := by linarith
      calc ‖p‖ = 2 / m * (m / 2 * ‖p‖) := by field_simp
        _ ≤ 2 / m * ((‖w'‖ + 1) * l) := by gcongr
        _ = C * l := by simp only [C]; ring
    have b1 : |det3 c (F p - linP c a b p) b| ≤ |κ| / 4 * l := by
      calc |det3 c (F p - linP c a b p) b| ≤ 6 * (‖c‖ * ‖F p - linP c a b p‖ * ‖b‖) := det3_le _ _ _
        _ = 6 * (‖c‖ * ‖b‖) * ‖F p - linP c a b p‖ := by ring
        _ ≤ N * (|κ| / (4 * N * C) * (C * l)) := by
          gcongr
          · simp only [N]; linarith
          · exact k2.trans (by gcongr)
        _ = |κ| / 4 * l := by field_simp
    have b2 : |det3 c (w l - l • w') b| ≤ |κ| / 4 * l := by
      calc |det3 c (w l - l • w') b| ≤ 6 * (‖c‖ * ‖w l - l • w'‖ * ‖b‖) := det3_le _ _ _
        _ = 6 * (‖c‖ * ‖b‖) * ‖w l - l • w'‖ := by ring
        _ ≤ N * (|κ| / (4 * N) * l) := by gcongr; simp only [N]; linarith
        _ = |κ| / 4 * l := by field_simp
    rw [det3_sub_mid, det3_line, e] at b1
    rw [det3_sub_mid, det3_smul_mid, ← hκd] at b2
    have b3 : |p.2.1 * det3 c a b - l * κ| ≤ |κ| / 2 * l := by
      have := abs_sub (det3 c (w l) b - l * κ) (det3 c (w l) b - p.2.1 * det3 c a b)
      rw [show det3 c (w l) b - l * κ - (det3 c (w l) b - p.2.1 * det3 c a b) = p.2.1 * det3 c a b - l * κ by ring] at this
      linarith
    have b4 : |κ * (p.2.1 * det3 c a b - l * κ)| ≤ |κ| * (|κ| / 2 * l) := by rw [abs_mul]; gcongr
    have b5 := (abs_le.1 b4).1
    have b6 : |κ| * |κ| = κ * κ := abs_mul_abs_self κ
    have b7 : 0 < κ * κ * l := mul_pos (mul_self_pos.2 hκ) hl0
    have b8 : |κ| * (|κ| / 2 * l) = κ * κ * l / 2 := by rw [← b6]; ring
    nlinarith

/-! ## 2. The corner -/

/-- Two closed curves with corners that move and touch once, in a corner of the first. -/
structure CornerPass (Γ Γl Γr Δ : ℝ → ℝ → V3) (S η t₀ u₀ : ℝ) : Prop where
  cont₁ : Continuous fun p : ℝ × ℝ => Γ p.1 p.2
  cont₂ : Continuous fun p : ℝ × ℝ => Δ p.1 p.2
  lip₁ : ∀ s, ∃ L : ℝ≥0, LipschitzWith L (Γ s)
  lip₂ : ∀ s, ∃ L : ℝ≥0, LipschitzWith L (Δ s)
  closed₁ : ∀ s t, Γ s (t + 2 * Real.pi) = Γ s t
  closed₂ : ∀ s t, Δ s (t + 2 * Real.pi) = Δ s t
  room : 0 < η
  left : ∀ s t, |s| ≤ η → t₀ - η ≤ t → t ≤ t₀ → Γ s t = Γl s t
  right : ∀ s t, |s| ≤ η → t₀ ≤ t → t ≤ t₀ + η → Γ s t = Γr s t
  smoothl : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γl p.1 p.2) (0, t₀)
  smoothr : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γr p.1 p.2) (0, t₀)
  smooth₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Δ p.1 p.2) (0, u₀)
  pos : 0 < S
  apart : ∀ s, |s| ≤ S → s ≠ 0 → ∀ t u, Γ s t ≠ Δ s u
  meet : Γ 0 t₀ = Δ 0 u₀
  once : ∀ x y, |x| ≤ Real.pi → |y| ≤ Real.pi → Γ 0 (t₀ + x) = Δ 0 (u₀ + y) → x = 0 ∧ y = 0

theorem near_of_gap {t₀ t δ : ℝ} (hδ : 0 < δ) (h : |t - t₀| ≤ Real.pi) (g : gap t₀ t < 2 / Real.pi ^ 2 * δ ^ 2) : |t - t₀| < δ :=
  abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left ((gap_low h).trans_lt g) (by positivity)) hδ.le

/-- A small shift does not change the linking number. -/
theorem moved {γ δ : ℝ → V3} (P : LPair γ δ) : ∀ᶠ v in 𝓝 (0 : V3), gaussLink γ (fun u => δ u + v) = gaussLink γ δ := by
  obtain ⟨d, hd, h⟩ := P.dist
  filter_upwards [Metric.ball_mem_nhds (0 : V3) (show 0 < d / 2 by positivity)] with v hv
  rw [mem_ball_zero_iff] at hv
  obtain ⟨M, hM⟩ := P.lip₂
  refine link_close _ _ _ _ trivial trivial trivial trivial P.lip₁ P.lip₁ P.lip₂ ⟨M, LipschitzWith.of_dist_le_mul fun x y => by rw [dist_add_right]; exact hM.dist_le_mul x y⟩ P.closed₁ P.closed₁ P.closed₂ (fun t => by rw [P.closed₂]) (d / 2) (by positivity) fun t u => ?_
  rw [sub_self, norm_zero, sub_add_cancel_left, norm_neg]
  linarith [h t u]

namespace CornerPass

variable {Γ Γl Γr Δ : ℝ → ℝ → V3} {S η t₀ u₀ : ℝ} (H : CornerPass Γ Γl Γr Δ S η t₀ u₀)
include H

theorem pair {s : ℝ} (h : |s| ≤ S) (h0 : s ≠ 0) : LPair (Γ s) (Δ s) := ⟨H.lip₁ s, H.lip₂ s, H.closed₁ s, H.closed₂ s, H.apart s h h0⟩

/-- Both arms have the same motion at the corner. -/
theorem same_motion : deriv (fun s => Γl s t₀ - Δ s u₀) 0 = deriv (fun s => Γr s t₀ - Δ s u₀) 0 := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) H.room] with s hs
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
  rw [← H.left s t₀ hs.le (by linarith [H.room]) le_rfl, ← H.right s t₀ hs.le le_rfl (by linarith [H.room])]

/-- **Where the shifted curves meet**: near the corner, on the side that the speeds say. -/
theorem side (hl : speed Γl Δ t₀ u₀ ≠ 0) (hr : speed Γr Δ t₀ u₀ ≠ 0) {ς : ℝ} (hς : ς ≠ 0) :
    ∃ S', 0 < S' ∧ S' ≤ S ∧ ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s t u, |s| ≤ S' → Γ s t - Δ s u = ς • (Γ 0 (t₀ + l) - Γ 0 t₀) → ∃ m n : ℤ,
      (t₀ ≤ t + m * (2 * Real.pi) → 0 < speed Γr Δ t₀ u₀ * (ς * speed Γr Δ t₀ u₀) * (t + m * (2 * Real.pi) - t₀) ∧ (ς = 1 → s = 0 ∧ t + m * (2 * Real.pi) = t₀ + l ∧ u + n * (2 * Real.pi) = u₀)) ∧
      (t + m * (2 * Real.pi) ≤ t₀ → 0 < speed Γl Δ t₀ u₀ * (ς * speed Γr Δ t₀ u₀) * (t + m * (2 * Real.pi) - t₀)) := by
  have hη := H.room
  have hπ := Real.pi_pos
  have η0 : |(0 : ℝ)| ≤ η := by rw [abs_zero]; exact hη.le
  have g0 : Γ 0 t₀ = Γr 0 t₀ := H.right 0 t₀ η0 le_rfl (by linarith)
  have g0' : Γ 0 t₀ = Γl 0 t₀ := H.left 0 t₀ η0 (by linarith) le_rfl
  obtain ⟨Lr, sr, lr⟩ := straight_part H.smoothr H.smooth₂
  obtain ⟨Ll, sl, ll⟩ := straight_part H.smoothl H.smooth₂
  rw [H.same_motion] at ll
  let w : ℝ → V3 := fun l => ς • (Γr 0 (t₀ + l) - Γr 0 t₀)
  have w0 : w 0 = 0 := by simp [w]
  have hw : HasDerivAt w (ς • deriv (Γr 0) t₀) 0 := by
    have k := slope_in (H.smoothr.differentiableAt (by norm_num))
    have k' := HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact k)
    rw [k.deriv]
    exact (k'.sub_const _).const_smul ς
  have κ : det3 (deriv (fun s => Γr s t₀ - Δ s u₀) 0) (ς • deriv (Γr 0) t₀) (deriv (Δ 0) u₀) = ς * speed Γr Δ t₀ u₀ := det3_smul_mid _ _ _ _
  have hκ : det3 (deriv (fun s => Γr s t₀ - Δ s u₀) 0) (ς • deriv (Γr 0) t₀) (deriv (Δ 0) u₀) ≠ 0 := by rw [κ]; exact mul_ne_zero hς hr
  have hl' : det3 (deriv (fun s => Γr s t₀ - Δ s u₀) 0) (deriv (Γl 0) t₀) (deriv (Δ 0) u₀) = speed Γl Δ t₀ u₀ := by rw [speed, H.same_motion]
  obtain ⟨δ₁, hδ₁, inj, e₁⟩ := arm sr lr (by simp [Crossing.R, ← g0, H.meet]) hr w0 hw hκ
  obtain ⟨δ₂, hδ₂, -, e₂⟩ := arm sl ll (by simp [Crossing.R, ← g0', H.meet]) (by rw [hl']; exact hl) w0 hw hκ
  rw [κ] at e₁ e₂
  rw [hl'] at e₂
  change ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ p, ‖p‖ < δ₁ → Crossing.R Γr Δ t₀ u₀ p = w l → 0 < speed Γr Δ t₀ u₀ * (ς * speed Γr Δ t₀ u₀) * p.2.1 at e₁
  obtain ⟨δ, hδ, hm⟩ := exists_between (lt_min hδ₁ (lt_min hδ₂ hη))
  obtain ⟨m₁, hm⟩ := lt_min_iff.1 hm
  obtain ⟨m₂, m₃⟩ := lt_min_iff.1 hm
  have hα : 0 < 2 / Real.pi ^ 2 * δ ^ 2 := by positivity
  obtain ⟨d, hd, hf⟩ := far (γ := Γ 0) (δ := Δ 0) (H.cont₁.comp (continuous_const.prodMk continuous_id)) (H.cont₂.comp (continuous_const.prodMk continuous_id)) (H.closed₁ 0) (H.closed₂ 0) H.once hα hα
  obtain ⟨r, hr0, hn⟩ := Metric.eventually_nhds_iff.1 ((near_all H.cont₁ H.closed₁ 0 (show 0 < d / 4 by positivity)).and (near_all H.cont₂ H.closed₂ 0 (show 0 < d / 4 by positivity)))
  obtain ⟨S', hS', hm⟩ := exists_between (lt_min H.pos (lt_min hδ hr0))
  obtain ⟨n₁, hm⟩ := lt_min_iff.1 hm
  obtain ⟨n₂, n₃⟩ := lt_min_iff.1 hm
  have small : ∀ᶠ l in 𝓝 (0 : ℝ), ‖w l‖ < d / 4 := hw.continuousAt.norm.eventually (gt_mem_nhds (by change ‖w 0‖ < d / 4; rw [w0, norm_zero]; positivity))
  refine ⟨S', hS', n₁.le, ?_⟩
  filter_upwards [e₁, e₂, nhdsWithin_le_nhds small, Ioo_mem_nhdsGT hδ] with l a₁ a₂ a₃ a₄ s t u hs e
  have g1 : Γ 0 (t₀ + l) = Γr 0 (t₀ + l) := H.right 0 _ η0 (by linarith [a₄.1]) (by linarith [a₄.2])
  rw [g1, g0] at e
  change _ = w l at e
  -- the meeting is near the corner
  have nf : ¬ (2 / Real.pi ^ 2 * δ ^ 2 ≤ gap t₀ t ∨ 2 / Real.pi ^ 2 * δ ^ 2 ≤ gap u₀ u) := fun hc => by
    obtain ⟨b₁, b₂⟩ := hn (y := s) (by rw [Real.dist_eq, sub_zero]; exact hs.trans_lt n₃)
    have k : ‖Γ 0 t - Δ 0 u‖ ≤ ‖Γ 0 t - Γ s t‖ + ‖Γ s t - Δ s u‖ + ‖Δ 0 u - Δ s u‖ := by
      rw [show Γ 0 t - Δ 0 u = (Γ 0 t - Γ s t) + (Γ s t - Δ s u) - (Δ 0 u - Δ s u) by abel]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    rw [e] at k
    linarith [hf t u hc, b₁ t, b₂ u]
  obtain ⟨c1, c2⟩ := not_or.1 nf
  obtain ⟨m, hm⟩ := around t₀ t
  obtain ⟨n, hn'⟩ := around u₀ u
  have x1 := near_of_gap hδ hm (by rw [gap_turns]; exact not_le.1 c1)
  have y1 := near_of_gap hδ hn' (by rw [gap_turns]; exact not_le.1 c2)
  have np : ‖((s, t + m * (2 * Real.pi) - t₀, u + n * (2 * Real.pi) - u₀) : ℝ × ℝ × ℝ)‖ < δ := by
    rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
    simp only [Real.norm_eq_abs]
    exact ⟨hs.trans_lt n₂, x1, y1⟩
  rw [← turns (H.closed₁ s) m t, ← turns (H.closed₂ s) n u] at e
  have sη : |s| ≤ η := (hs.trans_lt (n₂.trans m₃)).le
  refine ⟨m, n, fun hc => ?_, fun hc => ?_⟩
  · have f : Crossing.R Γr Δ t₀ u₀ (s, t + m * (2 * Real.pi) - t₀, u + n * (2 * Real.pi) - u₀) = w l := by
      simp only [Crossing.R, add_sub_cancel]
      rw [← H.right s _ sη hc (by linarith [(abs_lt.1 x1).2])]; exact e
    refine ⟨a₁ _ (np.trans m₁) f, fun h1 => ?_⟩
    have f' : Crossing.R Γr Δ t₀ u₀ (0, l, 0) = w l := by
      simp only [Crossing.R, add_zero, w, h1, one_smul]
      rw [← H.meet, g0]
    have k := inj _ (0, l, 0) (np.trans m₁) (by
      rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]; simp only [Real.norm_eq_abs, abs_zero]
      exact ⟨hδ₁, by rw [abs_of_pos a₄.1]; exact a₄.2.trans m₁, hδ₁⟩) (f.trans f'.symm)
    simp only [Prod.mk.injEq] at k
    exact ⟨k.1, by linarith [k.2.1], by linarith [k.2.2]⟩
  · have f : Crossing.R Γl Δ t₀ u₀ (s, t + m * (2 * Real.pi) - t₀, u + n * (2 * Real.pi) - u₀) = w l := by
      simp only [Crossing.R, add_sub_cancel]
      rw [← H.left s _ sη (by linarith [(abs_lt.1 x1).1]) hc]; exact e
    exact a₂ _ (np.trans m₂) f

/-- For a small shift along the arm the linking numbers stay as they are, at one time after the crossing and one before. -/
theorem shifted (ς : ℝ) {S' : ℝ} (h0 : 0 < S') (h1 : S' ≤ S) : ∀ᶠ l in 𝓝[>] (0 : ℝ),
    gaussLink (Γ S') (fun u => Δ S' u + ς • (Γ 0 (t₀ + l) - Γ 0 t₀)) = gaussLink (Γ S') (Δ S') ∧ gaussLink (Γ (-S')) (fun u => Δ (-S') u + ς • (Γ 0 (t₀ + l) - Γ 0 t₀)) = gaussLink (Γ (-S')) (Δ (-S')) := by
  have t : Tendsto (fun l => ς • (Γ 0 (t₀ + l) - Γ 0 t₀)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun l => ς • (Γ 0 (t₀ + l) - Γ 0 t₀) := ((H.cont₁.comp (continuous_const.prodMk (continuous_const.add continuous_id))).sub continuous_const).const_smul ς
    have := c.tendsto 0
    simp only [add_zero, sub_self, smul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (t.eventually (moved (H.pair (by rw [abs_of_pos h0]; exact h1) h0.ne'))).and (t.eventually (moved (H.pair (by rw [abs_neg, abs_of_pos h0]; exact h1) (neg_ne_zero.2 h0.ne'))))

/-- From one time on each side to all. -/
theorem all_times {v r : ℝ} (hr : 0 < r) (hr1 : r ≤ S) (J : gaussLink (Γ r) (Δ r) - gaussLink (Γ (-r)) (Δ (-r)) = v) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = v := by
  have a : gaussLink (Γ s) (Δ s) = gaussLink (Γ r) (Δ r) := link_homotopy H.cont₁ H.cont₂ H.closed₁ H.closed₂ (I := Ioc 0 S) isPreconnected_Ioc (fun s _ => H.lip₁ s) (fun s _ => H.lip₂ s)
    (fun s h => H.apart s (by rw [abs_of_pos h.1]; exact h.2) h.1.ne') ⟨hr, hr1⟩ ⟨hs, hs1⟩
  have b : gaussLink (Γ s') (Δ s') = gaussLink (Γ (-r)) (Δ (-r)) := link_homotopy H.cont₁ H.cont₂ H.closed₁ H.closed₂ (I := Ico (-S) 0) isPreconnected_Ico (fun s _ => H.lip₁ s) (fun s _ => H.lip₂ s)
    (fun s h => H.apart s (by rw [abs_of_neg h.2]; linarith [h.1]) h.2.ne) ⟨by linarith, by linarith⟩ ⟨hs2, hs'⟩
  rw [a, b, J]

theorem lip_shift (v : V3) (s : ℝ) : ∃ L : ℝ≥0, LipschitzWith L fun u => Δ s u + v := by
  obtain ⟨M, hM⟩ := H.lip₂ s
  exact ⟨M, LipschitzWith.of_dist_le_mul fun x y => by rw [dist_add_right]; exact hM.dist_le_mul x y⟩

/-- **The arms agree: the linking number jumps by one.** -/
theorem jump_agree (hD : 0 < speed Γl Δ t₀ u₀ * speed Γr Δ t₀ u₀) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = sgn (speed Γr Δ t₀ u₀) := by
  have hl : speed Γl Δ t₀ u₀ ≠ 0 := left_ne_zero_of_mul hD.ne'
  have hr : speed Γr Δ t₀ u₀ ≠ 0 := right_ne_zero_of_mul hD.ne'
  have hπ := Real.pi_pos
  obtain ⟨S', hS', hSS, ev⟩ := H.side hl hr (ς := 1) one_ne_zero
  have g : Continuous fun l : ℝ => ((0 : ℝ), t₀ + l) := by fun_prop
  have sm : ∀ᶠ l in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Γr p.1 p.2) (0, t₀ + l) := nhdsWithin_le_nhds (g.continuousAt.eventually (by simp only [add_zero]; exact H.smoothr.eventually (by simp)))
  have sg : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < speed Γr Δ (t₀ + l) u₀ * speed Γr Δ t₀ u₀ :=
    nhdsWithin_le_nhds (((speed_cont H.smoothr H.smooth₂).mul continuousAt_const).eventually (lt_mem_nhds (by change 0 < speed Γr Δ (t₀ + 0) u₀ * speed Γr Δ t₀ u₀; rw [add_zero]; exact mul_self_pos.2 hr)))
  obtain ⟨l, a₁, ⟨a₂, a₂'⟩, a₃, a₄, a₅⟩ := (ev.and ((H.shifted 1 hS' hSS).and (sm.and (sg.and (Ioo_mem_nhdsGT H.room))))).exists
  simp only [one_smul] at a₁ a₂ a₂'
  set w := Γ 0 (t₀ + l) - Γ 0 t₀ with hw
  have key : ∀ s t u, |s| ≤ S' → Γ s t = Δ s u + w → s = 0 ∧ ∃ m n : ℤ, t + m * (2 * Real.pi) = t₀ + l ∧ u + n * (2 * Real.pi) = u₀ := fun s t u hs e => by
    obtain ⟨m, n, k₁, k₂⟩ := a₁ s t u hs (by rw [e]; abel)
    rcases le_total t₀ (t + m * (2 * Real.pi)) with hc | hc
    · obtain ⟨z, k3, k4⟩ := (k₁ hc).2 trivial
      exact ⟨z, m, n, k3, k4⟩
    · have := k₂ hc
      rw [one_mul] at this
      nlinarith
  have zero : ∀ (x : ℝ) (m : ℤ), |x| ≤ Real.pi → x + m * (2 * Real.pi) = 0 → x = 0 := fun x m hx e => by
    have k : |(m : ℝ)| < 1 := by
      rw [show x = -(m * (2 * Real.pi)) by linarith, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos] at hx
      nlinarith [abs_nonneg (m : ℝ)]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast k)
    rw [this] at e; simpa using e
  have nb : (fun p : ℝ × ℝ => Γ p.1 p.2) =ᶠ[𝓝 (0, t₀ + l)] fun p => Γr p.1 p.2 := by
    have o₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀ + l), |p.1| < η := (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (by simpa using H.room))
    have o₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀ + l), t₀ < p.2 := continuous_snd.continuousAt.eventually (lt_mem_nhds (by simpa using a₅.1))
    have o₃ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀ + l), p.2 < t₀ + η := continuous_snd.continuousAt.eventually (gt_mem_nhds (by simpa using a₅.2))
    filter_upwards [o₁, o₂, o₃] with p b₁ b₂ b₃ using H.right p.1 p.2 b₁.le b₂.le b₃.le
  have K : CornerCrossing Γ (fun s u => Δ s u + w) S' (t₀ + l) u₀ :=
    { cont₁ := H.cont₁
      cont₂ := H.cont₂.add continuous_const
      lip₁ := H.lip₁
      lip₂ := H.lip_shift w
      closed₁ := H.closed₁
      closed₂ := fun s t => by rw [H.closed₂]
      smooth₁ := a₃.congr_of_eventuallyEq nb
      smooth₂ := H.smooth₂.add contDiffAt_const
      pos := hS'
      apart := fun s hs h0 t u e => h0 (key s t u hs e).1
      meet := by rw [hw, ← H.meet]; abel
      once := fun x y hx hy e => by
        obtain ⟨-, m, n, k1, k2⟩ := key 0 _ _ (by rw [abs_zero]; exact hS'.le) e
        exact ⟨zero x m hx (by linarith), zero y n hy (by linarith)⟩ }
  have sp : speed Γ (fun s u => Δ s u + w) (t₀ + l) u₀ = speed Γr Δ (t₀ + l) u₀ := by
    have e1 : deriv (fun s => Γ s (t₀ + l) - (Δ s u₀ + w)) 0 = deriv (fun s => Γr s (t₀ + l) - Δ s u₀) 0 := by
      have q : (fun s => Γ s (t₀ + l) - (Δ s u₀ + w)) =ᶠ[𝓝 0] fun s => (Γr s (t₀ + l) - Δ s u₀) - w := by
        have c : ContinuousAt (fun s : ℝ => (s, t₀ + l)) 0 := by fun_prop
        filter_upwards [c.eventually nb] with s hs
        rw [hs]; abel
      rw [q.deriv_eq, deriv_sub_const]
    have e2 : deriv (Γ 0) (t₀ + l) = deriv (Γr 0) (t₀ + l) := by
      have c : ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) (t₀ + l) := by fun_prop
      exact EventuallyEq.deriv_eq (c.eventually nb)
    have e3 : deriv (fun u => Δ 0 u + w) u₀ = deriv (Δ 0) u₀ := deriv_add_const w
    rw [speed, speed, e1, e2, e3]
  have J := K.corner_jump (by rw [sp]; exact left_ne_zero_of_mul a₄.ne') hS' le_rfl (neg_lt_zero.2 hS') le_rfl
  rw [a₂, a₂', sp] at J
  have sgs : sgn (speed Γr Δ (t₀ + l) u₀) = sgn (speed Γr Δ t₀ u₀) := by
    rw [sgn, sgn]
    rcases mul_pos_iff.1 a₄ with ⟨p, q⟩ | ⟨p, q⟩
    · rw [if_pos p, if_pos q]
    · rw [if_neg p.not_gt, if_neg q.not_gt]
  rw [sgs] at J
  exact H.all_times hS' hSS J hs hs1 hs' hs2

/-- **The arms differ: the linking number stays the same.** -/
theorem jump_differ (hD : speed Γl Δ t₀ u₀ * speed Γr Δ t₀ u₀ < 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') : gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = 0 := by
  have hl : speed Γl Δ t₀ u₀ ≠ 0 := left_ne_zero_of_mul hD.ne
  have hr : speed Γr Δ t₀ u₀ ≠ 0 := right_ne_zero_of_mul hD.ne
  obtain ⟨S', hS', hSS, ev⟩ := H.side hl hr (ς := -1) (by norm_num)
  obtain ⟨l, a₁, a₂, a₂'⟩ := (ev.and (H.shifted (-1) hS' hSS)).exists
  set w := (-1 : ℝ) • (Γ 0 (t₀ + l) - Γ 0 t₀) with hw
  have none : ∀ s ∈ Icc (-S') S', ∀ t u, Γ s t ≠ Δ s u + w := fun s hs t u e => by
    obtain ⟨m, n, k₁, k₂⟩ := a₁ s t u (abs_le.2 hs) (by rw [e]; abel)
    rcases le_total t₀ (t + m * (2 * Real.pi)) with hc | hc
    · have := (k₁ hc).1
      nlinarith [mul_self_nonneg (speed Γr Δ t₀ u₀), mul_nonneg (mul_self_nonneg (speed Γr Δ t₀ u₀)) (sub_nonneg.2 hc)]
    · have := k₂ hc
      nlinarith [mul_nonneg (neg_nonneg.2 hD.le) (sub_nonneg.2 hc)]
  have J := link_homotopy H.cont₁ (Δ := fun s u => Δ s u + w) (H.cont₂.add continuous_const) H.closed₁ (fun s t => by rw [H.closed₂]) (I := Icc (-S') S') isPreconnected_Icc (fun s _ => H.lip₁ s) (fun s _ => H.lip_shift w s) none
    (s₁ := -S') (s₂ := S') ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [a₂, a₂'] at J
  exact H.all_times hS' hSS (sub_eq_zero.2 J) hs hs1 hs' hs2

/-- **When a corner goes through, each of its arms counts for a half.** -/
theorem corner_half (hl : speed Γl Δ t₀ u₀ ≠ 0) (hr : speed Γr Δ t₀ u₀ ≠ 0) {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ S) (hs' : s' < 0) (hs2 : -S ≤ s') :
    gaussLink (Γ s) (Δ s) - gaussLink (Γ s') (Δ s') = (sgn (speed Γl Δ t₀ u₀) + sgn (speed Γr Δ t₀ u₀)) / 2 := by
  rcases lt_or_gt_of_ne hl with a | a <;> rcases lt_or_gt_of_ne hr with b | b
  · rw [H.jump_agree (mul_pos_of_neg_of_neg a b) hs hs1 hs' hs2, sgn, sgn, if_neg a.not_gt, if_neg b.not_gt]; norm_num
  · rw [H.jump_differ (mul_neg_of_neg_of_pos a b) hs hs1 hs' hs2, sgn, sgn, if_neg a.not_gt, if_pos b]; norm_num
  · rw [H.jump_differ (mul_neg_of_pos_of_neg a b) hs hs1 hs' hs2, sgn, sgn, if_pos a, if_neg b.not_gt]; norm_num
  · rw [H.jump_agree (mul_pos a b) hs hs1 hs' hs2, sgn, sgn, if_pos a, if_pos b]; norm_num

end CornerPass

end RH.HopfLink
