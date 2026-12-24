import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Flow
import Mathlib.Analysis.ODE.Gronwall

/-!
# The sharp-wall limit

One-dimensional limits used for rescaled mixmaster solutions:

* `affine_limit`: functions with second derivatives tending to `0` have affine limits, and their derivatives converge.
* `wall_right`, `wall_left`: solutions of `f'' = 2L(a² − f'²) + o(1)`, `L → ∞`, with a limit that is `≥ 0` and vanishes at an end of an
  interval, tend to `a` times the distance from that end.

On the proof path: with `f = βᵢ` these are the free motion between the walls and the reflection in one of them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open Filter Set
open scoped Topology

/-- The mean value inequality on `[α, β]`. -/
theorem mvt_bound {f f' : ℝ → ℝ} {α β C : ℝ} (hf : ∀ x ∈ Icc α β, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Icc α β, |f' x| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) : |f y - f x| ≤ C * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
    (fun x hx => (hf x hx).hasDerivWithinAt) hC (convex_Icc α β) hx hy
  simpa [Real.norm_eq_abs] using this

/-- The mean value inequality with one-sided bounds. -/
theorem mvt_le {f f' : ℝ → ℝ} {α β C : ℝ} (hf : ∀ x ∈ Icc α β, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Icc α β, f' x ≤ C)
    {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x ≤ y) : f y - f x ≤ C * (y - x) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc α β)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) x hx y hy hxy
  rw [(hf x (interior_subset hx)).deriv]; exact hC x (interior_subset hx)

theorem mvt_ge {f f' : ℝ → ℝ} {α β C : ℝ} (hf : ∀ x ∈ Icc α β, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Icc α β, C ≤ f' x)
    {x y : ℝ} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x ≤ y) : C * (y - x) ≤ f y - f x := by
  have := mvt_le (f := fun x => -f x) (f' := fun x => -f' x) (C := -C) (fun x hx => (hf x hx).neg)
    (fun x hx => neg_le_neg (hC x hx)) hx hy hxy
  linarith

section

variable {f g G : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {α β : ℝ}

/-- **Second derivatives tending to `0`**: the limit is affine and the derivatives converge uniformly to its slope. -/
theorem affine_limit (hαβ : α < β) (hf : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (f n) (g n x) x)
    (hg : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (g n) (G n x) x) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |G n x| ≤ ρ n) (hF : ∀ x ∈ Icc α β, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    ∃ c, (∀ x ∈ Icc α β, F x = F α + c * (x - α)) ∧
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |g n x - c| ≤ δ n := by
  have hα : α ∈ Icc α β := left_mem_Icc.2 hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.2 hαβ.le
  have hd : 0 < β - α := sub_pos.2 hαβ
  set C := β - α with hC
  -- the derivatives vary by at most `ρ C`, and `f n` is close to a line
  have h1 : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |g n x - g n α| ≤ ρ n * C := by
    filter_upwards [hG] with n hn x hx
    have h0 : 0 ≤ ρ n := (abs_nonneg _).trans (hn α hα)
    refine (mvt_bound (hg n) hn hα hx).trans (mul_le_mul_of_nonneg_left ?_ h0)
    rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2]
  have h2 : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |f n x - f n α - g n α * (x - α)| ≤ ρ n * C * C := by
    filter_upwards [h1] with n hn x hx
    have h0 : 0 ≤ ρ n * C := (abs_nonneg _).trans (hn α hα)
    have h3 := mvt_bound (f := fun x => f n x - g n α * (x - α)) (f' := fun x => g n x - g n α)
      (fun x hx => by
        have := (hf n x hx).fun_sub (((hasDerivAt_id' x).sub_const α).const_mul (g n α))
        simpa using this) hn hα hx
    have h4 : f n x - f n α - g n α * (x - α) = (f n x - g n α * (x - α)) - (f n α - g n α * (α - α)) := by ring
    rw [h4]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ h0)
    rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2]
  have hρC : Tendsto (fun n => ρ n * C) atTop (𝓝 0) := by simpa using hρ.mul_const C
  have hρCC : Tendsto (fun n => ρ n * C * C) atTop (𝓝 0) := by simpa using hρC.mul_const C
  -- the line at each `x`
  have h3 : ∀ x ∈ Icc α β, Tendsto (fun n => f n x - f n α - g n α * (x - α)) atTop (𝓝 0) := fun x hx =>
    squeeze_zero_norm' (h2.mono fun n hn => by rw [Real.norm_eq_abs]; exact hn x hx) hρCC
  set c := (F β - F α) / C with hc
  have hgα : Tendsto (fun n => g n α) atTop (𝓝 c) := by
    have h4 := (((hF β hβ).sub (hF α hα)).sub (h3 β hβ)).div_const C
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    field_simp
    ring
  refine ⟨c, fun x hx => ?_, fun n => ρ n * C + |g n α - c|, ?_, ?_⟩
  · have h4 := ((hF x hx).sub (hF α hα)).sub (hgα.mul_const (x - α))
    have h5 := tendsto_nhds_unique h4 (h3 x hx)
    linarith
  · have h5 : Tendsto (fun n => |g n α - c|) atTop (𝓝 0) := by
      simpa using (hgα.sub_const c).abs
    simpa using hρC.add h5
  · filter_upwards [h1] with n hn x hx
    have := abs_add_le (g n x - g n α) (g n α - c)
    rw [sub_add_sub_cancel] at this
    linarith [hn x hx]

/-- **Reflection in a sharp wall, after the bounce.** -/
theorem wall_right (hαβ : α < β) (hf : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (f n) (g n x) x)
    (hg : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (g n) (G n x) x) {L δ : ℕ → ℝ} {h : ℕ → ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hL : Tendsto L atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |G n x - 2 * L n * (h n x - g n x ^ 2)| ≤ δ n)
    (hh : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |h n x - a ^ 2| ≤ δ n)
    (hge : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, -δ n ≤ h n x - g n x ^ 2)
    (hF : ∀ x ∈ Icc α β, Tendsto (fun n => f n x) atTop (𝓝 (F x))) (hF0 : F α = 0) (hFn : ∀ x ∈ Icc α β, 0 ≤ F x)
    {x : ℝ} (hx : x ∈ Icc α β) : F x = a * (x - α) := by
  have hα : α ∈ Icc α β := left_mem_Icc.2 hαβ.le
  apply le_antisymm
  · -- the slope is at most `a`
    have h1 : ∀ a' > a, F x ≤ a' * (x - α) := by
      intro a' ha'
      have hgap : 0 < a' ^ 2 - a ^ 2 := by nlinarith
      have h2 : ∀ᶠ n in atTop, f n x - f n α ≤ a' * (x - α) := by
        filter_upwards [hh, hge, hδ.eventually_lt_const (show 0 < (a' ^ 2 - a ^ 2) / 2 by linarith)] with n h3 h4 h5
        refine mvt_le (hf n) (fun y hy => ?_) hα hx hx.1
        have h6 := (abs_le.1 (h3 y hy)).2
        have h7 := h4 y hy
        exact le_of_sq_le_sq (by linarith) (by linarith)
      have h3 := le_of_tendsto_of_tendsto ((hF x hx).sub (hF α hα)) tendsto_const_nhds h2
      rwa [hF0, sub_zero] at h3
    have h2 : Tendsto (fun a' => a' * (x - α)) (𝓝[>] a) (𝓝 (a * (x - α))) :=
      ((continuous_id.mul continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun a' ha' => h1 a' ha')
  · -- the slope is at least every `θ < a` after every positive time
    have key : ∀ θ, 0 < θ → θ < a → ∀ η, 0 < η → α + η ≤ x → θ * (x - (α + η)) ≤ F x := by
      intro θ hθ0 hθa η hη hηx
      have hxβ := hx.2
      have hmid : α + η / 2 ∈ Icc α β := ⟨by linarith, by linarith⟩
      have hη' : α + η ∈ Icc α β := ⟨by linarith, by linarith⟩
      set γ := a ^ 2 - θ ^ 2 with hγ
      have hγ0 : 0 < γ := by rw [hγ]; nlinarith
      set M := 4 * θ / η with hM
      have hM0 : 0 < M := by positivity
      -- on `|g| ≤ θ` the derivative of `g` exceeds `M`
      have hbig : ∀ᶠ n in atTop, ∀ y ∈ Icc α β, |g n y| ≤ θ → M < G n y := by
        filter_upwards [hG, hh, hδ.eventually_lt_const (show 0 < γ / 2 by linarith),
          hδ.eventually_lt_const one_pos, hL.eventually_gt_atTop ((M + 1) / γ), hL.eventually_gt_atTop 0]
          with n h1 h2 h3 h4 h5 h6 y hy hgy
        have h7 := (abs_le.1 (h1 y hy)).1
        have h8 := (abs_le.1 (h2 y hy)).1
        have h9 : g n y ^ 2 ≤ θ ^ 2 := sq_le_sq' (abs_le.1 hgy).1 (abs_le.1 hgy).2
        have h10 : M + 1 < L n * γ := by rwa [div_lt_iff₀ hγ0] at h5
        have h11 : γ / 2 ≤ h n y - g n y ^ 2 := by rw [hγ] at h3 ⊢; linarith
        have h12 : L n * γ ≤ 2 * L n * (h n y - g n y ^ 2) := by nlinarith
        linarith
      -- shortly after `α` the velocity is at least `−θ`
      have hs : ∀ᶠ n in atTop, ∃ s ∈ Icc α (α + η / 2), -θ ≤ g n s := by
        have h1 : Tendsto (fun n => f n (α + η / 2) - f n α) atTop (𝓝 (F (α + η / 2) - F α)) := (hF _ hmid).sub (hF α hα)
        have h2 : -(θ * (η / 2)) < F (α + η / 2) - F α := by
          rw [hF0]; have := hFn _ hmid; have : 0 < θ * (η / 2) := by positivity
          linarith
        filter_upwards [h1.eventually_const_lt h2] with n h3
        by_contra hc
        push Not at hc
        have h4 := mvt_le (β := α + η / 2) (fun y hy => hf n y ⟨hy.1, hy.2.trans hmid.2⟩) (fun y hy => (hc y hy).le)
          (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
        linarith
      -- so it is at least `θ` after `α + η`
      have hgθ : ∀ᶠ n in atTop, ∀ y ∈ Icc (α + η) β, θ ≤ g n y := by
        filter_upwards [hbig, hs] with n h1 ⟨s, hs1, hs2⟩ y hy
        have hsub : ∀ y, s ≤ y → y ≤ β → y ∈ Icc α β := fun y h2 h3 => ⟨hs1.1.trans h2, h3⟩
        have hsβ : s + η / 2 ≤ β := by linarith [hs1.2]
        have h2 : θ ≤ g n (s + η / 2) := by
          have h3 := image_le_of_deriv_right_lt_deriv_boundary (f := fun y => -g n y) (f' := fun y => -G n y)
            (a := s) (b := s + η / 2) (B := fun y => θ - M * (y - s)) (B' := fun _ => -M)
            (fun y hy => (hg n y (hsub y hy.1 (hy.2.trans hsβ))).neg.continuousAt.continuousWithinAt)
            (fun y hy => (hg n y (hsub y hy.1 (hy.2.le.trans hsβ))).neg.hasDerivWithinAt)
            (by simp only [sub_self, mul_zero, sub_zero]; linarith)
            (fun y => by
              have := (((hasDerivAt_id' y).sub_const s).const_mul M).const_sub θ
              simpa using this)
            (fun y hy he => by
              have he' : g n y = M * (y - s) - θ := by linarith [he]
              have h4 : 0 ≤ M * (y - s) := mul_nonneg hM0.le (by linarith [hy.1])
              have h5 : M * (y - s) ≤ M * (η / 2) := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM0.le
              have h6 : M * (η / 2) = 2 * θ := by rw [hM]; field_simp; norm_num
              exact neg_lt_neg (h1 y (hsub y hy.1 (hy.2.le.trans hsβ)) (abs_le.2 ⟨by linarith, by linarith⟩)))
            (right_mem_Icc.2 (by linarith : s ≤ s + η / 2))
          have h6 : M * (η / 2) = 2 * θ := by rw [hM]; field_simp; norm_num
          have h7 : -g n (s + η / 2) ≤ θ - M * (s + η / 2 - s) := h3
          have h8 : M * (s + η / 2 - s) = M * (η / 2) := by ring
          linarith
        have h3 := image_le_of_deriv_right_lt_deriv_boundary (f := fun y => -g n y) (f' := fun y => -G n y)
          (a := s + η / 2) (b := β) (B := fun _ => -θ) (B' := fun _ => 0)
          (fun y hy => (hg n y (hsub y (by linarith [hy.1]) hy.2)).neg.continuousAt.continuousWithinAt)
          (fun y hy => (hg n y (hsub y (by linarith [hy.1]) hy.2.le)).neg.hasDerivWithinAt)
          (neg_le_neg h2) (fun y => hasDerivAt_const y _)
          (fun y hy he => by
            have he' : g n y = θ := by linarith [he]
            have := h1 y (hsub y (by linarith [hy.1]) hy.2.le) (abs_le.2 ⟨by linarith, by linarith⟩)
            linarith)
          (show y ∈ Icc (s + η / 2) β from ⟨by linarith [hs1.2, hy.1], hy.2⟩)
        linarith [show -g n y ≤ -θ from h3]
      have h1 : ∀ᶠ n in atTop, θ * (x - (α + η)) ≤ f n x - f n (α + η) := by
        filter_upwards [hgθ] with n h2
        exact mvt_ge (fun y hy => hf n y ⟨by linarith [hy.1], hy.2⟩) h2 (left_mem_Icc.2 hη'.2) ⟨hηx, hx.2⟩ hηx
      have h2 := ge_of_tendsto ((hF x hx).sub (hF _ hη')) h1
      linarith [hFn _ hη']
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0, zero_mul]; exact hFn x hx
    rcases hx.1.eq_or_lt with hx0 | hx0
    · rw [← hx0, sub_self, mul_zero]; exact hFn α hα
    -- let `η → 0`, then `θ → a`
    have h1 : ∀ θ, 0 < θ → θ < a → θ * (x - α) ≤ F x := by
      intro θ h0 h1
      have h2 : Tendsto (fun η => θ * (x - (α + η))) (𝓝[>] 0) (𝓝 (θ * (x - (α + 0)))) :=
        ((by fun_prop : Continuous fun η : ℝ => θ * (x - (α + η))).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at h2
      refine le_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hx0)] with η hη
      exact key θ h0 h1 η hη.1 (by linarith [hη.2])
    have h2 : Tendsto (fun θ => θ * (x - α)) (𝓝[<] a) (𝓝 (a * (x - α))) :=
      ((continuous_id.mul continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT ha0] with θ hθ
    exact h1 θ hθ.1 hθ.2

/-- **Reflection in a sharp wall, before the bounce.** -/
theorem wall_left (hαβ : α < β) (hf : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (f n) (g n x) x)
    (hg : ∀ n, ∀ x ∈ Icc α β, HasDerivAt (g n) (G n x) x) {L δ : ℕ → ℝ} {h : ℕ → ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hL : Tendsto L atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |G n x - 2 * L n * (h n x - g n x ^ 2)| ≤ δ n)
    (hh : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, |h n x - a ^ 2| ≤ δ n)
    (hge : ∀ᶠ n in atTop, ∀ x ∈ Icc α β, -δ n ≤ h n x - g n x ^ 2)
    (hF : ∀ x ∈ Icc α β, Tendsto (fun n => f n x) atTop (𝓝 (F x))) (hF0 : F β = 0) (hFn : ∀ x ∈ Icc α β, 0 ≤ F x)
    {x : ℝ} (hx : x ∈ Icc α β) : F x = a * (β - x) := by
  have hr : ∀ y ∈ Icc α β, α + β - y ∈ Icc α β := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hd : ∀ y : ℝ, HasDerivAt (fun y => α + β - y) (-1) y := fun y => by
    simpa using (hasDerivAt_id' y).const_sub (α + β)
  have h1 := wall_right (f := fun n y => f n (α + β - y)) (g := fun n y => -g n (α + β - y))
    (G := fun n y => G n (α + β - y)) (F := fun y => F (α + β - y)) (h := fun n y => h n (α + β - y)) hαβ
    (fun n y hy => ((hf n _ (hr y hy)).comp y (hd y)).congr_deriv (by ring))
    (fun n y hy => ((hg n _ (hr y hy)).comp y (hd y)).neg.congr_deriv (by ring)) ha hL hδ
    (hG.mono fun n hn y hy => by simpa using hn _ (hr y hy)) (hh.mono fun n hn y hy => hn _ (hr y hy))
    (hge.mono fun n hn y hy => by simpa using hn _ (hr y hy)) (fun y hy => hF _ (hr y hy))
    (by simpa using hF0) (fun y hy => hFn _ (hr y hy)) (hr x hx)
  simp only [sub_sub_cancel] at h1
  rw [h1]; ring

end

end RH.GravityLaw.BianchiNine
