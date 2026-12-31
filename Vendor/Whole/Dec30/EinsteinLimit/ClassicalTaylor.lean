import Vendor.Whole.Dec30.EinsteinLimit.Defs

/-!
# A Gowdy wave sampled on the lattice

`Z` is a wave map of the Gowdy metrics (`IsWave L T0 Z`), `T0 < σ`. On the times `[σ, τ]`:

* `IsWave.exists_bounds`: the heights are at least a `μ > 0`, and `Z_t`, `Z_θ`, `Z_θθ`, `Z_θθθ` are bounded by one `M ≥ 1`, for `θ ∈ [−L, 2L]`.
* **`IsWave.slopes`**: at a spacing `1/N ≤ L`, both one-sided slopes are `Z_θ` up to `M/N`, and the second difference is `Z_θθ` up to `2M/N`.
* `IsWave.next`, `IsWave.prev`: the value at the next and at the previous point of the lattice, with the period used at the ends.
* `IsWave.hasDerivAt_t`, `IsWave.hasDerivAt_tt`, `IsWave.continuousOn_tt`: the time derivatives at a fixed `θ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter

open scoped Topology

/-! ## 1. Taylor's formula with one bound -/

theorem norm_le_pow_succ {h h' : ℝ → ℂ} {a K : ℝ} {k : ℕ} (hK : 0 ≤ K) (h0 : h 0 = 0) (hd : ∀ s ∈ Icc (-a) a, HasDerivAt h (h' s) s) (hb : ∀ s ∈ Icc (-a) a,
    ‖h' s‖ ≤ K * |s| ^ k) {s : ℝ}
    (hs : s ∈ Icc (-a) a) : ‖h s‖ ≤ K * |s| ^ (k + 1) := by
  have ha : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hsub : uIcc 0 s ⊆ Icc (-a) a := (convex_Icc (-a) a).ordConnected.uIcc_subset ha hs
  have h1 := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h') (C := K * |s| ^ k) (fun x hx => (hd x (hsub hx)).hasDerivWithinAt) (fun x hx => by
    have h2 : |x| ≤ |s| := by simpa using abs_sub_left_of_mem_uIcc hx
    exact (hb x (hsub hx)).trans (by gcongr)) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at h1
  exact h1

section taylor

variable {g g1 g2 g3 : ℝ → ℂ} {a M : ℝ}

theorem taylor_one (hM : 0 ≤ M) (d2 : ∀ s ∈ Icc (-a) a, HasDerivAt g1 (g2 s) s) (hb : ∀ s ∈ Icc (-a) a, ‖g2 s‖ ≤ M) {s : ℝ} (hs : s ∈ Icc (-a) a) : ‖g1 s - g1 0‖ ≤ M * |s| ^ 1 :=
  norm_le_pow_succ (h := fun s => g1 s - g1 0) (k := 0) hM (sub_self _) (fun s hs => (d2 s hs).sub_const _) (fun s hs => by simpa using hb s hs) hs

theorem taylor_two (hM : 0 ≤ M) (d1 : ∀ s ∈ Icc (-a) a, HasDerivAt g (g1 s) s) (d2 : ∀ s ∈ Icc (-a) a, HasDerivAt g1 (g2 s) s) (hb : ∀ s ∈ Icc (-a) a, ‖g2 s‖ ≤ M) {s : ℝ}
    (hs : s ∈ Icc (-a) a) : ‖g s - g 0 - s * g1 0‖ ≤ M * |s| ^ 2 := by
  refine norm_le_pow_succ (h := fun s => g s - g 0 - s * g1 0) (h' := fun s => g1 s - g1 0) (k := 1) hM (by simp) (fun s hs => ?_) (fun s hs => taylor_one hM d2 hb hs) hs
  exact (((d1 s hs).sub_const _).sub ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (g1 0))).congr_deriv (by simp)

theorem taylor_cubic (hM : 0 ≤ M) (d1 : ∀ s ∈ Icc (-a) a, HasDerivAt g (g1 s) s) (d2 : ∀ s ∈ Icc (-a) a, HasDerivAt g1 (g2 s) s) (d3 : ∀ s ∈ Icc (-a) a, HasDerivAt g2 (g3 s) s)
    (hb : ∀ s ∈ Icc (-a) a, ‖g3 s‖ ≤ M) {s : ℝ} (hs : s ∈ Icc (-a) a) : ‖g s - g 0 - s * g1 0 - (s : ℂ) ^ 2 / 2 * g2 0‖ ≤ M * |s| ^ 3 := by
  refine norm_le_pow_succ (h := fun s => g s - g 0 - s * g1 0 - (s : ℂ) ^ 2 / 2 * g2 0) (h' := fun s => g1 s - g1 0 - s * g2 0) (k := 2) hM (by simp) (fun s hs => ?_)
    (fun s hs => taylor_two hM d2 d3 hb hs) hs
  have c1 := Complex.ofRealCLM.hasDerivAt (x := s)
  refine ((((d1 s hs).sub_const _).sub (c1.mul_const (g1 0))).sub (((c1.pow 2).div_const 2).mul_const (g2 0))).congr_deriv ?_
  simp

end taylor

/-! ## 2. The derivatives of the wave -/

theorem contDiffAt_dθ {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} {m k : WithTop ℕ∞} (h : ContDiffAt ℝ k Z r) (hm : m + 1 ≤ k) : ContDiffAt ℝ m (dθ Z) r :=
    (h.fderiv_right hm).clm_apply contDiffAt_const

theorem contDiffAt_dt {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} {m k : WithTop ℕ∞} (h : ContDiffAt ℝ k Z r) (hm : m + 1 ≤ k) : ContDiffAt ℝ m (dt Z) r :=
    (h.fderiv_right hm).clm_apply contDiffAt_const

theorem hasDerivAt_dθ {Z : ℝ × ℝ → ℂ} {t θ s : ℝ} (h : ContDiffAt ℝ 1 Z (t, θ + s)) : HasDerivAt (fun s => Z (t, θ + s)) (dθ Z (t, θ + s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t, θ + s)) ((0, 1) : ℝ × ℝ) s := (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).const_add θ)
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s h1

theorem hasDerivAt_dt {Z : ℝ × ℝ → ℂ} {t θ : ℝ} (h : ContDiffAt ℝ 1 Z (t, θ)) : HasDerivAt (fun t => Z (t, θ)) (dt Z (t, θ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t, θ)) ((1, 0) : ℝ × ℝ) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h1

namespace IsWave

variable {L T0 σ τ : ℝ} {Z : ℝ × ℝ → ℂ}

theorem smooth_θ (hZ : IsWave L T0 Z) {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 2 (dθ Z) r := contDiffAt_dθ (hZ.smooth r hr) (by norm_num)

theorem smooth_θθ (hZ : IsWave L T0 Z) {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 1 (dθ (dθ Z)) r := contDiffAt_dθ (hZ.smooth_θ hr) (by norm_num)

theorem smooth_θθθ (hZ : IsWave L T0 Z) {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 0 (dθ (dθ (dθ Z))) r := contDiffAt_dθ (hZ.smooth_θθ hr) (by norm_num)

theorem smooth_t (hZ : IsWave L T0 Z) {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 2 (dt Z) r := contDiffAt_dt (hZ.smooth r hr) (by norm_num)

theorem smooth_tt (hZ : IsWave L T0 Z) {r : ℝ × ℝ} (hr : T0 < r.1) : ContDiffAt ℝ 1 (dt (dt Z)) r := contDiffAt_dt (hZ.smooth_t hr) (by norm_num)

theorem hasDerivAt_t (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) (θ : ℝ) : HasDerivAt (fun t => Z (t, θ)) (dt Z (t, θ)) t := hasDerivAt_dt ((hZ.smooth (t, θ) ht).of_le
    (by norm_num))

theorem hasDerivAt_tt (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) (θ : ℝ) : HasDerivAt (fun t => dt Z (t, θ)) (dt (dt Z) (t, θ)) t := hasDerivAt_dt ((hZ.smooth_t (r := (t,
    θ)) ht).of_le (by norm_num))

theorem continuousOn_tt (hZ : IsWave L T0 Z) (hσ : T0 < σ) (θ : ℝ) : ContinuousOn (fun t => dt (dt Z) (t, θ)) (Icc σ τ) := fun t ht =>
  ((hZ.smooth_tt (r := (t, θ)) (hσ.trans_le ht.1)).continuousAt.comp (f := fun t : ℝ => (t, θ)) (by fun_prop)).continuousWithinAt

/-- **Bounds for the wave on a compact interval of times.** -/
theorem exists_bounds (hZ : IsWave L T0 Z) (hL : 0 < L) (hσ : T0 < σ) (hστ : σ ≤ τ) : ∃ μ M : ℝ, 0 < μ ∧ 1 ≤ M ∧ ∀ t ∈ Icc σ τ, ∀ θ ∈ Icc (-L) (2 * L),
    μ ≤ (Z (t, θ)).im ∧ ‖dt Z (t, θ)‖ ≤ M ∧ ‖dθ Z (t, θ)‖ ≤ M ∧ ‖dθ (dθ Z) (t, θ)‖ ≤ M ∧ ‖dθ (dθ (dθ Z)) (t, θ)‖ ≤ M := by
  set K := Icc σ τ ×ˢ Icc (-L) (2 * L) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKn : K.Nonempty := ⟨(σ, 0), left_mem_Icc.2 hστ, by linarith, by linarith⟩
  have hT : ∀ r ∈ K, T0 < r.1 := fun r hr => hσ.trans_le hr.1.1
  obtain ⟨r₀, hr₀, hmin⟩ := hKc.exists_isMinOn hKn (f := fun r => (Z r).im) (Complex.continuous_im.comp_continuousOn fun r hr => (hZ.smooth r
      (hT r hr)).continuousAt.continuousWithinAt)
  obtain ⟨M₁, h₁⟩ := hKc.exists_bound_of_continuousOn (f := dt Z) fun r hr => (hZ.smooth_t (hT r hr)).continuousAt.continuousWithinAt
  obtain ⟨M₂, h₂⟩ := hKc.exists_bound_of_continuousOn (f := dθ Z) fun r hr => (hZ.smooth_θ (hT r hr)).continuousAt.continuousWithinAt
  obtain ⟨M₃, h₃⟩ := hKc.exists_bound_of_continuousOn (f := dθ (dθ Z)) fun r hr => (hZ.smooth_θθ (hT r hr)).continuousAt.continuousWithinAt
  obtain ⟨M₄, h₄⟩ := hKc.exists_bound_of_continuousOn (f := dθ (dθ (dθ Z))) fun r hr => (hZ.smooth_θθθ (hT r hr)).continuousAt.continuousWithinAt
  have a₁ := abs_nonneg M₁; have a₂ := abs_nonneg M₂; have a₃ := abs_nonneg M₃; have a₄ := abs_nonneg M₄
  refine ⟨(Z r₀).im, 1 + |M₁| + |M₂| + |M₃| + |M₄|, hZ.upper r₀ (hT r₀ hr₀), by linarith, fun t ht θ hθ => ?_⟩
  have hr : (t, θ) ∈ K := ⟨ht, hθ⟩
  exact ⟨hmin hr, (h₁ _ hr).trans (by linarith [le_abs_self M₁]), (h₂ _ hr).trans (by linarith [le_abs_self M₂]), (h₃ _ hr).trans (by linarith [le_abs_self M₃]),
      (h₄ _ hr).trans (by linarith [le_abs_self M₄])⟩

/-- **The slopes and the second difference of the sampled wave.** -/
theorem slopes (hZ : IsWave L T0 Z) (hσ : T0 < σ) {M N : ℝ} (hM : 1 ≤ M) (hb : ∀ t ∈ Icc σ τ, ∀ θ ∈ Icc (-L) (2 * L), ‖dθ (dθ Z) (t, θ)‖ ≤ M ∧ ‖dθ (dθ (dθ Z)) (t, θ)‖ ≤ M)
    (hN : 0 < N) (hNL : 1 / N ≤ L) {t θ : ℝ} (ht : t ∈ Icc σ τ) (hθ : θ ∈ Icc 0 L) :
    ‖(N : ℂ) * (Z (t, θ + 1 / N) - Z (t, θ)) - dθ Z (t, θ)‖ ≤ M / N ∧ ‖(N : ℂ) * (Z (t, θ) - Z (t, θ + -(1 / N))) - dθ Z (t, θ)‖ ≤ M / N ∧
      ‖(N : ℂ) * ((N : ℂ) * (Z (t, θ + 1 / N) - Z (t, θ)) - (N : ℂ) * (Z (t, θ) - Z (t, θ + -(1 / N)))) - dθ (dθ Z) (t, θ)‖ ≤ 2 * M / N := by
  have hM0 : 0 ≤ M := by linarith
  have ha : 0 < 1 / N := by positivity
  have hT : T0 < t := hσ.trans_le ht.1
  have hin : ∀ s ∈ Icc (-(1 / N)) (1 / N), θ + s ∈ Icc (-L) (2 * L) := fun s hs => ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩
  have d1 : ∀ s ∈ Icc (-(1 / N)) (1 / N), HasDerivAt (fun s => Z (t, θ + s)) (dθ Z (t, θ + s)) s := fun s _ => hasDerivAt_dθ ((hZ.smooth (t, θ + s) hT).of_le (by norm_num))
  have d2 : ∀ s ∈ Icc (-(1 / N)) (1 / N), HasDerivAt (fun s => dθ Z (t, θ + s)) (dθ (dθ Z) (t, θ + s)) s := fun s _ => hasDerivAt_dθ ((hZ.smooth_θ (r := (t,
      θ + s)) hT).of_le (by norm_num))
  have d3 : ∀ s ∈ Icc (-(1 / N)) (1 / N), HasDerivAt (fun s => dθ (dθ Z) (t, θ + s)) (dθ (dθ (dθ Z)) (t, θ + s)) s := fun s _ => hasDerivAt_dθ (hZ.smooth_θθ (r := (t, θ + s)) hT)
  have p1 : 1 / N ∈ Icc (-(1 / N)) (1 / N) := ⟨by linarith, le_rfl⟩
  have p2 : -(1 / N) ∈ Icc (-(1 / N)) (1 / N) := ⟨le_rfl, by linarith⟩
  have t1 := taylor_two hM0 d1 d2 (fun s hs => (hb t ht _ (hin s hs)).1) p1
  have t2 := taylor_two hM0 d1 d2 (fun s hs => (hb t ht _ (hin s hs)).1) p2
  have c1 := taylor_cubic hM0 d1 d2 d3 (fun s hs => (hb t ht _ (hin s hs)).2) p1
  have c2 := taylor_cubic hM0 d1 d2 d3 (fun s hs => (hb t ht _ (hin s hs)).2) p2
  rw [add_zero] at t1 t2 c1 c2
  rw [abs_of_pos ha] at t1 c1
  rw [abs_neg, abs_of_pos ha] at t2 c2
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  have nN : ‖(N : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
  push_cast at t1 t2 c1 c2
  set Zp := Z (t, θ + 1 / N)
  set Zm := Z (t, θ + -(1 / N))
  set Z0 := Z (t, θ)
  set Z1 := dθ Z (t, θ)
  set Z2 := dθ (dθ Z) (t, θ)
  refine ⟨?_, ?_, ?_⟩
  · have e : (N : ℂ) * (Zp - Z0) - Z1 = N * (Zp - Z0 - 1 / N * Z1) := by field_simp
    rw [e, norm_mul, nN]
    calc _ ≤ N * (M * (1 / N) ^ 2) := by gcongr
      _ = _ := by field_simp
  · have e : (N : ℂ) * (Z0 - Zm) - Z1 = -(N * (Zm - Z0 - -(1 / N) * Z1)) := by field_simp; ring
    rw [e, norm_neg, norm_mul, nN]
    calc _ ≤ N * (M * (1 / N) ^ 2) := by gcongr
      _ = _ := by field_simp
  · have e : (N : ℂ) * ((N : ℂ) * (Zp - Z0) - (N : ℂ) * (Z0 - Zm)) - Z2 = (N : ℂ) ^ 2 * ((Zp - Z0 - 1 / N * Z1 - (1 / N) ^ 2 / 2 * Z2) + (Zm - Z0 - -(1 / N) * Z1 -
      (-(1 / N)) ^ 2 / 2 * Z2)) := by
      field_simp; ring
    rw [e, norm_mul, norm_pow, nN]
    calc _ ≤ N ^ 2 * (M * (1 / N) ^ 3 + M * (1 / N) ^ 3) := by gcongr; exact (norm_add_le _ _).trans (add_le_add c1 c2)
      _ = _ := by field_simp; ring

/-! ## 3. The neighbours on the circle -/

/-- The value at the next point. -/
theorem next (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) {n : ℕ} (j : Fin (n + 1)) : Z (t, (finRotate (n + 1) j : ℕ) * (L / (n + 1))) = Z (t, (j : ℕ) * (L / (n + 1)) + L /
    (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases eq_or_ne j (Fin.last n) with h | h
  · rw [h, finRotate_last, show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl, show (n : ℝ) * (L / (n + 1)) + L / (n + 1) = 0 + L by field_simp; ring, hZ.per t 0 ht]
    simp
  · rw [coe_finRotate_of_ne_last h]
    congr 2
    push_cast
    ring

/-- The value at the previous point. -/
theorem prev (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) {n : ℕ} (j : Fin (n + 1)) :
    Z (t, ((finRotate (n + 1)).symm j : ℕ) * (L / (n + 1))) = Z (t, (j : ℕ) * (L / (n + 1)) + -(L / (n + 1))) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ := (finRotate (n + 1)).surjective j
  rw [Equiv.symm_apply_apply]
  rcases eq_or_ne k (Fin.last n) with h | h
  · rw [h, finRotate_last, show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl, ← hZ.per t (((0 : Fin (n + 1)) : ℕ) * (L / (n + 1)) + -(L / (n + 1))) ht]
    congr 2
    simp
    field_simp
    ring
  · rw [coe_finRotate_of_ne_last h]
    congr 2
    push_cast
    ring

end IsWave

end RH.GravityLaw.EinsteinLimit
