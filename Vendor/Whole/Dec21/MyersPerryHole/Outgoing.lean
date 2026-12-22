import Vendor.Whole.Dec21.MyersPerryHole.Vacuum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Light escapes from outside the horizon

* `outgoing_null`: the vector with `v_t = F`, `v_z = c`, `v_w = (r/P) w − (a F/P) J w`, `F = (P^{m+1} + μ r)/(P^{m+1} − μ r)`,
  is null for the equal-spin metric.
* `escapes`: **if the horizon function `(s² + a²)^{m+1} − μ s` is positive for every `s ≥ r(p)`, a future-directed null curve
  goes from `p` to radius `R` for every `R ≥ r(p)`.** The curve is explicit: `r` is the parameter, `c = z/r` is constant, and
  `w` turns in all planes at once by the angle `−a ∫ F/P`.

On the proof path: the other half of `RH.MPHole.region_eq`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ} {x : Ix n → ℝ}

/-- `F(s) = ((s² + a²)^{m+1} + μ s)/((s² + a²)^{m+1} − μ s)`, the rate of `t` in `r` on an outgoing light ray. -/
noncomputable def Fr (m : ℕ) (μ a s : ℝ) : ℝ := ((s ^ 2 + a ^ 2) ^ (m + 1) + μ * s) / ((s ^ 2 + a ^ 2) ^ (m + 1) - μ * s)

/-- The outgoing vector at `x`. -/
noncomputable def outv (m : ℕ) (μ a : ℝ) (J : Matrix n n ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl 0 => Fr m μ a (rr a x)
  | Sum.inl 1 => cc a x
  | Sum.inr i => rr a x / PP a x * x (Sum.inr i) + -(a * Fr m μ a (rr a x) / PP a x) * jw J x i

/-- **The outgoing vector is null.** -/
theorem outgoing_null (hJ : IsRot J) (hx : x ∈ dom a) (hX : (rr a x ^ 2 + a ^ 2) ^ (m + 1) - μ * rr a x ≠ 0) :
    quad (mp m μ a J x) (outv m μ a J x) = 0 := by
  have hP := (PP_pos hx).ne'
  have hS := (SS_pos hx).ne'
  have hw := wsq_eq hx
  have hj := sum_jw_sq (x := x) hJ
  have hc := sum_w_jw (x := x) hJ
  set F := Fr m μ a (rr a x) with hF
  have hquad : quad (mp m μ a J x) (outv m μ a J x) = (∑ α, sgn α * (outv m μ a J x α * outv m μ a J x α))
      + HH m μ a x * (∑ α, kk a J α x * outv m μ a J x α) ^ 2 := by
    unfold quad mp
    have h : ∀ μ' ν, ks sgn (HH m μ a) (kk a J) x μ' ν * outv m μ a J x μ' * outv m μ a J x ν
        = (if μ' = ν then sgn μ' * (outv m μ a J x μ' * outv m μ a J x ν) else 0)
          + HH m μ a x * ((kk a J μ' x * outv m μ a J x μ') * (kk a J ν x * outv m μ a J x ν)) := by
      intro μ' ν
      rw [ks_apply]; split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  have h1 : ∑ l, outv m μ a J x (Sum.inr l) * outv m μ a J x (Sum.inr l)
      = (rr a x ^ 2 + a ^ 2 * F ^ 2) / PP a x ^ 2 * (PP a x * (1 - cc a x ^ 2)) := by
    have : ∑ l, outv m μ a J x (Sum.inr l) * outv m μ a J x (Sum.inr l)
        = (rr a x / PP a x) ^ 2 * (∑ i, x (Sum.inr i) ^ 2) + (a * F / PP a x) ^ 2 * (∑ i, jw J x i ^ 2)
          - 2 * (rr a x / PP a x) * (a * F / PP a x) * ∑ i, x (Sum.inr i) * jw J x i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [outv, ← hF]; ring
    rw [this, hj, hc, hw]; ring
  have h2 : ∑ l, kk a J (Sum.inr l) x * outv m μ a J x (Sum.inr l)
      = (rr a x ^ 2 - a ^ 2 * F) / PP a x ^ 2 * (PP a x * (1 - cc a x ^ 2)) := by
    have : ∑ l, kk a J (Sum.inr l) x * outv m μ a J x (Sum.inr l)
        = rr a x ^ 2 / PP a x ^ 2 * (∑ i, x (Sum.inr i) ^ 2) - a ^ 2 * F / PP a x ^ 2 * (∑ i, jw J x i ^ 2)
          + (rr a x * a / PP a x ^ 2 - rr a x * a * F / PP a x ^ 2) * ∑ i, x (Sum.inr i) * jw J x i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [outv, kk, ← hF]; ring
    rw [this, hj, hc, hw]; ring
  have h3 : ∑ α, kk a J α x * outv m μ a J x α = (1 + F) * SS a x / PP a x := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, h2]
    simp only [kk, outv, ← hF]
    field_simp; unfold SS PP; ring
  have h4 : ∑ α, sgn α * (outv m μ a J x α * outv m μ a J x α) = (1 - F ^ 2) * SS a x / PP a x := by
    rw [sum_ix, h1]
    simp only [outv, ← hF]
    field_simp; unfold SS PP; ring
  have hQ : (rr a x ^ 2 + a ^ 2) ^ (m + 1) = PP a x ^ m * PP a x := by rw [pow_succ]; rfl
  have hFX : F * (PP a x ^ m * PP a x - μ * rr a x) = PP a x ^ m * PP a x + μ * rr a x := by
    rw [hF]; unfold Fr
    rw [hQ] at hX ⊢
    exact div_mul_cancel₀ _ hX
  have hQ0 : PP a x ^ m ≠ 0 := pow_ne_zero m hP
  rw [hquad, h3, h4]
  unfold HH psi
  field_simp
  linear_combination (-(1 + F) * SS a x) * hFX

/-! ## The light ray -/

/-- The rate `F`, continued constantly below the starting radius. -/
noncomputable def Fc (m : ℕ) (μ a r0 s : ℝ) : ℝ := Fr m μ a (max s r0)

/-- The outgoing light ray from `p`, with parameter `s ≥ r0 = r(p)`. -/
noncomputable def ray (m : ℕ) (μ a : ℝ) (J : Matrix n n ℝ) (p : Ix n → ℝ) (s : ℝ) : Ix n → ℝ
  | Sum.inl 0 => p (Sum.inl 0) + ∫ u in (rr a p)..s, Fc m μ a (rr a p) u
  | Sum.inl 1 => s * cc a p
  | Sum.inr i => √((s ^ 2 + a ^ 2) / PP a p) *
      (Real.cos (-(a * ∫ u in (rr a p)..s, Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2))) * p (Sum.inr i)
        + Real.sin (-(a * ∫ u in (rr a p)..s, Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2))) * jw J p i)

section Ray

variable {p : Ix n → ℝ} (hp : p ∈ dom a) (hX : ∀ s, rr a p ≤ s → 0 < (s ^ 2 + a ^ 2) ^ (m + 1) - μ * s)
include hp hX

omit hp in
theorem continuous_Fc : Continuous (Fc m μ a (rr a p)) := by
  unfold Fc Fr
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => (hX _ (le_max_right _ _)).ne'

theorem ray_wsq (hJ : IsRot J) (s : ℝ) :
    ∑ i, ray m μ a J p s (Sum.inr i) ^ 2 = (s ^ 2 + a ^ 2) * (1 - cc a p ^ 2) := by
  have hP := PP_pos hp
  set θ := -(a * ∫ u in (rr a p)..s, Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2)) with hθ
  have h1 : √((s ^ 2 + a ^ 2) / PP a p) ^ 2 = (s ^ 2 + a ^ 2) / PP a p := Real.sq_sqrt (by positivity)
  have h2 : ∑ i, ray m μ a J p s (Sum.inr i) ^ 2 = √((s ^ 2 + a ^ 2) / PP a p) ^ 2 *
      (Real.cos θ ^ 2 * (∑ i, p (Sum.inr i) ^ 2) + Real.sin θ ^ 2 * (∑ i, jw J p i ^ 2)
        + 2 * Real.cos θ * Real.sin θ * ∑ i, p (Sum.inr i) * jw J p i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [ray, ← hθ]; ring
  rw [h2, h1, sum_jw_sq hJ, sum_w_jw hJ, wsq_eq hp]
  have h3 := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination (s ^ 2 + a ^ 2) * (1 - cc a p ^ 2) * PP a p * h3

theorem ray_rr (hJ : IsRot J) {s : ℝ} (hs : rr a p ≤ s) : rr a (ray m μ a J p s) = s := by
  have h0 : 0 < rr a p := hp
  refine rr_unique (h0.trans_le hs) ?_
  rw [ray_wsq hp hX hJ]; simp only [ray]; ring

theorem ray_mem (hJ : IsRot J) {s : ℝ} (hs : rr a p ≤ s) : ray m μ a J p s ∈ dom a := by
  have h0 : 0 < rr a p := hp
  show 0 < rr a (ray m μ a J p s)
  rw [ray_rr hp hX hJ hs]; exact h0.trans_le hs

theorem ray_cc (hJ : IsRot J) {s : ℝ} (hs : rr a p ≤ s) : cc a (ray m μ a J p s) = cc a p := by
  have h0 : 0 < rr a p := hp
  have : s ≠ 0 := (h0.trans_le hs).ne'
  unfold cc
  rw [ray_rr hp hX hJ hs]
  show s * cc a p / s = cc a p
  field_simp

omit hX in
theorem ray_start : ray m μ a J p (rr a p) = p := by
  have hP := (PP_pos hp).ne'
  funext α
  revert α
  refine forall_ix ?_ ?_ fun i => ?_
  · simp [ray]
  · simp only [ray]; exact (z_eq hp).symm
  · simp only [ray, intervalIntegral.integral_same, mul_zero, neg_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
      add_zero]
    rw [show rr a p ^ 2 + a ^ 2 = PP a p from rfl, div_self hP, Real.sqrt_one, one_mul]

omit hp hX in
theorem jw_ray (hJ : IsRot J) (c d l : ℝ) (y : Ix n → ℝ) (hy : ∀ i, y (Sum.inr i) = l * (c * p (Sum.inr i) + d * jw J p i))
    (i : n) : jw J y i = l * (c * jw J p i - d * p (Sum.inr i)) := by
  have h := sum_J_jw (x := p) hJ i
  have : jw J y i = l * (c * jw J p i + d * ∑ j, J i j * jw J p j) := by
    have h1 : ∀ j, J i j * y (Sum.inr j) = l * c * (J i j * p (Sum.inr j)) + l * d * (J i j * jw J p j) := fun j => by
      rw [hy]; ring
    show ∑ j, J i j * y (Sum.inr j) = _
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    show l * c * jw J p i + _ = _
    ring
  rw [this, h]; ring

/-- The velocity of the ray is the outgoing vector. -/
theorem ray_deriv (hJ : IsRot J) {s : ℝ} (hs : rr a p ≤ s) :
    HasDerivAt (ray m μ a J p) (outv m μ a J (ray m μ a J p s)) s := by
  have h0 : 0 < rr a p := hp
  have hs0 : 0 < s := h0.trans_le hs
  have hP := PP_pos hp
  have hF := continuous_Fc (m := m) (μ := μ) hX
  have hFs : Fc m μ a (rr a p) s = Fr m μ a s := by unfold Fc; rw [max_eq_left hs]
  have hG : ∀ u ∈ Icc (rr a p) s, u ^ 2 + a ^ 2 ≠ 0 := fun u hu => by
    have : 0 < u := h0.trans_le hu.1
    positivity
  rw [hasDerivAt_pi]
  refine forall_ix ?_ ?_ fun i => ?_
  · have h := (hF.integral_hasStrictDerivAt (rr a p) s).hasDerivAt.const_add (p (Sum.inl 0))
    simp only [outv, ray_rr hp hX hJ hs]
    rw [← hFs]; exact h
  · have h : HasDerivAt (fun s : ℝ => s * cc a p) (cc a p) s := by simpa using (hasDerivAt_id s).mul_const (cc a p)
    simp only [outv, ray_cc hp hX hJ hs]
    exact h
  · -- the angle
    set Θ : ℝ → ℝ := fun s => -(a * ∫ u in (rr a p)..s, Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2)) with hΘ
    have hΘd : HasDerivAt Θ (-(a * (Fr m μ a s / (s ^ 2 + a ^ 2)))) s := by
      have hcont : ContinuousOn (fun u => Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2)) (Ioi 0) := by
        refine hF.continuousOn.div (by fun_prop) fun u hu => ?_
        have : (0 : ℝ) < u := hu
        positivity
      have hI : IntervalIntegrable (fun u => Fc m μ a (rr a p) u / (u ^ 2 + a ^ 2)) MeasureTheory.volume (rr a p) s := by
        refine ContinuousOn.intervalIntegrable (hcont.mono ?_)
        rw [uIcc_of_le hs]; exact fun u hu => h0.trans_le hu.1
      have h := intervalIntegral.integral_hasDerivAt_right hI
        (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs0) (hcont.continuousAt (Ioi_mem_nhds hs0))
      rw [hFs] at h
      exact (h.const_mul a).neg
    have hl : HasDerivAt (fun s => √((s ^ 2 + a ^ 2) / PP a p)) (s / (s ^ 2 + a ^ 2) * √((s ^ 2 + a ^ 2) / PP a p)) s := by
      have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 + a ^ 2) / PP a p) (2 * s / PP a p) s := by
        simpa using (((hasDerivAt_pow 2 s).add_const (a ^ 2)).div_const (PP a p))
      have h2 : (s ^ 2 + a ^ 2) / PP a p ≠ 0 := by positivity
      refine (h1.sqrt h2).congr_deriv ?_
      have h3 : √((s ^ 2 + a ^ 2) / PP a p) ^ 2 = (s ^ 2 + a ^ 2) / PP a p := Real.sq_sqrt (by positivity)
      have h4 : √((s ^ 2 + a ^ 2) / PP a p) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have h5 : s ^ 2 + a ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff (by positivity)]
      have h6 : s / (s ^ 2 + a ^ 2) * √((s ^ 2 + a ^ 2) / PP a p) * (2 * √((s ^ 2 + a ^ 2) / PP a p))
          = 2 * s / (s ^ 2 + a ^ 2) * √((s ^ 2 + a ^ 2) / PP a p) ^ 2 := by ring
      rw [h6, h3]; field_simp
    have h := hl.fun_mul ((hΘd.cos.mul_const (p (Sum.inr i))).fun_add (hΘd.sin.mul_const (jw J p i)))
    have hri : ray m μ a J p s (Sum.inr i) = √((s ^ 2 + a ^ 2) / PP a p) *
        (Real.cos (Θ s) * p (Sum.inr i) + Real.sin (Θ s) * jw J p i) := rfl
    have hjw := jw_ray (p := p) hJ (Real.cos (Θ s)) (Real.sin (Θ s)) (√((s ^ 2 + a ^ 2) / PP a p)) (ray m μ a J p s)
      (fun i => rfl) i
    have hPs : PP a (ray m μ a J p s) = s ^ 2 + a ^ 2 := by unfold PP; rw [ray_rr hp hX hJ hs]
    refine h.congr_deriv ?_
    simp only [outv, hPs, ray_rr hp hX hJ hs, hjw, hri]
    ring

omit hp in
theorem Fr_pos (hμ : 0 ≤ μ) (h0 : 0 < rr a p) {s : ℝ} (hs : rr a p ≤ s) : 0 < Fr m μ a s := by
  have hs0 : 0 < s := h0.trans_le hs
  exact div_pos (by positivity) (hX s hs)

/-- The outgoing light ray is a future-directed causal curve from `p` to its point at radius `R`. -/
theorem ray_reaches (hJ : IsRot J) (hμ : 0 ≤ μ) {R : ℝ} (hR : rr a p ≤ R) :
    Reaches (mp m μ a J) (dom a) p (ray m μ a J p R) := by
  have h0 : 0 < rr a p := hp
  have hle : ∀ s ∈ Icc 0 (R - rr a p), rr a p ≤ rr a p + s := fun s hs => le_add_of_nonneg_right hs.1
  have hcomp : ∀ s ∈ Icc 0 (R - rr a p), HasDerivAt (fun s => ray m μ a J p (rr a p + s))
      (outv m μ a J (ray m μ a J p (rr a p + s))) s := by
    intro s hs
    have h := ray_deriv (m := m) hp hX hJ (hle s hs)
    exact h.comp_const_add (rr a p) s
  refine ⟨fun s => ray m μ a J p (rr a p + s), fun s => outv m μ a J (ray m μ a J p (rr a p + s)),
    R - rr a p, sub_nonneg.2 hR, ?_, ?_, ?_⟩
  · refine ⟨fun s hs => ray_mem hp hX hJ (hle s hs), fun s hs => (hcomp s hs).hasDerivWithinAt, ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · have hc : ContinuousOn (fun s => ray m μ a J p (rr a p + s)) (Icc 0 (R - rr a p)) :=
        fun s hs => (hcomp s hs).continuousAt.continuousWithinAt
      have hFr : ContinuousOn (fun s => Fr m μ a (rr a p + s)) (Icc 0 (R - rr a p)) := by
        unfold Fr
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (hX _ (hle s hs)).ne'
      have hPne : ∀ s ∈ Icc 0 (R - rr a p), (rr a p + s) ^ 2 + a ^ 2 ≠ 0 := fun s hs => by
        have : 0 < rr a p + s := h0.trans_le (hle s hs)
        positivity
      rw [continuousOn_pi]
      refine forall_ix ?_ ?_ fun i => ?_
      · exact hFr.congr fun s hs => by simp only [outv, ray_rr hp hX hJ (hle s hs)]
      · exact (continuousOn_const (c := cc a p)).congr fun s hs => by simp only [outv, ray_cc hp hX hJ (hle s hs)]
      · have hw : ContinuousOn (fun s => ray m μ a J p (rr a p + s) (Sum.inr i)) (Icc 0 (R - rr a p)) :=
          (continuous_apply (Sum.inr i)).comp_continuousOn hc
        have hj : ContinuousOn (fun s => jw J (ray m μ a J p (rr a p + s)) i) (Icc 0 (R - rr a p)) := by
          unfold jw
          exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((continuous_apply (Sum.inr j)).comp_continuousOn hc)
        have h1 : ContinuousOn (fun s => (rr a p + s) / ((rr a p + s) ^ 2 + a ^ 2) * ray m μ a J p (rr a p + s) (Sum.inr i)
            + -(a * Fr m μ a (rr a p + s) / ((rr a p + s) ^ 2 + a ^ 2)) * jw J (ray m μ a J p (rr a p + s)) i)
            (Icc 0 (R - rr a p)) :=
          ((ContinuousOn.div (by fun_prop) (by fun_prop) hPne).mul hw).add
            (((continuousOn_const.mul hFr).div (by fun_prop) hPne).neg.mul hj)
        exact h1.congr fun s hs => by simp only [outv, PP, ray_rr hp hX hJ (hle s hs)]
    · refine (outgoing_null hJ (ray_mem hp hX hJ (hle s hs)) ?_).le
      rw [ray_rr hp hX hJ (hle s hs)]; exact (hX _ (hle s hs)).ne'
    · simp only [outv, ray_rr hp hX hJ (hle s hs)]
      exact Fr_pos hX hμ h0 (hle s hs)
  · simp only [add_zero]; exact ray_start hp
  · simp only [add_sub_cancel]

/-- **Light escapes**: from `p` a future-directed null curve reaches radius `R`, for every `R ≥ r(p)`. -/
theorem escapes (hJ : IsRot J) (hμ : 0 ≤ μ) {R : ℝ} (hR : rr a p ≤ R) :
    ∃ q, Reaches (mp m μ a J) (dom a) p q ∧ rr a q = R :=
  ⟨ray m μ a J p R, ray_reaches hp hX hJ hμ hR, ray_rr hp hX hJ hR⟩

end Ray

end RH.MPHole
