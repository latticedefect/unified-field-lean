import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Dec25.HurwitzGauge.SymmetricGap

/-!
# The stretching inequality on a compact operator: a ratio carried along a path

Tom, 2026-12-25: "Go straight to 4D. Try it on the 4D transfer step at strong coupling; skip the 2D case".

`RH.IndexFlow.gap_of_stretch_bound` is finite-dimensional. Here `T` is a path of positive compact symmetric operators on a real Hilbert
space.

* `form_lt_off_level`: off the eigenvectors at a level the form stays strictly below it. `uniform_on_level`: on them a strict bound is
  uniform.
* **`form_right`**: if every eigenvector exactly at the threshold `r λ` is stretched less than the threshold grows, then just after `s` the
  form off the vacuum is still below the threshold.
* **`ratio_of_path`**: so `HasRatio (T a) (r a)` gives `HasRatio (T b) (r b)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MagneticPath

open Filter Topology Set RH.TransferOperator RH.HurwitzGauge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Forms -/

theorem form_le (B : H →L[ℝ] H) (f : H) : |inner ℝ f (B f)| ≤ ‖B‖ * ‖f‖ ^ 2 :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (B.le_opNorm f) (norm_nonneg f)).trans (le_of_eq (by ring)))

theorem cross_le (B : H →L[ℝ] H) (f g : H) : |inner ℝ f (B g)| ≤ ‖B‖ * (‖f‖ * ‖g‖) :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (B.le_opNorm g) (norm_nonneg f)).trans (le_of_eq (by ring)))

/-- **Two eigenvectors above a level meet every hyperplane.** If the form of `T` is at most `m ‖f‖²` on the vectors orthogonal to
`Ω`, a second eigenvalue of `T` is at most `m`. -/
theorem second_le {T : H →L[ℝ] H} {Ω Ω' η : H} {lam κ m : ℝ} (hm : ∀ f, inner ℝ Ω f = 0 → inner ℝ f (T f) ≤ m * ‖f‖ ^ 2)
    (hΩ1 : ‖Ω'‖ = 1) (hη1 : ‖η‖ = 1) (hΩ : T Ω' = lam • Ω') (hη : T η = κ • η) (ho : inner ℝ Ω' η = 0) (hκ : κ ≤ lam) : κ ≤ m := by
  have ho' : inner ℝ η Ω' = 0 := by rw [real_inner_comm]; exact ho
  have e1 : inner ℝ Ω' Ω' = 1 := by rw [real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have e2 : inner ℝ η η = 1 := by rw [real_inner_self_eq_norm_sq, hη1]; norm_num
  set p := inner ℝ Ω Ω' with hp
  set q := inner ℝ Ω η with hq
  by_cases h0 : q = 0
  · have h := hm η h0
    rw [hη, inner_smul_right, e2, hη1] at h
    linarith
  · have h := hm (q • Ω' - p • η) (by rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring)
    have hn : ‖q • Ω' - p • η‖ ^ 2 = q ^ 2 + p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, e2, ho, ho', RCLike.conj_to_real]
      ring
    have hf : inner ℝ (q • Ω' - p • η) (T (q • Ω' - p • η)) = q ^ 2 * lam + p ^ 2 * κ := by
      rw [map_sub, map_smul, map_smul, hΩ, hη]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, e2, ho, ho', RCLike.conj_to_real]
      ring
    rw [hn, hf] at h
    have hq2 : 0 < q ^ 2 := by positivity
    have hs : 0 < q ^ 2 + p ^ 2 := by positivity
    have : κ * (q ^ 2 + p ^ 2) ≤ m * (q ^ 2 + p ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hs

/-! ## Around one level of a compact step -/

/-- **Off the level itself the form stays strictly below it.** For a compact symmetric `T` with `‖T f‖ ≤ w ‖f‖` off `Ω`, the form is at
most `w₁ ‖g‖²`, `w₁ < w`, on the vectors orthogonal to `Ω` and to every eigenvector at the level `w`. -/
theorem form_lt_off_level {T : H →L[ℝ] H} (hc : IsCompactOperator T) {Ω : H} {w : ℝ} (hw : 0 < w)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ w * ‖f‖) :
    ∃ w₁ < w, ∀ g, inner ℝ Ω g = 0 → (∀ k, inner ℝ Ω k = 0 → T k = w • k → inner ℝ k g = 0) →
      inner ℝ g (T g) ≤ w₁ * ‖g‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ n : ℕ, ∃ g : H, ‖g‖ = 1 ∧ inner ℝ Ω g = 0 ∧ (∀ k, inner ℝ Ω k = 0 → T k = w • k → inner ℝ k g = 0) ∧
      w - 1 / ((n : ℝ) + 1) < inner ℝ g (T g) := fun n => by
    have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨g, h1, h2, h3⟩ := hcon (w - 1 / ((n : ℝ) + 1)) (by linarith)
    have hg : g ≠ 0 := by rintro rfl; simp at h3
    have hg' : 0 < ‖g‖ := norm_pos_iff.2 hg
    refine ⟨(‖g‖⁻¹ : ℝ) • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg'.ne'], ?_, fun k hk1 hk2 => ?_, ?_⟩
    · rw [inner_smul_right, h1, mul_zero]
    · rw [inner_smul_right, h2 k hk1 hk2, mul_zero]
    · rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have : ‖g‖⁻¹ * (‖g‖⁻¹ * inner ℝ g (T g)) = inner ℝ g (T g) / ‖g‖ ^ 2 := by field_simp
      rw [this, lt_div_iff₀ (by positivity)]
      exact h3
  choose g hg1 hgΩ hgK hgT using hex
  have hQ : IsCompact (closure (T '' Metric.closedBall 0 1)) := hc.isCompact_closure_image_closedBall 1
  obtain ⟨h, -, φ, hφ, hlim⟩ := hQ.tendsto_subseq fun n => subset_closure ⟨g n, by simp [hg1 n], rfl⟩
  -- `T g_n - w g_n` tends to zero
  have hz : Tendsto (fun n => T (g (φ n)) - w • g (φ n)) atTop (𝓝 0) := by
    have hb : ∀ n, ‖T (g n) - w • g n‖ ^ 2 ≤ 2 * w * (1 / ((n : ℝ) + 1)) := fun n => by
      have h1 := hf (g n) (hgΩ n)
      rw [hg1, mul_one] at h1
      have h2 : ‖T (g n) - w • g n‖ ^ 2 = ‖T (g n)‖ ^ 2 - 2 * (w * inner ℝ (g n) (T (g n))) + w ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, hg1, Real.norm_eq_abs, mul_one, sq_abs]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 := mul_lt_mul_of_pos_left (hgT n) hw
      rw [h2]; nlinarith
    have hlim0 : Tendsto (fun n : ℕ => 2 * w * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using this.const_mul (2 * w)
    have hsq : Tendsto (fun n => ‖T (g (φ n)) - w • g (φ n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => hb (φ n)) hlim0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hsq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  have hg : Tendsto (fun n => g (φ n)) atTop (𝓝 (w⁻¹ • h)) := by
    have h1 := (hlim.sub hz).const_smul w⁻¹
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, sub_sub_cancel]
    rw [smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  set u := w⁻¹ • h with hu
  have hu1 : ‖u‖ = 1 := tendsto_nhds_unique (hg.norm) (by simp [hg1])
  have huΩ : inner ℝ Ω u = 0 := tendsto_nhds_unique (tendsto_const_nhds.inner hg) (by simp [hgΩ])
  have hTu : T u = w • u := by
    have h1 : Tendsto (fun n => T (g (φ n))) atTop (𝓝 (T u)) := (T.continuous.tendsto u).comp hg
    rw [tendsto_nhds_unique h1 hlim, hu, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  have huu : inner ℝ u u = 0 := tendsto_nhds_unique (tendsto_const_nhds.inner hg) (by simp [hgK _ u huΩ hTu])
  rw [real_inner_self_eq_norm_sq, hu1] at huu
  norm_num at huu

/-- On the eigenvectors at a level `w > 0` of a compact step a strict bound of a form is uniform. -/
theorem uniform_on_level {T D : H →L[ℝ] H} (hc : IsCompactOperator T) {Ω : H} {w : ℝ} (hw : 0 < w) {w' : ℝ}
    (hlt : ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → T k = w • k → inner ℝ k (D k) < w') :
    ∃ c > 0, ∀ k, inner ℝ Ω k = 0 → T k = w • k → inner ℝ k (D k) ≤ (w' - c) * ‖k‖ ^ 2 := by
  set S : Set H := {k | ‖k‖ = 1 ∧ inner ℝ Ω k = 0 ∧ T k = w • k} with hS
  have hSc : IsCompact S := by
    have hQ : IsCompact ((fun x : H => w⁻¹ • x) '' closure (T '' Metric.closedBall 0 1)) :=
      (hc.isCompact_closure_image_closedBall 1).image (continuous_const_smul _)
    refine hQ.of_isClosed_subset ?_ fun k hk => ?_
    · exact (isClosed_eq continuous_norm continuous_const).inter
        ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq T.continuous (continuous_const_smul _)))
    · refine ⟨T k, subset_closure ⟨k, by simp [hk.1], rfl⟩, ?_⟩
      show w⁻¹ • T k = k
      rw [hk.2.2, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  obtain ⟨c, hc0, hcb⟩ := hSc.exists_forall_le' (f := fun k => w' - inner ℝ k (D k)) (a := 0)
    (continuous_const.sub (continuous_id.inner D.continuous)).continuousOn fun k hk => sub_pos.2 (hlt k hk.1 hk.2.1 hk.2.2)
  refine ⟨c, hc0, fun k h1 h2 => ?_⟩
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
  have h3 := hcb ((‖k‖⁻¹ : ℝ) • k) ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk'.ne'],
    by rw [inner_smul_right, h1, mul_zero], by rw [map_smul, h2, smul_comm]⟩
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h3
  have h4 : ‖k‖⁻¹ * (‖k‖⁻¹ * inner ℝ k (D k)) = inner ℝ k (D k) / ‖k‖ ^ 2 := by field_simp
  rw [h4, le_sub_comm, div_le_iff₀ (by positivity)] at h3
  exact h3

/-! ## One step to the right -/

theorem ev_small (s A : ℝ) {B : ℝ} (hB : 0 < B) : ∀ᶠ t in 𝓝[>] s, (t - s) * A < B := by
  have h : Tendsto (fun t => (t - s) * A) (𝓝 s) (𝓝 ((s - s) * A)) := (tendsto_id.sub_const s).mul_const A
  rw [sub_self, zero_mul] at h
  exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds hB))

/-- The elementary inequality behind `form_right`. -/
theorem quad_nonneg {x y A B E : ℝ} (hA : 0 < A) (hE : E ^ 2 ≤ A * B) : 0 ≤ A * x ^ 2 + B * y ^ 2 - 2 * E * (x * y) := by
  have h : A * (A * x ^ 2 + B * y ^ 2 - 2 * E * (x * y)) = (A * x - E * y) ^ 2 + (A * B - E ^ 2) * y ^ 2 := by ring
  have h2 : 0 ≤ A * (A * x ^ 2 + B * y ^ 2 - 2 * E * (x * y)) := by
    rw [h]; have := mul_nonneg (sub_nonneg.2 hE) (sq_nonneg y); positivity
  exact nonneg_of_mul_nonneg_right h2 hA

theorem threshold_real {h ε lam rs r' d c rt X : ℝ} (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrt : rs + h * r' - ε * h ≤ rt) (hX : lam + h * d - ε * h ≤ X) (h4 : h * ((|r'| + 1) * (|d| + 1)) < c / 4)
    (h7 : h * (|d| + 1) < lam) (h8 : h * (|r'| + 1) < rs) (hε2 : ε * (lam + rs + 1) ≤ c / 4) :
    rs * lam + h * (r' * lam + rs * d) - h * (c / 2) + ε * h ≤ rt * X := by
  have hu : |h * r' - ε * h| ≤ h * (|r'| + 1) := by
    have h1 : |h * r'| = h * |r'| := by rw [abs_mul, abs_of_pos hh]
    have h2 : |ε * h| = ε * h := abs_of_pos (mul_pos hε0 hh)
    have h3 := abs_sub (h * r') (ε * h)
    rw [h1, h2] at h3
    have h5 : ε * h ≤ 1 * h := mul_le_mul_of_nonneg_right hε1 hh.le
    linarith
  have hv : |h * d - ε * h| ≤ h * (|d| + 1) := by
    have h1 : |h * d| = h * |d| := by rw [abs_mul, abs_of_pos hh]
    have h2 : |ε * h| = ε * h := abs_of_pos (mul_pos hε0 hh)
    have h3 := abs_sub (h * d) (ε * h)
    rw [h1, h2] at h3
    have h5 : ε * h ≤ 1 * h := mul_le_mul_of_nonneg_right hε1 hh.le
    linarith
  set u := h * r' - ε * h with hudef
  set v := h * d - ε * h with hvdef
  have hA : 0 < rs + u := by linarith [neg_abs_le u]
  have hB : 0 < lam + v := by linarith [neg_abs_le v]
  have h1 : (rs + u) * (lam + v) ≤ rt * X :=
    mul_le_mul (by linarith) (by linarith) hB.le (by linarith)
  have h2 : -(h * (c / 4)) ≤ u * v := by
    have h3 := mul_le_mul hu hv (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h3
    have h5 : h * (|r'| + 1) * (h * (|d| + 1)) = h * (h * ((|r'| + 1) * (|d| + 1))) := by ring
    have h6 := mul_le_mul_of_nonneg_left h4.le hh.le
    linarith [neg_abs_le (u * v)]
  have h3 := mul_le_mul_of_nonneg_left hε2 hh.le
  have e : (rs + u) * (lam + v) = rs * lam + h * (r' * lam + rs * d) - (h * (ε * (lam + rs + 1)) - ε * h) + u * v := by
    rw [hudef, hvdef]; ring
  linarith

theorem split_real {x y w w₁ w' c E h ε : ℝ} (hh : 0 < h) (hc : 0 < c) (h5 : h * (E + |w'| + c + 1) < (w - w₁) / 2) (hE : 0 ≤ E)
    (h6 : h * (E ^ 2 * 4) < c * (w - w₁)) :
    (w * x ^ 2 + w₁ * y ^ 2) + h * ((w' - c) * x ^ 2 + 2 * E * (x * y) + E * y ^ 2) + ε * h * (x ^ 2 + y ^ 2) ≤
      (w + h * w' - h * (c / 2) + ε * h) * (x ^ 2 + y ^ 2) := by
  have hq := quad_nonneg (x := x) (y := y) (A := h * (c / 2)) (B := (w - w₁) / 2) (E := h * E) (by positivity) (by
    have := mul_le_mul_of_nonneg_left h6.le hh.le
    nlinarith)
  have h1 : h * (-|w'|) ≤ h * w' := mul_le_mul_of_nonneg_left (neg_abs_le w') hh.le
  have hB : (w - w₁) / 2 ≤ w - w₁ + h * w' - h * (c / 2) - h * E := by
    have h2 : 0 < h * c := mul_pos hh hc
    have e : h * (E + |w'| + c + 1) = h * E + h * |w'| + h * c + h := by ring
    rw [e] at h5
    linarith
  have hBy := mul_le_mul_of_nonneg_right hB (sq_nonneg y)
  have e : (w + h * w' - h * (c / 2) + ε * h) * (x ^ 2 + y ^ 2) -
      ((w * x ^ 2 + w₁ * y ^ 2) + h * ((w' - c) * x ^ 2 + 2 * E * (x * y) + E * y ^ 2) + ε * h * (x ^ 2 + y ^ 2)) =
      (h * (c / 2) * x ^ 2 + (w - w₁) / 2 * y ^ 2 - 2 * (h * E) * (x * y)) +
        ((w - w₁ + h * w' - h * (c / 2) - h * E) * y ^ 2 - (w - w₁) / 2 * y ^ 2) := by ring
  linarith

variable [CompleteSpace H]

/-- **Just after `s` the form off `Ω` is still below the moving threshold**, if every eigenvector at the threshold is stretched less than
the threshold grows. -/
theorem form_right {T : ℝ → H →L[ℝ] H} {D : H →L[ℝ] H} {r : ℝ → ℝ} {r' s lam : ℝ} {Ω : H} (hc : IsCompactOperator (T s))
    (hs : ((T s : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric) (hd : HasDerivWithinAt T D (Ioi s) s) (hr : HasDerivWithinAt r r' (Ioi s) s)
    (hr0 : 0 < r s) (hl : 0 < lam) (hΩ1 : ‖Ω‖ = 1) (hΩ : T s Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T s f‖ ≤ r s * lam * ‖f‖)
    (hmag : ∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → T s k = (r s * lam) • k →
      inner ℝ k (D k) < r' * lam + r s * inner ℝ Ω (D Ω)) :
    ∀ᶠ t in 𝓝[>] s, ∀ f, inner ℝ Ω f = 0 → inner ℝ f (T t f) ≤ r t * inner ℝ Ω (T t Ω) * ‖f‖ ^ 2 := by
  set w := r s * lam with hwdef
  have hw : 0 < w := mul_pos hr0 hl
  set d := inner ℝ Ω (D Ω) with hdd
  set w' := r' * lam + r s * d with hw'
  obtain ⟨w₁, hw1, hoff⟩ := form_lt_off_level hc hw hf
  obtain ⟨c, hc0, hon⟩ := uniform_on_level hc hw hmag
  -- the splitting at the level
  set K : Submodule ℝ H :=
    { carrier := {k | inner ℝ Ω k = 0 ∧ T s k = w • k}
      add_mem' := fun {x y} hx hy => ⟨by rw [inner_add_right, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, smul_add]⟩
      zero_mem' := ⟨inner_zero_right _, by simp⟩
      smul_mem' := fun a x hx => ⟨by rw [inner_smul_right, hx.1, mul_zero], by rw [map_smul, hx.2, smul_comm]⟩ } with hK
  have hKcl : IsClosed (K : Set H) :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      (isClosed_eq (T s).continuous (continuous_const_smul _))
  have : CompleteSpace K := hKcl.completeSpace_coe
  set ε := min 1 (c / (4 * (lam + r s + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (lam + r s + 1) ≤ c / 4 := by
    have h1 : ε ≤ c / (4 * (lam + r s + 1)) := min_le_right _ _
    calc ε * (lam + r s + 1) ≤ c / (4 * (lam + r s + 1)) * (lam + r s + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c / 4 := by field_simp
  have hT0 : ∀ᶠ t in 𝓝[>] s, ‖T t - T s - (t - s) • D‖ ≤ ε * ‖t - s‖ := (hasDerivWithinAt_iff_isLittleO.1 hd).def hε0
  have hR0 : ∀ᶠ t in 𝓝[>] s, ‖r t - r s - (t - s) • r'‖ ≤ ε * ‖t - s‖ := (hasDerivWithinAt_iff_isLittleO.1 hr).def hε0
  have hgap : 0 < w - w₁ := sub_pos.2 hw1
  filter_upwards [hT0, hR0, self_mem_nhdsWithin, ev_small s ((|r'| + 1) * (|d| + 1)) (by positivity : 0 < c / 4),
    ev_small s (‖D‖ + |w'| + c + 1) (by positivity : 0 < (w - w₁) / 2),
    ev_small s (‖D‖ ^ 2 * 4) (by positivity : 0 < c * (w - w₁)), ev_small s (|d| + 1) hl,
    ev_small s (|r'| + 1) hr0] with t h1 h2 h3 h4 h5 h6 h7 h8
  intro f hfΩ
  set h := t - s with hh
  have hh0 : 0 < h := sub_pos.2 h3
  rw [Real.norm_of_nonneg hh0.le] at h1 h2
  rw [Real.norm_eq_abs, smul_eq_mul] at h2
  set E := T t - T s - h • D with hE
  have hTt : ∀ x, T t x = T s x + h • D x + E x := fun x => by
    simp only [hE, sub_apply, smul_apply]; abel
  have hEΩ := abs_le.1 (form_le E Ω)
  rw [hΩ1, one_pow, mul_one] at hEΩ
  have hvac : lam + h * d - ε * h ≤ inner ℝ Ω (T t Ω) := by
    rw [hTt, inner_add_right, inner_add_right, inner_smul_right, hΩ, inner_smul_right, real_inner_self_eq_norm_sq, hΩ1]
    linarith [hEΩ.1]
  have hthr : w + h * w' - h * (c / 2) + ε * h ≤ r t * inner ℝ Ω (T t Ω) :=
    threshold_real hh0 hε0 hε1 (by linarith [(abs_le.1 h2).1]) hvac h4 h7 h8 hε2
  -- the form of `f = k + g`
  obtain ⟨k, hk, g, hg, hfe⟩ := K.exists_add_mem_mem_orthogonal f
  have hkg : inner ℝ k g = 0 := hg k hk
  have hgk : inner ℝ g k = 0 := by rw [real_inner_comm]; exact hkg
  have hgΩ : inner ℝ Ω g = 0 := by
    have : inner ℝ Ω f = inner ℝ Ω k + inner ℝ Ω g := by rw [hfe, inner_add_right]
    rw [hfΩ, hk.1, zero_add] at this; exact this.symm
  have hn : ‖f‖ ^ 2 = ‖k‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [hfe, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hkg, hgk, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]; ring
  have hTf : inner ℝ f (T s f) ≤ w * ‖k‖ ^ 2 + w₁ * ‖g‖ ^ 2 := by
    have hkTg : inner ℝ k (T s g) = 0 := by
      have := hs k g
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hk.2, inner_smul_left, hkg, mul_zero]
    have h8 := hoff g hgΩ fun k' h1' h2' => hg k' ⟨h1', h2'⟩
    rw [hfe, map_add, inner_add_left, inner_add_right, inner_add_right, hk.2, inner_smul_right, inner_smul_right, hkTg, hgk,
      real_inner_self_eq_norm_sq]
    linarith
  have hDf : inner ℝ f (D f) ≤ (w' - c) * ‖k‖ ^ 2 + 2 * ‖D‖ * (‖k‖ * ‖g‖) + ‖D‖ * ‖g‖ ^ 2 := by
    have h8 := hon k hk.1 hk.2
    have h9 := (le_abs_self _).trans (cross_le D k g)
    have h10 := (le_abs_self _).trans (cross_le D g k)
    have h11 := (le_abs_self _).trans (form_le D g)
    rw [mul_comm ‖g‖ ‖k‖] at h10
    rw [hfe, map_add, inner_add_left, inner_add_right, inner_add_right]
    linarith
  have hEf : inner ℝ f (E f) ≤ ε * h * ‖f‖ ^ 2 :=
    ((le_abs_self _).trans (form_le E f)).trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have hlhs : inner ℝ f (T t f) ≤ (w * ‖k‖ ^ 2 + w₁ * ‖g‖ ^ 2) +
      h * ((w' - c) * ‖k‖ ^ 2 + 2 * ‖D‖ * (‖k‖ * ‖g‖) + ‖D‖ * ‖g‖ ^ 2) + ε * h * ‖f‖ ^ 2 := by
    rw [hTt, inner_add_right, inner_add_right, inner_smul_right]
    have := mul_le_mul_of_nonneg_left hDf hh0.le
    linarith
  refine hlhs.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hthr (sq_nonneg ‖f‖)))
  rw [hn]
  exact split_real hh0 hc0 h5 (norm_nonneg D) h6

/-! ## Along a path -/

variable [TopologicalSpace.SeparableSpace H]

/-- The form of a step with a ratio, off its top vector, is at most `r ‖T‖ ‖f‖²`. -/
theorem HasRatio.form {T : H →L[ℝ] H} {r : ℝ} (hr : 0 ≤ r) (h : HasRatio T r) :
    ∃ Ω : H, ∀ f, inner ℝ Ω f = 0 → inner ℝ f (T f) ≤ r * ‖T‖ * ‖f‖ ^ 2 := by
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := h
  refine ⟨Ω, fun f h0 => (real_inner_le_norm _ _).trans ?_⟩
  have h1 : lam ≤ ‖T‖ := by
    have := T.le_opNorm Ω
    rwa [hΩ, norm_smul, hΩ1, mul_one, mul_one, Real.norm_of_nonneg hl.le] at this
  calc ‖f‖ * ‖T f‖ ≤ ‖f‖ * (r * lam * ‖f‖) := mul_le_mul_of_nonneg_left (hf f h0) (norm_nonneg f)
    _ = r * lam * ‖f‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hr) (sq_nonneg _)

/-- **The ratio from the form off any one vector.** For a positive compact symmetric step with some ratio below one. -/
theorem hasRatio_of_form {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hpos : ∀ f, 0 ≤ inner ℝ f (T f)) (hap : ∃ r₀ < 1, HasRatio T r₀) {r : ℝ} (hr : 0 ≤ r) {Ω : H}
    (hm : ∀ lam : ℝ, (∀ f, ‖T f‖ ≤ lam * ‖f‖) → ∀ f, inner ℝ Ω f = 0 → inner ℝ f (T f) ≤ r * lam * ‖f‖ ^ 2) : HasRatio T r := by
  obtain ⟨r₀, hr₀, lam, Ω', hl, hΩ1, hΩ, hf⟩ := hap
  have htop := norm_le_of_ratio hs hl hr₀.le hΩ1 hΩ hf
  refine hasRatio_of_eigen_symm hc hs hl hr₀ hr hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  have h1 : 0 ≤ κ := by
    have := hpos η
    rwa [hη, inner_smul_right, real_inner_self_eq_norm_sq, hη1, one_pow, mul_one] at this
  rw [abs_of_nonneg h1]
  have h2 : κ ≤ lam := by
    have := htop η
    rwa [hη, norm_smul, hη1, mul_one, mul_one, Real.norm_of_nonneg h1] at this
  exact second_le (hm lam htop) hΩ1 hη1 hΩ hη ho h2

/-- **The stretching inequality carries a ratio along a path.** `T` moves through positive compact symmetric steps, each with some
ratio below one, from `HasRatio (T a) (r a)`. Suppose at every `s` that an eigenvector `v` exactly at the level `r(s) λ` of the second
place, `λ` the top eigenvalue and `Ω` its vector, has `⟪v, T' v⟫ < r' λ + r ⟪Ω, T' Ω⟫`: it is stretched less than the threshold
grows. Then `HasRatio (T b) (r b)`. -/
theorem ratio_of_path {T T' : ℝ → H →L[ℝ] H} {r r' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hT : ContinuousOn T (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hc : ∀ s ∈ Icc a b, IsCompactOperator (T s))
    (hs : ∀ s ∈ Icc a b, ((T s : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ s ∈ Icc a b, ∀ f, 0 ≤ inner ℝ f (T s f))
    (hap : ∀ s ∈ Icc a b, ∃ r₀ < 1, HasRatio (T s) r₀) (hr0 : ∀ s ∈ Icc a b, 0 < r s) (hr1 : ∀ s ∈ Icc a b, r s < 1)
    (hdT : ∀ s ∈ Ico a b, HasDerivWithinAt T (T' s) (Ioi s) s) (hdr : ∀ s ∈ Ico a b, HasDerivWithinAt r (r' s) (Ioi s) s)
    (hmag : ∀ s ∈ Ico a b, ∀ (lam : ℝ) (Ω v : H), 0 < lam → (∀ g, ‖T s g‖ ≤ lam * ‖g‖) → ‖Ω‖ = 1 → T s Ω = lam • Ω → ‖v‖ = 1 →
      inner ℝ Ω v = 0 → T s v = (r s * lam) • v → inner ℝ v (T' s v) < r' s * lam + r s * inner ℝ Ω (T' s Ω))
    (h0 : HasRatio (T a) (r a)) : HasRatio (T b) (r b) := by
  have hcl : IsClosed ({t | HasRatio (T t) (r t)} ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc a b := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
    refine ⟨?_, htI⟩
    by_contra hno
    -- a second eigenvalue above the level at `t`
    obtain ⟨r₀, hr₀, lam, Ω', hl, hΩ1, hΩ, hf⟩ := hap t htI
    have htop := norm_le_of_ratio (hs t htI) hl hr₀.le hΩ1 hΩ hf
    have hnorm : ‖T t‖ ≤ lam := (T t).opNorm_le_bound hl.le htop
    have hex : ∃ (κ : ℝ) (η : H), ‖η‖ = 1 ∧ T t η = κ • η ∧ inner ℝ Ω' η = 0 ∧ r t * lam < κ ∧ κ ≤ lam := by
      by_contra hcon
      push Not at hcon
      refine hno (hasRatio_of_eigen_symm (hc t htI) (hs t htI) hl hr₀ (hr0 t htI).le hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_)
      have h1 : 0 ≤ κ := by
        have := hpos t htI η
        rwa [hη, inner_smul_right, real_inner_self_eq_norm_sq, hη1, one_pow, mul_one] at this
      have h2 : κ ≤ lam := by
        have := htop η
        rwa [hη, norm_smul, hη1, mul_one, mul_one, Real.norm_of_nonneg h1] at this
      rw [abs_of_nonneg h1]
      by_contra h3
      exact absurd h2 (not_le.2 (hcon κ η hη1 hη ho (not_le.1 h3)))
    obtain ⟨κ, η, hη1, hη, ho, hκ1, hκ2⟩ := hex
    have hev : ∀ᶠ t' in 𝓝[Icc a b] t, r t' * ‖T t'‖ + ‖T t' - T t‖ < κ := by
      have h1 : Tendsto (fun t' => r t' * ‖T t'‖ + ‖T t' - T t‖) (𝓝[Icc a b] t) (𝓝 (r t * ‖T t‖ + ‖T t - T t‖)) :=
        ((hr t htI).mul (hT t htI).norm).add ((hT t htI).sub_const (T t)).norm
      rw [sub_self, norm_zero, add_zero] at h1
      exact h1.eventually (gt_mem_nhds ((mul_le_mul_of_nonneg_left hnorm (hr0 t htI).le).trans_lt hκ1))
    obtain ⟨t', ⟨ht'1, ht'2⟩, ht'3⟩ : ∃ t', (HasRatio (T t') (r t') ∧ t' ∈ Icc a b) ∧ r t' * ‖T t'‖ + ‖T t' - T t‖ < κ := by
      rw [mem_closure_iff_frequently] at ht
      have h2 : ∀ᶠ x in 𝓝 t, x ∈ Icc a b → r x * ‖T x‖ + ‖T x - T t‖ < κ := eventually_nhdsWithin_iff.1 hev
      obtain ⟨x, hx1, hx2⟩ := (ht.and_eventually h2).exists
      exact ⟨x, hx1, hx2 hx1.2⟩
    obtain ⟨Ω, hform⟩ := HasRatio.form (hr0 t' ht'2).le ht'1
    refine absurd (second_le (T := T t) (Ω := Ω) (m := r t' * ‖T t'‖ + ‖T t' - T t‖) (fun f h1 => ?_) hΩ1 hη1 hΩ hη ho hκ2) (not_le.2 ht'3)
    have h2 := hform f h1
    have h3 := (abs_le.1 (form_le (T t' - T t) f)).1
    rw [sub_apply, inner_sub_right] at h3
    linarith
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin h0 (fun s hsm => ?_) ⟨hab, le_rfl⟩
  obtain ⟨hrat, hsI⟩ := hsm
  have hsI' := Ico_subset_Icc_self hsI
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := hrat
  have htop := norm_le_of_ratio (hs s hsI') hl (hr1 s hsI').le hΩ1 hΩ hf
  have hright := form_right (hc s hsI') (hs s hsI') (hdT s hsI) (hdr s hsI) (hr0 s hsI') hl hΩ1 hΩ hf
    fun k hk1 hk2 hk3 => hmag s hsI lam Ω k hl htop hΩ1 hΩ hk1 hk2 hk3
  have hmem : ∀ᶠ t in 𝓝[>] s, t ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT hsI.2] with t ht using ⟨hsI.1.trans ht.1.le, ht.2.le⟩
  filter_upwards [hright, hmem] with t ht htI
  refine hasRatio_of_form (hc t htI) (hs t htI) (hpos t htI) (hap t htI) (hr0 t htI).le (Ω := Ω) fun lam' h' f hfo => (ht f hfo).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hr0 t htI).le) (sq_nonneg _)
  refine (real_inner_le_norm _ _).trans ?_
  have := h' Ω
  rw [hΩ1, mul_one] at this
  rwa [hΩ1, one_mul]

end RH.MagneticPath

#print axioms RH.MagneticPath.ratio_of_path
