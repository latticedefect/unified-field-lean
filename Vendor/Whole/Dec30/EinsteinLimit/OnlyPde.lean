import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs
import Vendor.Whole.Dec30.EinsteinLimit.Wave

/-!
# Two conservation laws are Einstein's field equations for `P` and `P'`

The motions `z ↦ z + s` and `z ↦ e^s z` of the half plane have the fields `1` and `z`. At every point `w` of the half plane `1` and `w` span the plane over the real numbers. So the conservation laws of the two currents of a map `w` are together the wave map equation, and that is the pair of field equations for `P` and `P'`.

* `path_of_metric`: the points of a periodic metric of class `C²` in one open copy of the table, moved into the table, are a `Path`.
* `law_of_weak`: a conservation law `∂_t A = e^{−2t} ∂_θ B`, tested with smooth functions of the time and smooth functions on the circle, holds at every point, for `A` and `B` of class `C¹`.
* `WaveAt`: the wave map equation at one point, for a map of class `C²` near it. `waveAt_of_laws`: it follows from the two laws at the point. `waveAt_smul`: the reflection group of the table keeps it. `field_of_waveAt`: for `P' + i e^{−P}` it is `waveP = 0` and `waveQ = 0`.
* **`fieldEquations_of_weakLaw`**: a metric whose points follow the two tested laws solves Einstein's field equations for `P` and `P'`.

Used by name: `bump`, `bump_nonneg`, `bump_pos_iff`, `Test.D`, `Test.hasDerivAt` (`ManyPoints/FreeFourier.lean`); `io`, `io_eq`, `io_t`, `io_x`, `fderiv_pair`, `dd`, `dd_congr`, `hasDerivAt_line`, `fderiv_of_line` (`Wave.lean`); `partials_height` (`Gowdy/WaveMap.lean`); `W_cases` (`BilliardBound/ReflectionGroup.lean`);
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (Mathlib).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.Calculus

open RH.GravityLaw.Gowdy (late FieldEquations waveP waveQ)

open scoped Topology ContDiff InnerProductSpace ComplexConjugate MatrixGroups

/-! ## 1. From the tested law to the law at every point -/

/-- A continuous function of period `L` that is orthogonal to every test function is not positive anywhere. -/
theorem not_pos_of_tests {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : Continuous D) (hp : Function.Periodic D L) (H : ∀ h : Test L, ∫ θ in (0 : ℝ)..L, h.1 θ * D θ = 0) (q : ℝ) : ¬ 0 < D q := by
  intro hq
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hD.continuousAt.eventually (lt_mem_nhds hq))
  obtain ⟨r, hr⟩ : ∃ r, r = min δ (L / 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ L / 2 := hr ▸ min_le_right _ _
  have r2 : r ≤ δ := hr ▸ min_le_left _ _
  have hpos : ∀ x, (bump hL q r).1 x ≠ 0 → 0 < D x := fun x hx => by
    have h1 := (bump_pos_iff hL q r0.le r1 x).1 hx
    rw [circDist, AddCircle.norm_eq] at h1
    have h2 := hb (y := x - (round (L⁻¹ * (x - q)) : ℤ) * L) (by rw [Real.dist_eq, show x - (round (L⁻¹ * (x - q)) : ℤ) * L - q = x - q - (round (L⁻¹ * (x - q)) : ℤ) * L by ring]; exact h1.trans_le r2)
    rwa [hp.sub_int_mul_eq] at h2
  have hc : Continuous fun θ => (bump hL q r).1 θ * D θ := (bump hL q r).2.1.continuous.mul hD
  have hper : Function.Periodic (fun θ => (bump hL q r).1 θ * D θ) L := fun θ => by
    show (bump hL q r).1 (θ + L) * D (θ + L) = _
    rw [(bump hL q r).2.2, hp]
  have h0 : ∀ θ, 0 ≤ (bump hL q r).1 θ * D θ := fun θ => by
    by_cases h : (bump hL q r).1 θ = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (bump_nonneg hL q r θ) (hpos θ h).le
  have hqq : (bump hL q r).1 q ≠ 0 := (bump_pos_iff hL q r0.le r1 q).2 (by rw [circDist, sub_self]; simpa using r0)
  have h3 : 0 < ∫ θ in q..q + L, (bump hL q r).1 θ * D θ :=
    intervalIntegral.integral_pos (by linarith) hc.continuousOn (fun x _ => h0 x) ⟨q, ⟨le_rfl, by linarith⟩, mul_pos (lt_of_le_of_ne (bump_nonneg hL q r q) hqq.symm) hq⟩
  have h4 := hper.intervalIntegral_add_eq q 0
  rw [zero_add] at h4
  rw [h4, H] at h3
  exact lt_irrefl _ h3

/-- **A continuous function on the circle that is orthogonal to every test function is zero.** -/
theorem eq_zero_of_tests {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : Continuous D) (hp : Function.Periodic D L) (H : ∀ h : Test L, ∫ θ in (0 : ℝ)..L, h.1 θ * D θ = 0) (q : ℝ) : D q = 0 := by
  refine le_antisymm (not_lt.1 (not_pos_of_tests hL hD hp H q)) (not_lt.1 fun h => ?_)
  refine not_pos_of_tests hL (D := fun θ => -D θ) hD.neg (fun θ => by show -D (θ + L) = _; rw [hp]) (fun h => ?_) q (by simpa using h)
  simp only [mul_neg, intervalIntegral.integral_neg, H, neg_zero]

theorem swap_slab {σ τ L : ℝ} (h : σ ≤ τ) (hL : 0 ≤ L) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc σ τ ×ˢ univ)) :
    ∫ t in σ..τ, ∫ θ in (0 : ℝ)..L, F (t, θ) = ∫ θ in (0 : ℝ)..L, ∫ t in σ..τ, F (t, θ) := by
  refine intervalIntegral_intervalIntegral_swap (F := fun t θ => F (t, θ)) ?_
  have h1 : IntegrableOn F (Icc σ τ ×ˢ Icc 0 L) := (hF.mono (prod_mono le_rfl (subset_univ _))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [uIoc_of_le h, uIoc_of_le hL]
  exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

section weak
variable {L τ₀ τ₁ : ℝ} {A B : ℝ × ℝ → ℝ}

theorem line_t {F : ℝ × ℝ → ℝ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 1 F r) : HasDerivAt (fun t => F (t, r.2)) (fderiv ℝ F r (1, 0)) r.1 :=
  (hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))

theorem line_θ {F : ℝ × ℝ → ℝ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 1 F r) : HasDerivAt (fun θ => F (r.1, θ)) (fderiv ℝ F r (0, 1)) r.2 :=
  (hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r.2 ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2))

theorem continuousOn_partial {F : ℝ × ℝ → ℝ} (hF : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 F r) (v : ℝ × ℝ) : ContinuousOn (fun r => fderiv ℝ F r v) (Ioo τ₀ τ₁ ×ˢ univ) := fun r hr =>
  (((hF r hr.1).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).continuousWithinAt

theorem slab_line {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : Continuous fun θ => F (t, θ) :=
  hF.comp_continuous (by fun_prop) fun _ => ⟨ht, mem_univ _⟩

theorem parts_θ (hB : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 B r) (pB : ∀ t θ, B (t, θ + L) = B (t, θ)) (h : Test L) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) :
    ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (t, θ) = -∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ B (t, θ) (0, 1) := by
  have hd : ∀ θ, HasDerivAt (fun θ => B (t, θ)) (fderiv ℝ B (t, θ) (0, 1)) θ := fun θ => line_θ (r := (t, θ)) (hB _ ht)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L) (fun θ _ => Test.hasDerivAt h θ) (fun θ _ => hd θ) ((Test.D h).2.1.continuous.intervalIntegrable 0 L)
    ((slab_line (continuousOn_partial hB (0, 1)) ht).intervalIntegrable 0 L)
  have h2 : h.1 L = h.1 0 := by simpa using h.2.2 0
  have h3 : B (t, L) = B (t, 0) := by simpa using pB t 0
  rw [h2, h3, sub_self, zero_sub] at h1
  rw [h1, neg_neg]

theorem parts_t (hA : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 A r) {σ τ : ℝ} (h0 : τ₀ < σ) (h : σ < τ) (h1 : τ < τ₁) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo σ τ) (θ : ℝ) :
    ∫ t in σ..τ, deriv φ t * A (t, θ) = -∫ t in σ..τ, φ t * fderiv ℝ A (t, θ) (1, 0) := by
  have hm : ∀ t ∈ uIcc σ τ, t ∈ Ioo τ₀ τ₁ := fun t ht => by rw [uIcc_of_le h.le] at ht; exact ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
  have hd : ∀ t ∈ uIcc σ τ, HasDerivAt (fun t => A (t, θ)) (fderiv ℝ A (t, θ) (1, 0)) t := fun t ht => line_t (r := (t, θ)) (hA _ (hm t ht))
  have hc : ContinuousOn (fun t => fderiv ℝ A (t, θ) (1, 0)) (uIcc σ τ) := (continuousOn_partial hA (1, 0)).comp (f := fun t => (t, θ)) (by fun_prop) fun t ht => ⟨hm t ht, mem_univ _⟩
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => ((hφ.differentiable (by simp)) t).hasDerivAt) hd ((hφ.continuous_deriv (by simp)).intervalIntegrable σ τ) hc.intervalIntegrable
  have z1 : φ σ = 0 := image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl _ (hs h').1
  have z2 : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl _ (hs h').2
  rw [z1, z2, zero_mul, zero_mul, sub_self, zero_sub] at h2
  rw [h2, neg_neg]

/-- **A tested conservation law holds at every point.** -/
theorem law_of_weak (hL : 0 < L) (hA : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 A r) (hB : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 B r) (pA : ∀ t θ, A (t, θ + L) = A (t, θ)) (pB : ∀ t θ, B (t, θ + L) = B (t, θ))
    (H : ∀ σ τ, τ₀ < σ → σ < τ → τ < τ₁ → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo σ τ → ∀ h : Test L,
      ∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * A (t, θ) = ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (t, θ))
    {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) : fderiv ℝ A r (1, 0) = Real.exp (-2 * r.1) * fderiv ℝ B r (0, 1) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℝ, D = fun r => fderiv ℝ A r (1, 0) - Real.exp (-2 * r.1) * fderiv ℝ B r (0, 1) := ⟨_, rfl⟩
  have cA := continuousOn_partial hA (1, 0)
  have cB := continuousOn_partial hB (0, 1)
  have cD : ContinuousOn D (Ioo τ₀ τ₁ ×ˢ univ) := by rw [hD]; exact cA.sub ((by fun_prop : Continuous fun r : ℝ × ℝ => Real.exp (-2 * r.1)).continuousOn.mul cB)
  have per : ∀ {F : ℝ × ℝ → ℝ}, (∀ t θ, F (t, θ + L) = F (t, θ)) → ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ F (t, θ + L) v = fderiv ℝ F (t, θ) v := fun {F} hF v t θ => by
    have e : (fun r : ℝ × ℝ => F (r + (0, L))) = F := funext fun r => by rw [show r + (0, L) = (r.1, r.2 + L) by ext <;> simp]; exact hF r.1 r.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (t, θ)) (0, L)
    rw [e] at h1
    rw [h1]; simp
  have pD : ∀ t, Function.Periodic (fun θ => D (t, θ)) L := fun t θ => by
    simp only [hD, per pA, per pB]
  -- the inner integral is zero at every time
  have key : ∀ (h : Test L) (t : ℝ), t ∈ Ioo τ₀ τ₁ → ∫ θ in (0 : ℝ)..L, h.1 θ * D (t, θ) = 0 := by
    intro h t ht
    obtain ⟨σ, h0, h01⟩ := exists_between ht.1
    obtain ⟨τ, h12, h1⟩ := exists_between ht.2
    have hστ := h01.trans h12
    have hsub : Icc σ τ ⊆ Ioo τ₀ τ₁ := fun s hs => ⟨h0.trans_le hs.1, hs.2.trans_lt h1⟩
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => ∫ θ in (0 : ℝ)..L, h.1 θ * D (max σ (min τ t), θ) := ⟨_, rfl⟩
    have hcl : ∀ s, max σ (min τ s) ∈ Icc σ τ := fun s => ⟨le_max_left _ _, max_le hστ.le (min_le_left _ _)⟩
    have hcl' : ∀ s ∈ Icc σ τ, max σ (min τ s) = s := fun s hs => by rw [min_eq_right hs.2, max_eq_right hs.1]
    have cG : Continuous G := by
      rw [hG]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s θ => h.1 θ * D (max σ (min τ s), θ)) ?_ 0 L
      exact (h.2.1.continuous.comp continuous_snd).mul (cD.comp_continuous (f := fun p : ℝ × ℝ => (max σ (min τ p.1), p.2)) (by fun_prop) fun p => ⟨hsub (hcl p.1), mem_univ _⟩)
    have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo σ τ → ∫ s, φ s • G s = 0 := by
      intro φ hφ _ hs
      rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := σ) (b := τ) fun s hsG => Ioo_subset_Ioc_self (hs (subset_tsupport _ fun e => hsG (by simp [e])))]
      have e1 : ∫ s in σ..τ, deriv φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * A (s, θ) = -∫ s in σ..τ, φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ A (s, θ) (1, 0) := by
        have c1 : ContinuousOn (fun p : ℝ × ℝ => deriv φ p.1 * (h.1 p.2 * A p)) (Icc σ τ ×ˢ univ) := by
          have := (hφ.continuous_deriv (by simp)); have := h.2.1.continuous
          exact (by fun_prop : Continuous fun p : ℝ × ℝ => deriv φ p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul
            fun p hp => (hA p (hsub hp.1)).continuousAt.continuousWithinAt)
        have c2 : ContinuousOn (fun p : ℝ × ℝ => φ p.1 * (h.1 p.2 * fderiv ℝ A p (1, 0))) (Icc σ τ ×ˢ univ) := by
          have := hφ.continuous; have := h.2.1.continuous
          exact (by fun_prop : Continuous fun p : ℝ × ℝ => φ p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul (cA.mono (prod_mono hsub le_rfl)))
        simp only [← intervalIntegral.integral_const_mul]
        rw [swap_slab hστ.le hL.le c1, swap_slab hστ.le hL.le c2, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have e2 := parts_t hA h0 hστ h1 hφ hs θ
        have e3 : ∀ (a : ℝ → ℝ) (b : ℝ → ℝ), ∫ s in σ..τ, a s * (h.1 θ * b s) = h.1 θ * ∫ s in σ..τ, a s * b s := fun a b => by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ => by ring
        show ∫ s in σ..τ, deriv φ s * (h.1 θ * A (s, θ)) = -∫ s in σ..τ, φ s * (h.1 θ * fderiv ℝ A (s, θ) (1, 0))
        rw [e3 (deriv φ) fun s => A (s, θ), e3 φ fun s => fderiv ℝ A (s, θ) (1, 0), e2, mul_neg]
      have e4 := H σ τ h0 hστ h1 φ hφ hs h
      rw [e1] at e4
      have cc : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ) → ContinuousOn (fun s => ∫ θ in (0 : ℝ)..L, h.1 θ * F (s, θ)) (uIcc σ τ) := fun {F} hF => by
        have c3 : Continuous fun s => ∫ θ in (0 : ℝ)..L, h.1 θ * F (max σ (min τ s), θ) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s θ => h.1 θ * F (max σ (min τ s), θ))
            ((h.2.1.continuous.comp continuous_snd).mul (hF.comp_continuous (f := fun p : ℝ × ℝ => (max σ (min τ p.1), p.2)) (by fun_prop) fun p => ⟨hsub (hcl p.1), mem_univ _⟩)) 0 L
        refine c3.continuousOn.congr fun s hs => ?_
        rw [uIcc_of_le hστ.le] at hs
        simp only [hcl' s hs]
      have i1 : IntervalIntegrable (fun s => φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ A (s, θ) (1, 0)) volume σ τ := (hφ.continuous.continuousOn.mul (cc cA)).intervalIntegrable
      have i2 : IntervalIntegrable (fun s => φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ B (s, θ) (0, 1)) volume σ τ :=
        ((hφ.continuous.mul (by fun_prop)).continuousOn.mul (cc cB)).intervalIntegrable
      have e5 : ∫ s in σ..τ, φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (s, θ) = -∫ s in σ..τ, φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ B (s, θ) (0, 1) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hστ.le] at hs
        show _ * _ = -(_ * _)
        rw [parts_θ hB pB h (hsub hs), mul_neg]
      rw [e5, neg_inj, ← sub_eq_zero, ← intervalIntegral.integral_sub i1 i2] at e4
      rw [← e4]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hστ.le] at hs
      have hs' := hsub hs
      have j1 : IntervalIntegrable (fun θ => h.1 θ * fderiv ℝ A (s, θ) (1, 0)) volume 0 L := (h.2.1.continuous.mul (slab_line cA hs')).intervalIntegrable 0 L
      have j2 : IntervalIntegrable (fun θ => Real.exp (-2 * s) * (h.1 θ * fderiv ℝ B (s, θ) (0, 1))) volume 0 L := (continuous_const.mul (h.2.1.continuous.mul (slab_line cB hs'))).intervalIntegrable 0 L
      show φ s * G s = φ s * _ - φ s * Real.exp (-2 * s) * _
      rw [mul_assoc, ← mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j1 j2]
      simp only [hG, hcl' s hs, hD]
      congr 1
      exact intervalIntegral.integral_congr fun θ _ => by ring
    have h2 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cG.locallyIntegrable.locallyIntegrableOn (Ioo σ τ)) hz
    have h3 := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 h2 : G =ᵐ[volume.restrict (Ioo σ τ)] fun _ => 0) isOpen_Ioo cG.continuousOn continuousOn_const ⟨h01, h12⟩
    simpa only [hG, hcl' t ⟨h01.le, h12.le⟩] using h3
  have h4 := eq_zero_of_tests hL (slab_line cD hr) (pD r.1) (fun h => key h r.1 hr) r.2
  rw [hD] at h4
  exact sub_eq_zero.1 h4

end weak

/-! ## 2. The wave map equation at one point -/

/-- **The wave map equation of the plane at one point**, for a map of class `C²` near it. -/
structure WaveAt (Z : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 Z r
  upper : 0 < (Z r).im
  eqn : dd (1, 0) Z r = (Real.exp (-r.1) : ℂ) ^ 2 * dd (0, 1) Z r - Complex.I / ((Z r).im : ℂ) * (fderiv ℝ Z r (1, 0) ^ 2 - (Real.exp (-r.1) : ℂ) ^ 2 * fderiv ℝ Z r (0, 1) ^ 2)

theorem differentiableAt_first₂ {F : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F r) (v : ℝ × ℝ) : DifferentiableAt ℝ (fun r => fderiv ℝ F r v) r :=
  ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem eventually_diff {F : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F r) : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ F x :=
  (hF.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero

/-- The current of `w` along `v`: of class `C¹`, and its derivative along `v`. -/
theorem cur_line {w : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hw : ContDiffAt ℝ 2 w r) (hy : (w r).im ≠ 0) (α β : ℝ) (v : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun r => cur α β (w r) (fderiv ℝ w r v)) r ∧ fderiv ℝ (fun r => cur α β (w r) (fderiv ℝ w r v)) r v =
      ((β * (fderiv ℝ w r v).re * (fderiv ℝ w r v).re + (α + β * (w r).re) * (dd v w r).re + β * ((fderiv ℝ w r v).im * (fderiv ℝ w r v).im + (w r).im * (dd v w r).im)) * (w r).im ^ 2 -
        ((α + β * (w r).re) * (fderiv ℝ w r v).re + β * ((w r).im * (fderiv ℝ w r v).im)) * (2 * (w r).im * (fderiv ℝ w r v).im)) / ((w r).im ^ 2) ^ 2 := by
  have e : (fun r => cur α β (w r) (fderiv ℝ w r v)) = fun r => ((α + β * (w r).re) * (fderiv ℝ w r v).re + β * ((w r).im * (fderiv ℝ w r v).im)) / (w r).im ^ 2 := funext fun x => by
    rw [cur]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hw1 : ContDiffAt ℝ 1 w r := hw.of_le (by norm_num)
  have hf1 : ContDiffAt ℝ 1 (fun r => fderiv ℝ w r v) r := (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have re1 : ∀ {F : ℝ × ℝ → ℂ}, ContDiffAt ℝ 1 F r → ContDiffAt ℝ 1 (fun r => (F r).re) r := fun h => Complex.reCLM.contDiff.contDiffAt.comp r h
  have im1 : ∀ {F : ℝ × ℝ → ℂ}, ContDiffAt ℝ 1 F r → ContDiffAt ℝ 1 (fun r => (F r).im) r := fun h => Complex.imCLM.contDiff.contDiffAt.comp r h
  have hc : ContDiffAt ℝ 1 (fun r => ((α + β * (w r).re) * (fderiv ℝ w r v).re + β * ((w r).im * (fderiv ℝ w r v).im)) / (w r).im ^ 2) r :=
    (((contDiffAt_const.add (contDiffAt_const.mul (re1 hw1))).mul (re1 hf1)).add (contDiffAt_const.mul ((im1 hw1).mul (im1 hf1)))).div ((im1 hw1).pow 2) (pow_ne_zero 2 hy)
  rw [e]
  refine ⟨hc, ?_⟩
  have zero : r + (0 : ℝ) • v = r := by simp
  have a := hasDerivAt_line (hw1.differentiableAt one_ne_zero) v
  have b : HasDerivAt (fun s : ℝ => fderiv ℝ w (r + s • v) v) (dd v w r) 0 := hasDerivAt_line (differentiableAt_first₂ hw v) v
  have a1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
  have a2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
  have b1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b
  have b2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b
  have c := ((((a1.const_mul β).const_add α).mul b1).add ((a2.mul b2).const_mul β)).div (a2.pow 2) (by simpa [zero] using hy)
  have l : HasDerivAt (fun s : ℝ => r + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add r
  have d := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [zero]; exact (hc.differentiableAt one_ne_zero).hasFDerivAt) l
  refine (d.unique (c.congr_deriv ?_))
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, zero]
  norm_num

/-- **The two laws at a point are the wave map equation there.** -/
theorem waveAt_of_laws {w : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (hw : ContDiffAt ℝ 2 w r) (hy : 0 < (w r).im)
    (H : ∀ α β : ℝ, fderiv ℝ (fun r => cur α β (w r) (dt w r)) r (1, 0) = Real.exp (-2 * r.1) * fderiv ℝ (fun r => cur α β (w r) (dθ w r)) r (0, 1)) : WaveAt w r := by
  refine ⟨hw, hy, ?_⟩
  have h1 := H 1 0
  have h2 := H 0 1
  simp only [dt, dθ] at h1 h2
  rw [(cur_line hw hy.ne' _ _ _).2, (cur_line hw hy.ne' _ _ _).2] at h1 h2
  have he : (Real.exp (-r.1) : ℂ) ^ 2 = ((Real.exp (-2 * r.1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [he]
  generalize Real.exp (-2 * r.1) = E at h1 h2 ⊢
  generalize dd (1, 0) w r = a at h1 h2 ⊢
  generalize dd (0, 1) w r = b at h1 h2 ⊢
  generalize fderiv ℝ w r (1, 0) = p at h1 h2 ⊢
  generalize fderiv ℝ w r (0, 1) = q at h1 h2 ⊢
  generalize w r = z at hy h1 h2 ⊢
  have hy' := hy.ne'
  field_simp at h1 h2
  have k1 : a.re = E * b.re + (2 * (p.re * p.im) - E * (2 * (q.re * q.im))) / z.im := by
    field_simp
    linear_combination h1
  have k2 : a.im = E * b.im - (p.re ^ 2 - p.im ^ 2 - E * (q.re ^ 2 - q.im ^ 2)) / z.im := by
    field_simp
    rw [k1] at h2
    field_simp at h2
    refine mul_left_cancel₀ hy' ?_
    linear_combination h2
  have h3 : Complex.I / (z.im : ℂ) * (p ^ 2 - E * q ^ 2) = ((-(2 * (p.re * p.im) - E * (2 * (q.re * q.im))) / z.im : ℝ) : ℂ) + (((p.re ^ 2 - p.im ^ 2 - E * (q.re ^ 2 - q.im ^ 2)) / z.im : ℝ) : ℂ) * Complex.I := by
    have hyc : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy'
    push_cast
    field_simp
    nth_rewrite 1 [← Complex.re_add_im p, ← Complex.re_add_im q]
    linear_combination (2 * (p.re * p.im : ℂ) - 2 * E * (q.re * q.im)) * Complex.I_sq + Complex.I * (p.im ^ 2 - E * q.im ^ 2 : ℂ) * Complex.I_sq
  rw [h3]
  refine Complex.ext ?_ ?_
  · rw [k1]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re]
    ring
  · rw [k2]
    simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im]
    ring

/-! ## 3. The symmetries of the table -/

/-- `z ↦ −z̄` keeps the equation. -/
theorem waveAt_neg_conj {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : WaveAt Z r) : WaveAt (fun r => -conj (Z r)) r := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ →L[ℝ] ℂ, c = -(Complex.conjCLE : ℂ →L[ℝ] ℂ) := ⟨_, rfl⟩
  have ec : ∀ z, c z = -conj z := fun z => by rw [hc]; rfl
  have eF : ∀ F : ℝ × ℝ → ℂ, (fun r => -conj (F r)) = c ∘ F := fun F => funext fun x => (ec (F x)).symm
  have first : ∀ (v : ℝ × ℝ) {x : ℝ × ℝ}, DifferentiableAt ℝ Z x → fderiv ℝ (fun r => -conj (Z r)) x v = c (fderiv ℝ Z x v) := fun v x hx => by
    rw [eF, (c.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]; rfl
  have second : ∀ v : ℝ × ℝ, dd v (fun r => -conj (Z r)) r = c (dd v Z r) := fun v => by
    rw [dd_congr (G := fun x => c (fderiv ℝ Z x v)) ((eventually_diff h.smooth).mono fun x hx => first v hx)]
    rw [show (fun x => c (fderiv ℝ Z x v)) = c ∘ fun x => fderiv ℝ Z x v from rfl, (c.hasFDerivAt.comp r (differentiableAt_first₂ h.smooth v).hasFDerivAt).fderiv]; rfl
  have hd := h.smooth.differentiableAt two_ne_zero
  refine ⟨by rw [eF]; exact c.contDiff.contDiffAt.comp r h.smooth, by simpa using h.upper, ?_⟩
  rw [second, second, first _ hd, first _ hd, ec, ec, ec, ec, h.eqn, show (-conj (Z r)).im = (Z r).im by simp]
  simp only [map_sub, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem moebius_ne {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) {z : ℂ} (hz : 0 < z.im) : (γ : ℂ) * z + δ ≠ 0 := fun e => by
  have h1 := congrArg Complex.im e
  have h2 := congrArg Complex.re e
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.zero_im, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h1 h2
  have hγ : γ = 0 := (mul_eq_zero.1 h1).resolve_right hz.ne'
  rw [hγ, zero_mul, zero_add] at h2
  rw [hγ, h2] at hd
  norm_num at hd

theorem contDiffAt_moebius {n : WithTop ℕ∞} {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : ContDiffAt ℝ n Z r) (hz : 0 < (Z r).im) {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) :
    ContDiffAt ℝ n (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) r := by
  simp only [div_eq_mul_inv]
  exact ((contDiffAt_const.mul h).add contDiffAt_const).mul (((contDiffAt_const.mul h).add contDiffAt_const).inv (moebius_ne hd hz))

/-- **Möbius transformations keep the equation at a point.** -/
theorem waveAt_moebius {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : WaveAt Z r) {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) : WaveAt (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) r := by
  have hdc : (α : ℂ) * δ - β * γ = 1 := by exact_mod_cast hd
  have hDr := moebius_ne hd h.upper
  have hsm := contDiffAt_moebius h.smooth h.upper hd
  have zero : ∀ (r v : ℝ × ℝ), r + (0 : ℝ) • v = r := fun r v => by simp
  have hup : ∀ᶠ x in 𝓝 r, 0 < (Z x).im := (Complex.continuous_im.continuousAt.comp h.smooth.continuousAt).eventually (lt_mem_nhds h.upper)
  have first : ∀ (v : ℝ × ℝ) {x : ℝ × ℝ}, DifferentiableAt ℝ Z x → 0 < (Z x).im → fderiv ℝ (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) x v = fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2 := fun v x hx hz => by
    have hn := moebius_ne hd hz
    have a := hasDerivAt_line hx v
    have b := ((a.const_mul (α : ℂ)).add_const (β : ℂ)).div ((a.const_mul (γ : ℂ)).add_const (δ : ℂ)) (by rw [zero]; exact hn)
    refine fderiv_of_line ?_ (b.congr_deriv ?_)
    · simp only [div_eq_mul_inv]
      exact ((hx.const_mul (α : ℂ)).add_const (β : ℂ)).mul (((hx.const_mul (γ : ℂ)).add_const (δ : ℂ)).inv hn)
    · rw [zero]
      congr 1
      linear_combination (fderiv ℝ Z x v) * hdc
  have second : ∀ v : ℝ × ℝ, dd v (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) r = dd v Z r / ((γ : ℂ) * Z r + δ) ^ 2 - 2 * γ * fderiv ℝ Z r v ^ 2 / ((γ : ℂ) * Z r + δ) ^ 3 := fun v => by
    have d1 := differentiableAt_first₂ h.smooth v
    have d2 := h.smooth.differentiableAt two_ne_zero
    rw [dd_congr (G := fun x => fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2) (((eventually_diff h.smooth).and hup).mono fun x hx => first v hx.1 hx.2)]
    have d3 : DifferentiableAt ℝ (fun x => fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2) r := by
      have d4 : DifferentiableAt ℝ (fun x => ((γ : ℂ) * Z x + δ) ^ 2) r := ((d2.const_mul (γ : ℂ)).add_const (δ : ℂ)).pow 2
      simp only [div_eq_mul_inv]
      exact d1.mul (d4.inv (pow_ne_zero 2 hDr))
    refine fderiv_of_line d3 ?_
    have a := hasDerivAt_line d2 v
    have b := (hasDerivAt_line d1 v).div (((a.const_mul (γ : ℂ)).add_const (δ : ℂ)).pow 2) (by rw [Pi.pow_apply, zero]; exact pow_ne_zero 2 hDr)
    refine b.congr_deriv ?_
    simp only [Pi.pow_apply, zero]
    show (dd v Z r * _ - _) / _ = _
    field_simp
    norm_num
    ring
  have him : (((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)).im = (Z r).im / Complex.normSq ((γ : ℂ) * Z r + δ) := by
    have hn : Complex.normSq ((γ : ℂ) * Z r + δ) ≠ 0 := Complex.normSq_eq_zero.not.2 hDr
    rw [Complex.div_im, ← sub_div, div_eq_div_iff hn hn]
    congr 1
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linear_combination (Z r).im * hd
  have d2 := h.smooth.differentiableAt two_ne_zero
  refine ⟨hsm, by rw [him]; exact div_pos h.upper (Complex.normSq_pos.2 hDr), ?_⟩
  rw [second, second, first _ d2 h.upper, first _ d2 h.upper, him, h.eqn]
  have hy : ((Z r).im : ℂ) ≠ 0 := by exact_mod_cast h.upper.ne'
  have hDc : conj ((γ : ℂ) * Z r + δ) ≠ 0 := (map_ne_zero _).2 hDr
  have e1 : conj ((γ : ℂ) * Z r + δ) = (γ : ℂ) * Z r + δ - 2 * Complex.I * γ * (Z r).im := by
    have : conj (Z r) = Z r - 2 * Complex.I * (Z r).im := by
      refine Complex.ext ?_ ?_ <;> simp
      ring
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, this]; ring
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, e1]
  rw [e1] at hDc
  generalize (γ : ℂ) * Z r + δ = D at hDr hDc ⊢
  generalize ((Z r).im : ℂ) = y at hy hDc ⊢
  generalize Complex.exp (-(r.1 : ℂ)) = E
  generalize fderiv ℝ Z r (1, 0) = A
  generalize fderiv ℝ Z r (0, 1) = C
  generalize dd (0, 1) Z r = G
  field_simp
  linear_combination (-2 * γ * y * (A ^ 2 - E ^ 2 * C ^ 2)) * Complex.I_sq

/-- An element of the reflection group of the table on the values: a Möbius transformation, or one followed by `z ↦ −z̄`. -/
theorem smul_coe_cases (g : W) : ∃ α β γ δ : ℝ, α * δ - β * γ = 1 ∧ ((∀ z : ℍ, ((g • z : ℍ) : ℂ) = ((α : ℂ) * z + β) / ((γ : ℂ) * z + δ)) ∨ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = -conj (((α : ℂ) * z + β) / ((γ : ℂ) * z + δ))) := by
  obtain ⟨s, hs⟩ := W_cases g
  have hd : ((s 0 0 : ℤ) : ℝ) * ((s 1 1 : ℤ) : ℝ) - ((s 0 1 : ℤ) : ℝ) * ((s 1 0 : ℤ) : ℝ) = 1 := by
    have := s.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have key : ∀ z : ℍ, ((s • z : ℍ) : ℂ) = ((((s 0 0 : ℤ) : ℝ) : ℂ) * z + ((s 0 1 : ℤ) : ℝ)) / ((((s 1 0 : ℤ) : ℝ) : ℂ) * z + ((s 1 1 : ℤ) : ℝ)) := fun z => by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
  refine ⟨_, _, _, _, hd, ?_⟩
  rcases hs with h | h
  · exact Or.inl fun z => by rw [h.2, key]
  · exact Or.inr fun z => by rw [h.2, UpperHalfPlane.coe_J_smul, key]

/-- **The symmetries of the table keep the equation at a point.** -/
theorem waveAt_smul (g : W) {w : ℝ × ℝ → ℍ} {r : ℝ × ℝ} (h : WaveAt (fun r => (w r : ℂ)) r) : WaveAt (fun r => ((g • w r : ℍ) : ℂ)) r := by
  obtain ⟨α, β, γ, δ, hd, hs | hs⟩ := smul_coe_cases g
  · simp only [hs]; exact waveAt_moebius h hd
  · simp only [hs]; exact waveAt_neg_conj (waveAt_moebius h hd)

/-- The group acts by smooth maps. -/
theorem contDiffAt_smul (g : W) {n : WithTop ℕ∞} {w : ℝ × ℝ → ℍ} {r : ℝ × ℝ} (h : ContDiffAt ℝ n (fun r => (w r : ℂ)) r) : ContDiffAt ℝ n (fun r => ((g • w r : ℍ) : ℂ)) r := by
  obtain ⟨α, β, γ, δ, hd, hs | hs⟩ := smul_coe_cases g
  · simp only [hs]; exact contDiffAt_moebius h (w r).im_pos hd
  · simp only [hs]; exact (Complex.conjCLE.contDiff.contDiffAt.comp r (contDiffAt_moebius h (w r).im_pos hd)).neg

/-! ## 4. The points of a metric -/

section metric
variable {P P' : Coord 2 → ℝ}

theorem gowdyPt_eq (P P' : Coord 2 → ℝ) : (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) = fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((Real.exp (-P (io r)) : ℝ) : ℂ) := funext fun r => by
  rw [io_eq]
  refine Complex.ext ?_ ?_ <;> simp [gowdyPt, -Complex.ofReal_exp]

theorem contDiffAt_gowdyPt {r : ℝ × ℝ} (hP : ContDiffAt ℝ 2 P (io r)) (hP' : ContDiffAt ℝ 2 P' (io r)) : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r := by
  have hio : ContDiffAt ℝ 2 (fun r => io r) r := io.contDiff.contDiffAt
  rw [gowdyPt_eq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r (hP'.comp r hio)).add (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r (hP.neg.exp.comp r hio)))

/-- **For the points of a metric the wave map equation is the pair of field equations.** -/
theorem field_of_waveAt {r : ℝ × ℝ} (hP : ContDiffAt ℝ 2 P (io r)) (hP' : ContDiffAt ℝ 2 P' (io r)) (h : WaveAt (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r) :
    waveP P P' (io r) = 0 ∧ waveQ P P' (io r) = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : Coord 2 → ℝ, y = fun q => Real.exp (-P q) := ⟨_, rfl⟩
  have hyc : ContDiffAt ℝ 2 y (io r) := by rw [hy]; exact hP.neg.exp
  have eZ : (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) = fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ) := by rw [gowdyPt_eq, hy]
  have e := h.eqn
  rw [eZ] at e
  have cio : ContinuousAt (fun r => io r) r := io.continuous.continuousAt
  have ev : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ P' (io x) ∧ DifferentiableAt ℝ y (io x) :=
    cio.eventually ((eventually_differentiableAt hP').and (eventually_differentiableAt hyc))
  have first : ∀ (v : ℝ × ℝ) (i : Fin 2), io v = Pi.single i 1 → ∀ᶠ x in 𝓝 r,
      fderiv ℝ (fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ)) x v = ((coordPartial i P' (io x) : ℝ) : ℂ) + Complex.I * ((coordPartial i y (io x) : ℝ) : ℂ) :=
    fun v i hv => ev.mono fun x hx => fderiv_pair hx.1 hx.2 hv
  have second : ∀ (v : ℝ × ℝ) (i : Fin 2), io v = Pi.single i 1 →
      dd v (fun r => ((P' (io r) : ℝ) : ℂ) + Complex.I * ((y (io r) : ℝ) : ℂ)) r = ((coordPartial i (coordPartial i P') (io r) : ℝ) : ℂ) + Complex.I * ((coordPartial i (coordPartial i y) (io r) : ℝ) : ℂ) :=
    fun v i hv => by rw [dd_congr (first v i hv), fderiv_pair (differentiableAt_coordPartial hP' i) (differentiableAt_coordPartial hyc i) hv]
  have hp0 := Gowdy.partials_height hP 0
  have hp1 := Gowdy.partials_height hP 1
  rw [← hy] at hp0 hp1
  have e0 : Real.exp (-P (io r)) = y (io r) := by rw [hy]
  rw [e0] at hp0 hp1
  rw [second _ 0 io_t, second _ 1 io_x, (first _ 0 io_t).self_of_nhds, (first _ 1 io_x).self_of_nhds, hp0.1, hp0.2, hp1.1, hp1.2] at e
  have hyp : 0 < y (io r) := by rw [hy]; exact Real.exp_pos _
  have him : ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ).im = y (io r) := by rw [hy, io_eq]; rfl
  have hr0 : io r 0 = r.1 := by rw [io_eq]; rfl
  have he : (Real.exp (-r.1) : ℂ) ^ 2 = ((Real.exp (-2 * io r 0) : ℝ) : ℂ) := by
    rw [hr0, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [him, he] at e
  have hY2 : Real.exp (2 * P (io r)) = (y (io r) ^ 2)⁻¹ := by
    rw [hy]; simp only; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [waveP, waveQ, hY2]
  generalize Real.exp (-2 * io r 0) = E at e ⊢
  generalize y (io r) = Y at e hyp ⊢
  generalize coordPartial 0 P (io r) = P0 at e ⊢
  generalize coordPartial 1 P (io r) = P1 at e ⊢
  generalize coordPartial 0 P' (io r) = Q0 at e ⊢
  generalize coordPartial 1 P' (io r) = Q1 at e ⊢
  generalize coordPartial 0 (coordPartial 0 P) (io r) = P00 at e ⊢
  generalize coordPartial 1 (coordPartial 1 P) (io r) = P11 at e ⊢
  generalize coordPartial 0 (coordPartial 0 P') (io r) = Q00 at e ⊢
  generalize coordPartial 1 (coordPartial 1 P') (io r) = Q11 at e ⊢
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hyp.ne'
  have e2 : ((Y * (Q00 - E * Q11 + 2 * (P0 * Q0 - E * (P1 * Q1))) : ℝ) : ℂ) + ((-(Y ^ 2 * (P00 - E * P11) - (Q0 ^ 2 - E * Q1 ^ 2)) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast at e ⊢
    field_simp at e
    linear_combination e + (-Complex.I * (Y : ℂ) ^ 2 * ((P0 : ℂ) ^ 2 - E * (P1 : ℂ) ^ 2) + 2 * (Y : ℂ) * ((P0 : ℂ) * Q0 - E * (P1 : ℂ) * Q1)) * Complex.I_sq
  have a := congrArg Complex.re e2
  have b := congrArg Complex.im e2
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, Complex.zero_re] at a
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add, Complex.zero_im] at b
  refine ⟨?_, (mul_eq_zero.1 a).resolve_left hyp.ne'⟩
  field_simp
  linear_combination -b

/-- **The points of a periodic metric of class `C²` in one open copy of the table, moved into the table, are a path.** -/
theorem path_of_metric {P P' : Coord 2 → ℝ} {L τ₀ τ₁ σ τ : ℝ} (h0 : τ₀ < σ) (h1 : τ < τ₁) (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) {g : W}
    (hin : ∀ t ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (Gowdy.pt t θ) ∈ tile) : Path L σ τ fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := by
  refine ⟨fun r hr => ?_, fun t _ θ => ?_, fun t ht θ => coe_mem_tileC.2 (hin t ⟨h0.le.trans ht.1, ht.2.trans h1.le⟩ θ)⟩
  · have hm : io r 0 ∈ Ioo τ₀ τ₁ := by rw [io_eq]; exact ⟨h0.trans_le hr.1, hr.2.trans_lt h1⟩
    exact contDiffAt_smul g (contDiffAt_gowdyPt (hP _ hm) (hP' _ hm))
  · simp only [gowdyPt, pP, pP']

/-- **The two laws give the field equations for `P` and `P'`**: if the points of a periodic metric of class `C²`, moved into the table, satisfy the two conservation laws tested with smooth functions, on all closed intervals of times inside `(τ₀, τ₁)`, then `P` and `P'` solve Einstein's field equations there. -/
theorem fieldEquations_of_weakLaw {P P' : Coord 2 → ℝ} {L τ₀ τ₁ : ℝ} (hL : 0 < L) (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) {g : W}
    (hin : ∀ t ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (Gowdy.pt t θ) ∈ tile)
    (H : ∀ σ τ, τ₀ < σ → σ < τ → τ < τ₁ → WeakLaw L σ τ fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) : FieldEquations P P' {r | r 0 ∈ Ioo τ₀ τ₁} := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := ⟨_, rfl⟩
  rw [← hw] at H
  have hm : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → io r 0 ∈ Ioo τ₀ τ₁ := fun r hr => by rw [io_eq]; exact hr
  have sm : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 w r := fun r hr => by rw [hw]; exact contDiffAt_smul g (contDiffAt_gowdyPt (hP _ (hm r hr)) (hP' _ (hm r hr)))
  have up : ∀ r, 0 < (w r).im := fun r => by rw [hw]; exact UpperHalfPlane.im_pos _
  have pw : ∀ t θ, w (t, θ + L) = w (t, θ) := fun t θ => by rw [hw]; simp only [gowdyPt, pP, pP']
  have pd : ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ w (t, θ + L) v = fderiv ℝ w (t, θ) v := fun v t θ => by
    have e : (fun r : ℝ × ℝ => w (r + (0, L))) = w := funext fun r => by rw [show r + (0, L) = (r.1, r.2 + L) by ext <;> simp]; exact pw r.1 r.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := w) (x := (t, θ)) (0, L)
    rw [e] at h1
    rw [h1]; simp
  have wave : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → WaveAt w r := fun r hr => waveAt_of_laws (sm r hr) (up r) fun α β =>
    law_of_weak hL (fun x hx => (cur_line (sm x hx) (up x).ne' α β (1, 0)).1) (fun x hx => (cur_line (sm x hx) (up x).ne' α β (0, 1)).1) (fun t θ => by simp only [dt, pw, pd]) (fun t θ => by simp only [dθ, pw, pd])
      (fun σ τ h0 h01 h1 φ hφ hs h => H σ τ h0 h01 h1 α β φ hφ hs h) hr
  intro q hq
  obtain ⟨r, rfl⟩ : ∃ r : ℝ × ℝ, io r = q := ⟨(q 0, q 1), by rw [io_eq]; funext i; fin_cases i <;> rfl⟩
  have hr : r.1 ∈ Ioo τ₀ τ₁ := by have := hq; rw [io_eq] at this; exact this
  refine field_of_waveAt (hP _ hq) (hP' _ hq) ?_
  have h2 := waveAt_smul g⁻¹ (w := fun r => g • gowdyPt P P' (Gowdy.pt r.1 r.2)) (hw ▸ wave r hr)
  simpa only [inv_smul_smul] using h2

end metric

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.path_of_metric
#print axioms RH.GravityLaw.EinsteinLimit.fieldEquations_of_weakLaw
