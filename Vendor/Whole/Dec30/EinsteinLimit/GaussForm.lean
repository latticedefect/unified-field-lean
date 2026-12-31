import Vendor.Whole.Dec30.EinsteinLimit.Measure

/-!
# Gaussian integrals of a quadratic form, with constants that are powers of the number of points

`Q` is a continuous function on `ℂ^N` with `Q (s ξ) = s² Q ξ` and `Q ξ ≥ c ‖ξ‖²`, `c > 0` (`IsForm2`); `gI Q κ = ∫ e^{−κQ}`.

* `gI_scale`: `gI Q (s κ) = s^{−N} gI Q κ`.
* **`moment_le`**: `∫ Q^k e^{−κQ} ≤ e k! ((N + 1)/κ)^k gI Q κ`. The usual factor `(1 − θ)^{−N}` is at most `e` for `θ = 1/(N + 1)`; no diagonalisation, no determinant.
* `ball_ge`: at least half of the integral comes from the ball of radius `ρ`, as soon as `κ ≥ 2e(N + 1)/(cρ²)`.
* **`lintegral_le_centre`**, `centre_le_lintegral`: on a ball of radius `r` round a configuration `q` of the table the area is Lebesgue measure up to the factors `∏ (Im q_i ∓ r)^{−2}`, and `ratio_le`: the two differ by a factor at most `e` if `8 N r ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology ENNReal

variable {N : ℕ}

/-- A positive form of the second degree. -/
structure IsForm2 (Q : (Fin N → ℂ) → ℝ) (c : ℝ) : Prop where
  cont : Continuous Q
  homog : ∀ (s : ℝ) ξ, Q (s • ξ) = s ^ 2 * Q ξ
  pos : 0 < c
  ge : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ Q ξ

/-- The Gaussian integral. -/
def gI (Q : (Fin N → ℂ) → ℝ) (κ : ℝ) : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal (Real.exp (-κ * Q ξ))

variable {Q : (Fin N → ℂ) → ℝ} {c κ : ℝ}

theorem IsForm2.nonneg (h : IsForm2 Q c) (ξ : Fin N → ℂ) : 0 ≤ Q ξ := (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.ge ξ)

theorem gI_lt_top (h : IsForm2 Q c) (hκ : 0 < κ) : gI Q κ < ⊤ := by
  have h1 := gauss_scale (N := N) (mul_pos hκ h.pos) 0
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (?_ : _ ≤ -(κ * c) * ‖ξ - 0‖ ^ 2))) (h1 ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top gaussI_lt_top)
  rw [sub_zero]
  have := mul_le_mul_of_nonneg_left (h.ge ξ) hκ.le
  linarith

theorem gI_scale (h : IsForm2 Q c) {s : ℝ} (hs : 0 < s) (κ : ℝ) : gI Q (s * κ) = ENNReal.ofReal (s⁻¹ ^ N) * gI Q κ := by
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h1 := Measure.map_addHaar_smul (volume : Measure (Fin N → ℂ)) hs'
  have hm : Measurable fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-κ * Q ξ)) := by have := h.cont; fun_prop
  have h2 : ∫⁻ ζ : Fin N → ℂ, ENNReal.ofReal (Real.exp (-κ * Q (√s • ζ))) = ∫⁻ ξ, ENNReal.ofReal (Real.exp (-κ * Q ξ)) ∂(volume.map (√s • ·)) :=
    (lintegral_map hm (measurable_const_smul _)).symm
  have h3 : ∀ ζ : Fin N → ℂ, Real.exp (-(s * κ) * Q ζ) = Real.exp (-κ * Q (√s • ζ)) := fun ζ => by rw [h.homog, Real.sq_sqrt hs.le]; congr 1; ring
  rw [gI]
  simp only [h3]
  rw [h2, h1, lintegral_smul_measure, smul_eq_mul, finrank_conf, pow_mul, Real.sq_sqrt hs.le, abs_of_pos (by positivity), inv_pow]
  rfl

/-- **The moments of a Gaussian**, with a power of the number of points. -/
theorem moment_le (h : IsForm2 Q c) (hN : 1 ≤ N) (hκ : 0 < κ) (k : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal (Q ξ ^ k * Real.exp (-κ * Q ξ)) ≤ ENNReal.ofReal (Real.exp 1 * k.factorial * (((N : ℝ) + 1) / κ) ^ k) * gI Q κ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set θ : ℝ := 1 / ((N : ℝ) + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  set s : ℝ := (N : ℝ) / ((N : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsθ : s = 1 - θ := by rw [hs, hθ]; field_simp; ring
  have e1 : ∀ ξ, Q ξ ^ k * Real.exp (-κ * Q ξ) ≤ k.factorial * (((N : ℝ) + 1) / κ) ^ k * Real.exp (-(s * κ) * Q ξ) := fun ξ => by
    have a := Real.pow_div_factorial_le_exp (θ * κ * Q ξ) (by have := h.nonneg ξ; positivity) k
    have b : Q ξ ^ k = (((N : ℝ) + 1) / κ) ^ k * (θ * κ * Q ξ) ^ k := by
      rw [← mul_pow]; congr 1; rw [hθ]; field_simp
    have hf : (0 : ℝ) < k.factorial := by positivity
    rw [div_le_iff₀ hf] at a
    have d : Real.exp (-(s * κ) * Q ξ) = Real.exp (θ * κ * Q ξ) * Real.exp (-κ * Q ξ) := by rw [← Real.exp_add, hsθ]; congr 1; ring
    rw [b, d]
    calc _ ≤ (((N : ℝ) + 1) / κ) ^ k * (Real.exp (θ * κ * Q ξ) * k.factorial) * Real.exp (-κ * Q ξ) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (e1 ξ)).trans ?_
  have hC : (0 : ℝ) ≤ k.factorial * (((N : ℝ) + 1) / κ) ^ k := by positivity
  simp only [ENNReal.ofReal_mul hC]
  have hm : Measurable fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-(s * κ) * Q ξ)) := by have := h.cont; fun_prop
  rw [lintegral_const_mul _ hm, show ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(s * κ) * Q ξ)) = gI Q (s * κ) from rfl, gI_scale h hs0, ← mul_assoc, ← ENNReal.ofReal_mul hC]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h2 : s⁻¹ ^ N ≤ Real.exp 1 := by
    have a : s⁻¹ = 1 + 1 / (N : ℝ) := by rw [hs]; field_simp
    have b := Real.add_one_le_exp (1 / (N : ℝ))
    calc s⁻¹ ^ N ≤ Real.exp (1 / (N : ℝ)) ^ N := by rw [a]; exact pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  calc _ ≤ (k.factorial * (((N : ℝ) + 1) / κ) ^ k) * Real.exp 1 := by gcongr
    _ = _ := by ring

/-- **Half of the integral is in a small ball.** -/
theorem ball_ge (h : IsForm2 Q c) (hN : 1 ≤ N) (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) (hκρ : 2 * Real.exp 1 * ((N : ℝ) + 1) / (c * ρ ^ 2) ≤ κ) :
    gI Q κ ≤ 2 * ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) ρ, ENNReal.ofReal (Real.exp (-κ * Q ξ)) := by
  have hc := h.pos
  have hB : MeasurableSet (Metric.closedBall (0 : Fin N → ℂ) ρ) := Metric.isClosed_closedBall.measurableSet
  have hm : Measurable fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-κ * Q ξ)) := by have := h.cont; fun_prop
  have h1 : ∫⁻ ξ in (Metric.closedBall (0 : Fin N → ℂ) ρ)ᶜ, ENNReal.ofReal (Real.exp (-κ * Q ξ)) ≤ 2⁻¹ * gI Q κ := by
    calc _ ≤ ∫⁻ ξ in (Metric.closedBall (0 : Fin N → ℂ) ρ)ᶜ, ENNReal.ofReal ((c * ρ ^ 2)⁻¹ * (Q ξ ^ 1 * Real.exp (-κ * Q ξ))) := by
          refine setLIntegral_mono' hB.compl fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
          have a : c * ρ ^ 2 ≤ Q ξ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hξ.le 2) hc.le).trans (h.ge ξ)
          rw [pow_one, ← mul_assoc]
          refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact a
      _ ≤ ∫⁻ ξ, ENNReal.ofReal ((c * ρ ^ 2)⁻¹ * (Q ξ ^ 1 * Real.exp (-κ * Q ξ))) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (c * ρ ^ 2)⁻¹ * ∫⁻ ξ, ENNReal.ofReal (Q ξ ^ 1 * Real.exp (-κ * Q ξ)) := by
          simp only [ENNReal.ofReal_mul (show 0 ≤ (c * ρ ^ 2)⁻¹ by positivity)]
          exact lintegral_const_mul _ (by have := h.cont; fun_prop)
      _ ≤ ENNReal.ofReal (c * ρ ^ 2)⁻¹ * (ENNReal.ofReal (Real.exp 1 * (1 : ℕ).factorial * (((N : ℝ) + 1) / κ) ^ 1) * gI Q κ) := mul_le_mul_right (moment_le h hN hκ 1) _
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left ?_ _
          rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (by positivity)] at hκρ
          rw [Nat.factorial_one, Nat.cast_one, mul_one, pow_one, inv_mul_eq_div, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) two_pos]
          linarith
  have h2 : gI Q κ = (∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) ρ, ENNReal.ofReal (Real.exp (-κ * Q ξ))) + ∫⁻ ξ in (Metric.closedBall (0 : Fin N → ℂ) ρ)ᶜ, ENNReal.ofReal (Real.exp (-κ * Q ξ)) :=
    (lintegral_add_compl _ hB).symm
  have hfin : gI Q κ ≠ ⊤ := (gI_lt_top h hκ).ne
  have h3 : gI Q κ ≤ (∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) ρ, ENNReal.ofReal (Real.exp (-κ * Q ξ))) + 2⁻¹ * gI Q κ := h2.le.trans (add_le_add_right h1 _)
  set b := ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) ρ, ENNReal.ofReal (Real.exp (-κ * Q ξ)) with hb
  have hbf : b ≠ ⊤ := ne_top_of_le_ne_top hfin (h2 ▸ le_self_add)
  have h4 := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_add hbf (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_inv] at h4
  have h5 : (gI Q κ).toReal ≤ (2 * b).toReal := by
    rw [ENNReal.toReal_mul]
    have : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [this] at h4 ⊢
    linarith
  exact (ENNReal.toReal_le_toReal hfin (by finiteness)).1 h5

/-! ## The area round a configuration -/

theorem lintegral_pi_mono' {μ μ' : Fin N → Measure ℂ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (μ' i)] (h : ∀ i, μ i ≤ μ' i) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ζ, G ζ ∂(Measure.pi μ) ≤ ∫⁻ ζ, G ζ ∂(Measure.pi μ') := by
  classical
  have key : ∀ s : Finset (Fin N), ∀ x, lmarginal μ s G x ≤ lmarginal μ' s G x := fun s => by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hG hi, lmarginal_insert _ hG hi]
      exact (lintegral_mono fun y => ih _).trans (lintegral_mono' (h i) le_rfl)
  have := key Finset.univ (fun _ => 0)
  rwa [← lintegral_eq_lmarginal_univ, ← lintegral_eq_lmarginal_univ] at this

theorem pi_smul_family (μ : Measure ℂ) [SigmaFinite μ] (C : Fin N → ℝ≥0∞) [∀ i, SigmaFinite (C i • μ)] :
    Measure.pi (fun i : Fin N => C i • μ) = (∏ i, C i) • Measure.pi fun _ : Fin N => μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem im_ball {q ζ : Fin N → ℂ} {r : ℝ} (h : ζ ∈ Metric.closedBall q r) (i : Fin N) : (q i).im - r ≤ (ζ i).im ∧ (ζ i).im ≤ (q i).im + r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  have h1 := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (ζ - q) i).trans h)
  rw [Pi.sub_apply, Complex.sub_im, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- **From above.** -/
theorem lintegral_le_centre {q : Fin N → ℂ} {r : ℝ} (hr : ∀ i, r < (q i).im) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) (h0 : ∀ ζ, ζ ∉ Metric.closedBall q r → G ζ = 0) :
    ∫⁻ z, G (cz z) ∂muN N ≤ ENNReal.ofReal (∏ i, (((q i).im - r) ^ 2)⁻¹) * ∫⁻ ζ, G ζ := by
  have : ∀ i, SigmaFinite (ENNReal.ofReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i => (inferInstance : SigmaFinite (Real.toNNReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)))
  rw [lintegral_cz hG]
  calc _ = ∫⁻ ζ in univ.pi fun i => {w : ℂ | (q i).im - r ≤ w.im}, G ζ ∂(Measure.pi fun _ : Fin N => nuT) := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        by_contra hc
        exact hζ (h0 ζ fun h => hc (im_ball h i).1)
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => nuT.restrict {w : ℂ | (q i).im - r ≤ w.im}) := by rw [Measure.restrict_pi_pi]
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => ENNReal.ofReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)) := lintegral_pi_mono' (fun i => nuT_le (sub_pos.2 (hr i))) hG
    _ = _ := by
        rw [pi_smul_family, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]; rfl

/-- **From below.** -/
theorem centre_le_lintegral {q : Fin N → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hin : Metric.closedBall q r ⊆ tc N) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G)
    (h0 : ∀ ζ, ζ ∉ Metric.closedBall q r → G ζ = 0) : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal (∏ i, ((q i).im + r) ^ 2) * ∫⁻ z, G (cz z) ∂muN N := by
  have hq : ∀ i, 0 < (q i).im := fun i => (hin (Metric.mem_closedBall_self hr0) i).2.2.2
  have : ∀ i, SigmaFinite (ENNReal.ofReal (((q i).im + r) ^ 2) • nuT) := fun i => by
    have : IsFiniteMeasure (ENNReal.ofReal (((q i).im + r) ^ 2) • nuT) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  rw [lintegral_cz hG]
  calc _ = ∫⁻ ζ in univ.pi fun i => UpperHalfPlane.coe '' tile ∩ {w : ℂ | w.im ≤ (q i).im + r}, G ζ := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        have hb : ζ ∈ Metric.closedBall q r := by by_contra hc; exact hζ (h0 ζ hc)
        have a := hin hb i
        exact ⟨⟨⟨ζ i, a.2.2.2⟩, ⟨a.1, a.2.1, a.2.2.1⟩, rfl⟩, (im_ball hb i).2⟩
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' tile ∩ {w : ℂ | w.im ≤ (q i).im + r})) := by
        rw [← Measure.restrict_pi_pi]; rfl
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => ENNReal.ofReal (((q i).im + r) ^ 2) • nuT) := lintegral_pi_mono' (fun i => le_nuT (by linarith [hq i])) hG
    _ = _ := by
        rw [pi_smul_family, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]

/-- **The two factors differ by at most `e`** when the radius is at most `1/(8N)` and the heights are at least `3/4`. -/
theorem ratio_le {q : Fin N → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hrN : 8 * N * r ≤ 1) (hr1 : r ≤ 1 / 4) (hq : ∀ i, 3 / 4 ≤ (q i).im) :
    (∏ i, (((q i).im - r) ^ 2)⁻¹) * ∏ i, ((q i).im + r) ^ 2 ≤ Real.exp 1 := by
  rw [← Finset.prod_mul_distrib]
  have h1 : ∀ i, (((q i).im - r) ^ 2)⁻¹ * ((q i).im + r) ^ 2 ≤ Real.exp (8 * r) := fun i => by
    have hy := hq i
    have h2 : 0 < (q i).im - r := by linarith
    have h3 : ((q i).im + r) / ((q i).im - r) ≤ Real.exp (4 * r) := by
      rw [div_le_iff₀ h2]
      have := Real.add_one_le_exp (4 * r)
      nlinarith [mul_le_mul_of_nonneg_right this h2.le, mul_nonneg hr0 (show 0 ≤ (q i).im - r - 1 / 2 by linarith)]
    calc _ = (((q i).im + r) / ((q i).im - r)) ^ 2 := by rw [div_pow, inv_mul_eq_div]
      _ ≤ Real.exp (4 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ ≤ ∏ _i : Fin N, Real.exp (8 * r) := Finset.prod_le_prod (fun i _ => by positivity) fun i _ => h1 i
    _ = Real.exp (N * (8 * r)) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The heights on the table are at least `3/4`. -/
theorem height_ge {q : Fin N → ℂ} (hq : q ∈ tc N) (i : Fin N) : 3 / 4 ≤ (q i).im := by
  obtain ⟨a, b, c, d⟩ := hq i
  rw [Complex.normSq_apply] at c
  nlinarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.moment_le
#print axioms RH.GravityLaw.EinsteinLimit.ball_ge
#print axioms RH.GravityLaw.EinsteinLimit.lintegral_le_centre
#print axioms RH.GravityLaw.EinsteinLimit.centre_le_lintegral
#print axioms RH.GravityLaw.EinsteinLimit.ratio_le
