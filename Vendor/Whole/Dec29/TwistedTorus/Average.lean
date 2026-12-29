import Vendor.Whole.Dec29.TwistedTorus.Weak

/-!
# The average over the gauge group, and the twisted partition function at weak coupling

`B` is a flat twisted field on a finite lattice `X` with a gap (`Gapped`), whose only gauge symmetries are `±1` (`Rigid`), and `c i` are finitely many central signs such that the zeros of the action are the gauge orbits of
the `flip (c i) 1`, all different (`Zeros`).

* `sites_limit`: Laplace's method on the gauge group, uniformly in the field near the flat one. There are two minima, `g = 1` and `g = −1`, and they move with the field.
* **`weak_limit`**: `((√β)¹² gam(β)³)^{|X|} ∫ e^{−β act} → (number of the c i) · ∫ e^{−q1} / (2 ∫ e^{−q0})`, with the two Gaussian integrals of `Squares.lean`.

Why it is here: this is the partition function of a fixed twisted box as the coupling goes to zero, up to one factor for each site that is the same on every box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 Filter Topology MeasureTheory Metric Set
open scoped Quaternion

namespace Bg

variable {X : Type} [Fintype X] (B : Bg X)

/-- The only gauge transformations that keep the flat field are `±1`. -/
def Rigid : Prop := ∀ g : X → SUN 2, (∀ μ, B.T μ g = g) → (fun x => qu (g x)) = (1 : QS X) ∨ (fun x => qu (g x)) = (-1 : QS X)

/-- The quadratic form on the sites. -/
def q0 (ξ : QS X) : ℝ := 1 / 2 * ∑ x, ‖B.L0 ξ x‖ ^ 2

/-- The function on `ℍ^{sites}`, with the field as a parameter. -/
def f0 (r : ℝ) (u : Lk X) (y : QS X) : ℝ := B.gg r (B.gact (rtS y) u) + ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2

theorem quL_gact {y : QS X} (hy : ∀ x, y x ≠ 0) (u : Lk X) : quL (B.gact (rtS y) u) = B.gq (fun x => nrm (y x)) (quL u) := by
  funext x μ
  have h := congrFun (B.Tq_qu μ (rtS y)) x
  have e : (fun x => qu (rtS y x)) = fun x => nrm (y x) := by funext x; exact qu_rt' (hy x)
  rw [e] at h
  show qu (rtS y x * u x μ * (B.T μ (rtS y) x)⁻¹) = nrm (y x) * qu (u x μ) * star (B.Tq μ (fun x => nrm (y x)) x)
  rw [qu_mul, qu_mul, qu_inv, h]
  congr 2
  exact qu_rt' (hy x)

theorem sq_F0 {y : QS X} (hy : ∀ x, y x ≠ 0) (u : Lk X) :
    1 / 2 * ∑ x, ‖B.F0 (y, quL u) x‖ ^ 2 = 1 / 2 * ∑ x, ‖B.gf (quL (B.gact (rtS y) u)) x‖ ^ 2 + ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2 := by
  have h : ∀ x, ‖B.F0 (y, quL u) x‖ ^ 2 = ‖B.gf (quL (B.gact (rtS y) u)) x‖ ^ 2 + (‖y x‖ - 1) ^ 2 := fun x => by
    rw [quL_gact B hy]
    exact norm_sq_add_coe (B.gf_re _ x) _
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem f0_neg (r : ℝ) (u : Lk X) {y : QS X} (hy : ∀ x, y x ≠ 0) : B.f0 r u (-y) = B.f0 r u y := by
  have hy' : ∀ x, (-y) x ≠ 0 := fun x => neg_ne_zero.2 (hy x)
  have h1 : quL (B.gact (rtS (-y)) u) = quL (B.gact (rtS y) u) := by
    rw [quL_gact B hy, quL_gact B hy']
    have e : (fun x => nrm ((-y) x)) = -fun x => nrm (y x) := by funext x; exact nrm_neg _
    rw [e]
    funext x μ
    simp only [gq, map_neg, Pi.neg_apply, star_neg, neg_mul, mul_neg, neg_neg]
  unfold f0
  rw [quL_injective h1]
  simp only [Pi.neg_apply, norm_neg]

theorem q0_neg (ξ : QS X) : B.q0 (-ξ) = B.q0 ξ := by
  unfold q0; simp only [map_neg, Pi.neg_apply, norm_neg]

theorem f0_low (r : ℝ) (u : Lk X) (y : QS X) : ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2 ≤ B.f0 r u y := by
  unfold f0; linarith [B.gg_nonneg r (B.gact (rtS y) u)]

theorem continuous_gactL (u : Lk X) : Continuous fun g : X → SUN 2 => B.gact g u := by unfold gact T; fun_prop
theorem continuous_gactR (g : X → SUN 2) : Continuous fun u : Lk X => B.gact g u := by unfold gact T; fun_prop
theorem continuous_gactS : Continuous fun p : Lk X × (X → SUN 2) => B.gact p.2 p.1 := by unfold gact T; fun_prop

/-- The gauge fixing along an orbit. -/
theorem continuous_ggL (r : ℝ) (u : Lk X) : Continuous fun g : X → SUN 2 => B.gg r (B.gact g u) := Continuous.comp (g := B.gg r) (B.continuous_gg r) (B.continuous_gactL u)
theorem continuous_ggS (r : ℝ) : Continuous fun p : Lk X × (X → SUN 2) => B.gg r (B.gact p.2 p.1) := Continuous.comp (g := B.gg r) (B.continuous_gg r) B.continuous_gactS

/-- Near a field whose whole orbit is off the zeros of the gauge fixing, it stays bounded below on a compact set of gauge transformations. -/
theorem tube (r : ℝ) (v : Lk X) {K : Set (X → SUN 2)} (hK : IsCompact K) (h : ∀ g ∈ K, 0 < B.gg r (B.gact g v)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ u in 𝓝 v, ∀ g ∈ K, κ < B.gg r (B.gact g u) := by
  obtain ⟨κ, hκ, hκK⟩ := pos_below hK (B.continuous_ggL r v) h
  refine ⟨κ / 2, half_pos hκ, hK.eventually_forall_of_forall_eventually fun g hg => ?_⟩
  exact (B.continuous_ggS r).continuousAt.eventually (lt_mem_nhds (show κ / 2 < B.gg r (B.gact g v) by linarith [hκK g hg]))

theorem measurable_f0 (r : ℝ) (u : Lk X) : Measurable (B.f0 r u) := by
  have hc := B.continuous_ggL r u
  have h2 : Measurable fun y : QS X => ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2 := (by fun_prop : Continuous fun y : QS X => ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2).measurable
  exact (hc.measurable.comp measurable_rtS).add h2

theorem integral_f0 (r : ℝ) (u : Lk X) {β : ℝ} (hβ : 0 < β) :
    ∫ y, exp (-(β * B.f0 r u y)) = gam β ^ Fintype.card X * gfix (siteHaar X) B.gact (B.gg r) β u := by
  have hc : Continuous fun g : X → SUN 2 => exp (-(β * B.gg r (B.gact g u))) := by
    have := B.continuous_ggL r u
    fun_prop
  unfold gfix
  rw [← integral_sites hβ hc.measurable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show exp _ = (∏ x, wt β (y x)) * exp _
  rw [prod_wt_sites, ← exp_add]
  congr 1
  unfold f0 rtS; ring

theorem gact_one_eq {g : X → SUN 2} (h : B.gact g 1 = 1) (μ : Fin 4) : B.T μ g = g := by
  funext x
  have := congrFun (congrFun h x) μ
  change g x * 1 * (B.T μ g x)⁻¹ = 1 at this
  rw [mul_one, mul_inv_eq_one] at this
  exact this.symm

theorem act_one : B.act 1 = 0 := by
  have h : ∀ x μ ν, B.face 1 x μ ν = 1 := fun x μ ν => by
    have e : ∀ κ, (fun y => (1 : Lk X) y κ) = fun _ => 1 := fun _ => rfl
    simp only [face, e, T_one]
    show (1 : SUN 2) * 1 * 1⁻¹ * 1⁻¹ = 1
    group
  unfold act
  simp only [h]
  simp [plaq_eq, qu_one]

variable [Nonempty X]

theorem one_ne_neg : (1 : QS X) ≠ -1 := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : (1 : ℍ[ℝ]) = -1 := congrFun h x
  have h2 := congrArg QuaternionAlgebra.re h1
  norm_num at h2

/-- **Laplace's method on the gauge group**, uniformly in the field near the flat one. -/
theorem sites_limit {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) (hR : B.Rigid) {r : ℝ} (hr : 0 < r) (hpen : ∀ u : Lk X, B.act u = 0 → B.gg r u = 0 → u = 1) :
    Tendsto (fun z : ℝ × Lk X => (√z.1) ^ (4 * Fintype.card X) * gam z.1 ^ Fintype.card X * gfix (siteHaar X) B.gact (B.gg r) z.1 z.2) (atTop ×ˢ 𝓝 1) (𝓝 (2 * ∫ ξ, exp (-B.q0 ξ))) := by
  classical
  have hq : QForm B.q0 := qform_of_inj B.L0 (B.L0_bij hm hB).1
  have hint : ∀ u, Integrable (fun y => exp (-B.f0 r u y)) := fun u => integrable_wtS.mono' (by have := B.measurable_f0 r u; fun_prop) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]; exact B.f0_low r u y)
  have hle : ∀ u, ∫ y, exp (-B.f0 r u y) ≤ ∫ y : QS X, exp (-∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2) := fun u =>
    integral_mono (hint u) integrable_wtS fun y => exp_le_exp.2 (neg_le_neg (B.f0_low r u y))
  have h := laplace (volume : Measure (QS X)) (P := Lk X) (l := 𝓝 1) (f := B.f0 r) (q := B.q0) hq {1, -1} (B.measurable_f0 r)
    (fun u y => (Finset.sum_nonneg fun x _ => by positivity).trans (B.f0_low r u y)) hint hle ?_ ?_
  · rw [Finset.card_pair one_ne_neg, finrank_QS] at h
    refine h.congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 (1 : Lk X))] with z hz
    rw [B.integral_f0 r z.2 hz, mul_assoc]
  · -- near `1` and `−1`
    intro η hη
    obtain ⟨c, hc, hl⟩ := hq.low
    set C : ℝ := Fintype.card X * (‖B.L0‖ + 1) / c with hC
    have hC0 : 0 ≤ C := by positivity
    set η₁ := min 1 (η / (C + 1)) with hη₁
    have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
    have hF0 : B.F0 (1, 1) = 0 := by
      have e : (fun y => nrm ((1 : QS X) y)) = 1 := by funext y; exact nrm_one
      have e2 : B.gq 1 (1 : QL X) = 1 := by
        funext x μ
        show (1 : ℍ[ℝ]) * 1 * star (qu (B.b μ x) * 1 * star (qu (B.b μ x))) = 1
        rw [mul_one, mul_one, qu_mul_star, star_one, mul_one]
      have h : ∀ μ, aL μ (1 : QL X) = 0 := fun μ => by funext y; exact Quaternion.im_one
      funext x
      simp only [F0, e, e2, gf_apply, h]
      simp
    obtain ⟨r₁, hr₁, h1⟩ := moving_zero B.strict_F0 (fun h => rfl) hF0 (B.L0_bij hm hB) hη₁0
    -- near `(1, 1)` no site is zero and the penalty is zero
    have hnz : ∀ᶠ y : QS X in 𝓝 1, ∀ x, y x ≠ 0 := eventually_all.2 fun x => (continuous_apply x).continuousAt.eventually_ne one_ne_zero
    have hpn : ∀ᶠ p : QS X × QL X in 𝓝 (1, 1), dist (B.gq (fun x => nrm (p.1 x)) p.2) 1 < r := by
      have hc1 : ContinuousAt (fun p : QS X × QL X => B.gq (fun x => nrm (p.1 x)) p.2) (1, 1) := B.strict_gq.continuousAt
      have := hc1.dist (continuousAt_const (y := (1 : QL X)))
      refine this.eventually (gt_mem_nhds ?_)
      have e : (fun y => nrm ((1 : QS X) y)) = 1 := by funext y; exact nrm_one
      have e2 : B.gq 1 (1 : QL X) = 1 := by
        funext x μ
        show (1 : ℍ[ℝ]) * 1 * star (qu (B.b μ x) * 1 * star (qu (B.b μ x))) = 1
        rw [mul_one, mul_one, qu_mul_star, star_one, mul_one]
      show dist (B.gq (fun y => nrm ((1 : QS X) y)) 1) 1 < r
      rw [e, e2, dist_self]; exact hr
    rw [nhds_prod_eq] at hpn
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hpn
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hnz.and hpa)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr => ?_⟩
    have hqu : Tendsto (quL (X := X)) (𝓝 1) (𝓝 1) := by have := (continuous_quL (X := X)).tendsto 1; rwa [quL_one] at this
    filter_upwards [hqu.eventually (h1 ρ hρ (hρr.trans (min_le_left _ _))), hqu.eventually hpb] with u hu1 hu2
    obtain ⟨ξ, hξ1, hξ2, hξ3⟩ := hu1
    have main : ∀ y ∈ ball (1 : QS X) ρ, |B.f0 r u y - B.q0 (y - ξ)| ≤ η * B.q0 (y - ξ) := fun y hy => by
      obtain ⟨hy1, hy2⟩ := h2 y (ball_subset_ball (hρr.trans (min_le_right _ _)) hy)
      have hp0 : pen r (B.gact (rtS y) u) = 0 := by
        unfold pen; rw [quL_gact B hy1]
        have : dist (B.gq (fun x => nrm (y x)) (quL u)) 1 < r := hpab hy2 hu2
        exact max_eq_left (by linarith)
      have e : B.f0 r u y = 1 / 2 * ∑ x, ‖B.F0 (y, quL u) x‖ ^ 2 := by rw [B.sq_F0 hy1]; unfold f0 gg; rw [hp0]; ring
      rw [e]
      have h3 := local_of_deriv (F := fun y => B.F0 (y, quL u)) (L := B.L0) (q := B.q0) hc (fun _ => rfl) hl hη₁0.le (min_le_left _ _) (hξ3 y hy)
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hq.nonneg _))
      calc η₁ * C ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
        _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    intro c' hc'
    rcases Finset.mem_insert.1 hc' with rfl | hc'
    · exact ⟨ξ, hξ1, main⟩
    · rw [Finset.mem_singleton] at hc'
      subst hc'
      refine ⟨-ξ, by rw [← norm_neg]; simpa [sub_eq_add_neg, add_comm] using hξ1, fun y hy => ?_⟩
      have hy' : -y ∈ ball (1 : QS X) ρ := by
        rw [mem_ball_iff_norm] at hy ⊢
        rw [← norm_neg]; simpa [sub_eq_add_neg, add_comm] using hy
      have hy1 := (h2 (-y) (ball_subset_ball (hρr.trans (min_le_right _ _)) hy')).1
      have e1 : B.f0 r u y = B.f0 r u (-y) := by have := B.f0_neg r u hy1; rwa [neg_neg] at this
      have e2 : B.q0 (y - -ξ) = B.q0 (-y - ξ) := by rw [← B.q0_neg]; congr 1; abel
      rw [e1, e2]
      exact main (-y) hy'
  · -- away from them
    intro ρ hρ
    set δ := min (ρ / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hρ) (by norm_num)
    have hqS : Continuous fun g : X → SUN 2 => (fun x => qu (g x) : QS X) := continuous_pi fun x => continuous_qu.comp (continuous_apply x)
    have hK : IsCompact {g : X → SUN 2 | ρ / 2 ≤ dist (fun x => qu (g x) : QS X) 1 ∧ ρ / 2 ≤ dist (fun x => qu (g x) : QS X) (-1)} :=
      ((isClosed_le continuous_const (hqS.dist continuous_const)).inter (isClosed_le continuous_const (hqS.dist continuous_const))).isCompact
    obtain ⟨κ, hκ, htube⟩ := B.tube r 1 hK fun g hg => by
      refine lt_of_le_of_ne (B.gg_nonneg r _) fun h0 => ?_
      have h1 := hpen (B.gact g 1) (by rw [act_gact, act_one]) h0.symm
      rcases hR g (B.gact_one_eq h1) with h2 | h2
      · have := hg.1; rw [h2, dist_self] at this; linarith
      · have := hg.2; rw [h2, dist_self] at this; linarith
    refine ⟨min κ (1 / 2 * δ ^ 2), lt_min hκ (by positivity), htube.mono fun u hu y hy => ?_⟩
    have hy1 : ρ ≤ dist y 1 := hy 1 (Finset.mem_insert_self _ _)
    have hy2 : ρ ≤ dist y (-1) := hy (-1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases hnear : ∀ x, |‖y x‖ - 1| < δ
    · refine (min_le_left _ _).trans ?_
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      obtain ⟨h0, h1⟩ := near_dir (min_le_left _ _) hδ1 hy1 hnear hρ
      have h2 := (near_dir (min_le_left _ _) hδ1 hy2 hnear hρ).2
      have e : (fun x => qu (rtS y x) : QS X) = fun x => nrm (y x) := by funext x; exact qu_rt' (h0 x)
      have h3 := hu (rtS y) ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩
      have h4 : 0 ≤ ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      unfold f0
      linarith
    · push Not at hnear
      obtain ⟨x, hx⟩ := hnear
      refine (min_le_right _ _).trans (le_trans ?_ (B.f0_low r u y))
      have h1 : 1 / 2 * δ ^ 2 ≤ 1 / 2 * (‖y x‖ - 1) ^ 2 := by rw [← sq_abs (‖y x‖ - 1)]; gcongr
      exact h1.trans (Finset.single_le_sum (f := fun x => 1 / 2 * (‖y x‖ - 1) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ x))

/-! ## The limit -/

omit [Nonempty X] in
/-- The average does not see a gauge transformation of the field. -/
theorem gfix_gact (G : Lk X → ℝ) (β : ℝ) (h : X → SUN 2) (u : Lk X) : gfix (siteHaar X) B.gact G β (B.gact h u) = gfix (siteHaar X) B.gact G β u := by
  have hmp : MeasurePreserving (fun g : X → SUN 2 => fun x => g x * h x) (siteHaar X) (siteHaar X) := measurePreserving_pi _ _ fun x => measurePreserving_mul_right (sunHaar 2) (h x)
  let e : (X → SUN 2) ≃ᵐ (X → SUN 2) :=
    { toFun := fun g x => g x * h x
      invFun := fun g x => g x * (h x)⁻¹
      left_inv := fun g => by funext x; simp
      right_inv := fun g => by funext x; simp
      measurable_toFun := hmp.measurable
      measurable_invFun := measurable_pi_lambda _ fun x => (measurable_pi_apply x).mul_const _ }
  unfold gfix
  simp only [gact_mul]
  exact (show MeasurePreserving e (siteHaar X) (siteHaar X) from hmp).integral_comp' (g := fun g => exp (-(β * G (B.gact g u))))

/-- The zeros of the action: the orbits of finitely many central flips of the flat field, all different. -/
structure Zeros {ι : Type} (c : ι → X → Fin 4 → SUN 2) : Prop where
  sgn : ∀ i, B.Sgn (c i)
  orbit : ∀ u : Lk X, B.act u = 0 → ∃ i g, u = B.gact g (flip (c i) 1)
  apart : ∀ i j, i ≠ j → ∀ g, B.gact g (flip (c i) (flip (c j) 1)) ≠ 1

/-- The scaled average over the gauge group. -/
def sav (r : ℝ) (z : ℝ × Lk X) : ℝ := (√z.1) ^ (4 * Fintype.card X) * gam z.1 ^ Fintype.card X * gfix (siteHaar X) B.gact (B.gg r) z.1 z.2

omit [Nonempty X] in
theorem sav_gact (r : ℝ) (β : ℝ) (h : X → SUN 2) (u : Lk X) : B.sav r (β, B.gact h u) = B.sav r (β, u) := by
  unfold sav; simp only; rw [B.gfix_gact]

omit [Nonempty X] in
/-- Near a zero of the action on another orbit the average is nothing. -/
theorem off_limit {r : ℝ} (hpen : ∀ u : Lk X, B.act u = 0 → B.gg r u = 0 → u = 1) {v : Lk X} (hav : B.act v = 0) (hv : ∀ g, B.gact g v ≠ 1) :
    Tendsto (B.sav r) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
  obtain ⟨κ, hκ, htube⟩ := B.tube r v isCompact_univ fun g' _ => by
    refine lt_of_le_of_ne (B.gg_nonneg r _) fun h0 => ?_
    exact hv g' (hpen _ (by rw [act_gact, hav]) h0.symm)
  have hw : ∀ (k n : ℕ) (β : ℝ), 0 < β → 0 < (√β) ^ k * gam β ^ n := fun k n β hβ => mul_pos (pow_pos (sqrt_pos.2 hβ) k) (pow_pos (gam_pos hβ) n)
  have hd := (decay (4 * Fintype.card X) (Fintype.card X) hκ).comp (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 v) atTop)
  refine squeeze_zero' ?_ ?_ hd
  · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 v)] with z hz
    exact mul_nonneg (hw _ _ _ hz).le (gfix_nonneg _ _)
  · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 v), htube.prod_inr atTop] with z hz h2
    refine mul_le_mul_of_nonneg_left ?_ (hw _ _ _ hz).le
    have hcz : Continuous fun g' : X → SUN 2 => exp (-(z.1 * B.gg r (B.gact g' z.2))) := by
      have := B.continuous_ggL r z.2
      fun_prop
    have h3 := integral_mono (compact_integrable (m := siteHaar X) hcz) (integrable_const (exp (-(z.1 * κ)))) fun g' =>
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (h2 g' (mem_univ _)).le hz.le))
    simpa [gfix] using h3

/-- Near one zero of the action, one flip brings the field to the flat one and the others do not. -/
theorem flip_limit {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) (hR : B.Rigid) {ι : Type} [DecidableEq ι] {c : ι → X → Fin 4 → SUN 2} (hc : B.Zeros c) {r : ℝ} (hr : 0 < r)
    (hpen : ∀ u : Lk X, B.act u = 0 → B.gg r u = 0 → u = 1) (i j : ι) (g : X → SUN 2) :
    Tendsto (fun z : ℝ × Lk X => B.sav r (z.1, flip (c i) z.2)) (atTop ×ˢ 𝓝 (B.gact g (flip (c j) 1))) (𝓝 (if i = j then 2 * ∫ ξ, exp (-B.q0 ξ) else 0)) := by
  set v : Lk X := flip (c i) (flip (c j) 1) with hv
  set a : Lk X → Lk X := fun u' => B.gact (fun x => (g x)⁻¹) (flip (c i) u') with ha
  have hact : Continuous a := Continuous.comp (g := B.gact fun x => (g x)⁻¹) (B.continuous_gactR _) (continuous_flip (c i))
  have hav : a (B.gact g (flip (c j) 1)) = v := by
    show B.gact (fun x => (g x)⁻¹) (flip (c i) (B.gact g (flip (c j) 1))) = v
    rw [← gact_flip (hc.sgn i), gact_mul, show (fun x => (g x)⁻¹ * g x) = fun _ => (1 : SUN 2) from funext fun x => inv_mul_cancel _, gact_one]
  have hmove : Tendsto a (𝓝 (B.gact g (flip (c j) 1))) (𝓝 v) := by rw [← hav]; exact hact.tendsto _
  have hprod : Tendsto (fun z : ℝ × Lk X => (z.1, a z.2)) (atTop ×ˢ 𝓝 (B.gact g (flip (c j) 1))) (atTop ×ˢ 𝓝 v) :=
    tendsto_fst.prodMk (hmove.comp tendsto_snd)
  have hlim : Tendsto (B.sav r) (atTop ×ˢ 𝓝 v) (𝓝 (if i = j then 2 * ∫ ξ, exp (-B.q0 ξ) else 0)) := by
    by_cases hij : i = j
    · have hv1 : v = 1 := by
        subst hij
        funext x μ
        show c i x μ * (c i x μ * 1) = 1
        rw [mul_one, (hc.sgn i).sq]
      rw [hv1, if_pos hij]
      exact B.sites_limit hm hB hR hr hpen
    · rw [if_neg hij]
      exact B.off_limit hpen (by rw [hv, act_flip (hc.sgn i), act_flip (hc.sgn j), act_one]) (hc.apart i j hij)
  refine (hlim.comp hprod).congr fun z => ?_
  exact B.sav_gact r z.1 _ _

/-- **The twisted partition function at weak coupling.** -/
theorem weak_limit {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) (hR : B.Rigid) {ι : Type} [Fintype ι] {c : ι → X → Fin 4 → SUN 2} (hc : B.Zeros c) :
    Tendsto (fun β => ((√β) ^ 12 * gam β ^ 3) ^ Fintype.card X * ∫ u, exp (-(β * B.act u)) ∂lkHaar X) atTop
      (𝓝 (Fintype.card ι * (∫ h, exp (-B.q1 h)) / (2 * ∫ ξ, exp (-B.q0 ξ)))) := by
  classical
  obtain ⟨r, hr, hpen⟩ := B.exists_pen hm hB
  have hq0 : QForm B.q0 := qform_of_inj B.L0 (B.L0_bij hm hB).1
  have hj : 0 < 2 * ∫ ξ, exp (-B.q0 ξ) := mul_pos two_pos (hq0.integral_pos volume)
  have hw : ∀ (k n : ℕ) (β : ℝ), 0 < β → 0 < (√β) ^ k * gam β ^ n := fun k n β hβ => mul_pos (pow_pos (sqrt_pos.2 hβ) k) (pow_pos (gam_pos hβ) n)
  set N := Fintype.card X with hN
  have hquot : ∀ β, 0 < β → (√β) ^ (16 * N) * gam β ^ (4 * N) / ((√β) ^ (4 * N) * gam β ^ N) = (√β) ^ (12 * N) * gam β ^ (3 * N) := fun β hβ => by
    rw [div_eq_iff (hw _ _ β hβ).ne']
    have e1 : (√β) ^ (16 * N) = (√β) ^ (12 * N) * (√β) ^ (4 * N) := by rw [← pow_add]; congr 1; ring
    have e2 : gam β ^ (4 * N) = gam β ^ (3 * N) * gam β ^ N := by rw [← pow_add]; congr 1; ring
    rw [e1, e2]; ring
  have hN' : ∀ u : Lk X, B.act u = 0 → Tendsto (fun z : ℝ × Lk X => (√z.1) ^ (4 * N) * gam z.1 ^ N * ∑ i, gfix (siteHaar X) B.gact (B.gg r) z.1 (flip (c i) z.2)) (atTop ×ˢ 𝓝 u) (𝓝 (2 * ∫ ξ, exp (-B.q0 ξ))) := by
    intro u hu
    obtain ⟨j, g, rfl⟩ := hc.orbit u hu
    have hsum := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => B.flip_limit hm hB hR hc hr hpen i j g
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
    refine hsum.congr fun z => ?_
    rw [Finset.mul_sum]
    rfl
  have hd1 : ∀ κ : ℝ, 0 < κ → Tendsto (fun β => (√β) ^ (16 * N) * gam β ^ (4 * N) / ((√β) ^ (4 * N) * gam β ^ N) * exp (-(β * κ))) atTop (𝓝 0) := fun κ hκ =>
    (decay (12 * N) (3 * N) hκ).congr' ((eventually_gt_atTop 0).mono fun β hβ => by beta_reduce; rw [hquot β hβ])
  have h := orbit_limit (μ := lkHaar X) (ν := siteHaar X) (S := B.act) (G := B.gg r) (act := B.gact) (fl := fun i => flip (c i)) B.continuous_act B.act_nonneg (B.continuous_gg r) (B.gg_nonneg r)
    B.continuous_gact B.mp_gact B.act_gact (fun i => continuous_flip (c i)) (fun i => mp_flip (c i)) (fun i u => act_flip (hc.sgn i) u)
    (ω := fun β => (√β) ^ (4 * N) * gam β ^ N) (ω₂ := fun β => (√β) ^ (16 * N) * gam β ^ (4 * N)) hj (hw _ _) (hw _ _) hN' (B.links_limit hm hB hr hpen) hd1 fun κ hκ => decay (16 * N) (4 * N) hκ
  refine h.congr' ((eventually_gt_atTop 0).mono fun β hβ => ?_)
  beta_reduce
  rw [hquot β hβ, mul_pow, ← pow_mul, ← pow_mul]

end Bg

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.Bg.sites_limit
#print axioms RH.TwistedTorus.Bg.weak_limit
