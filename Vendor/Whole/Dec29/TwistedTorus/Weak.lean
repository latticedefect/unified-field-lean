import Vendor.Whole.Dec29.TwistedTorus.Squares
import Vendor.Whole.Dec29.TwistedTorus.Orbit

/-!
# The twisted partition function at weak coupling

`B` is a flat twisted field on a finite lattice `X` with a gap (`Gapped`), whose only gauge symmetries are `±1` (`Rigid`), and `c i` are finitely many central signs such that the zeros of the action are the gauge orbits of
the `flip (c i) 1`, all different (`Zeros`).

This file does the links; the gauge group and the limit itself (`weak_limit`) are in `Average.lean`.

* `gg r`: the function that fixes the gauge, `½ |gf|²` plus a penalty that is zero within `r` of the flat field. `exists_pen`: for some `r` the action and `gg r` vanish together only at the flat field.
* `links_limit`: Laplace's method on the links.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 Filter Topology MeasureTheory Metric Set
open scoped Quaternion

scoped instance haar_pi {κ A : Type*} [Fintype κ] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A] [(volume : Measure A).IsAddHaarMeasure] :
    (volume : Measure (κ → A)).IsAddHaarMeasure := by
  have : ProperSpace A := FiniteDimensional.proper_real A
  have : SecondCountableTopology A := secondCountable_of_proper
  rw [volume_pi]; infer_instance

/-- Powers of `β` and of the mass of the weight are nothing against `e^{−βc}`. -/
theorem decay (k m : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun β => (√β) ^ k * gam β ^ m * exp (-(β * c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => β ^ ((k : ℝ) / 2) * exp (-c * β)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) c hc
  have h2 := h1.mul_const (gam 1 ^ m)
  rw [zero_mul] at h2
  refine squeeze_zero' ((eventually_ge_atTop 1).mono fun β hβ => ?_) ((eventually_ge_atTop 1).mono fun β hβ => ?_) h2
  · have := gam_pos (show (0 : ℝ) < β by linarith); positivity
  · have hβ0 : (0 : ℝ) < β := by linarith
    have e1 : (√β) ^ k = β ^ ((k : ℝ) / 2) := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hβ0.le]; congr 1; ring
    have h3 : gam β ^ m ≤ gam 1 ^ m := pow_le_pow_left₀ (gam_pos hβ0).le (gam_le hβ) m
    have e2 : exp (-(β * c)) = exp (-c * β) := by congr 1; ring
    rw [e1, e2]
    have h4 : 0 ≤ β ^ ((k : ℝ) / 2) * exp (-c * β) := by positivity
    calc _ = β ^ ((k : ℝ) / 2) * exp (-c * β) * gam β ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

theorem dist_nrm {v : ℍ[ℝ]} (hv : v ≠ 0) : ‖v - nrm v‖ = |‖v‖ - 1| := by
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have e : v - nrm v = ((‖v‖ - 1) * ‖v‖⁻¹) • v := by
    rw [nrm, sub_mul, mul_inv_cancel₀ h0, one_mul, sub_smul, one_smul]
  rw [e, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ h0, mul_one, Real.norm_eq_abs]

namespace Bg

variable {X : Type} [Fintype X] (B : Bg X)

/-- The directions of the links, in the group. -/
def rtL (w : QL X) : Lk X := fun x μ => rt (w x μ)
/-- The directions at the sites, in the group. -/
def rtS (y : QS X) : X → SUN 2 := fun x => rt (y x)

theorem continuous_quL : Continuous (quL (X := X)) := by
  unfold quL
  exact continuous_pi fun x => continuous_pi fun μ => continuous_qu.comp (by fun_prop)

theorem quL_injective : Function.Injective (quL (X := X)) := fun u v h => by
  funext x μ; exact qu_injective (congrFun (congrFun h x) μ)

theorem quL_one : quL (1 : Lk X) = 1 := by funext x μ; exact qu_one

theorem quL_rtL {w : QL X} (hw : ∀ x μ, w x μ ≠ 0) : quL (rtL w) = nL w := by funext x μ; exact qu_rt' (hw x μ)

/-- The penalty for being further than `r` from the flat field. -/
def pen (r : ℝ) (u : Lk X) : ℝ := max 0 (dist (quL u) 1 - r)

/-- **The function that fixes the gauge.** -/
def gg (r : ℝ) (u : Lk X) : ℝ := 1 / 2 * ∑ x, ‖B.gf (quL u) x‖ ^ 2 + pen r u

theorem pen_nonneg (r : ℝ) (u : Lk X) : 0 ≤ pen r u := le_max_left _ _

theorem gg_nonneg (r : ℝ) (u : Lk X) : 0 ≤ B.gg r u := add_nonneg (by positivity) (pen_nonneg r u)

theorem continuous_gf : Continuous B.gf := LinearMap.continuous_of_finiteDimensional _

theorem continuous_gg (r : ℝ) : Continuous (B.gg r) := by
  have h1 : Continuous fun u : Lk X => B.gf (quL u) := B.continuous_gf.comp continuous_quL
  have h2 : Continuous fun u : Lk X => dist (quL u) 1 := continuous_quL.dist continuous_const
  unfold gg pen
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ => (((continuous_apply x).comp h1).norm).pow 2)).add (continuous_const.max (h2.sub continuous_const))

/-- Off zero links, the squares of `F1` are the action, the gauge function and the lengths. -/
theorem sq_F1 {w : QL X} (hw : ∀ x μ, w x μ ≠ 0) :
    1 / 2 * ∑ k, ‖B.F1 w k‖ ^ 2 = B.act (rtL w) + 1 / 2 * ∑ x, ‖B.gf (quL (rtL w)) x‖ ^ 2 + ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, act_eq_sq, quL_rtL hw]
  have e1 : ∑ p : X × Fin 4 × Fin 4, ‖B.F1 w (Sum.inl p)‖ ^ 2 = ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖B.opn (nL w) x μ ν‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : μ < ν <;> simp [F1, h]
  have e3 : ∑ p : X × Fin 4, ‖B.F1 w (Sum.inr (Sum.inr p))‖ ^ 2 = ∑ x, ∑ μ, (‖w x μ‖ - 1) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => ?_
    show ‖((‖w x μ‖ - 1 : ℝ) : ℍ[ℝ])‖ ^ 2 = _
    rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  have e2 : ∑ x : X, ‖B.F1 w (Sum.inr (Sum.inl x))‖ ^ 2 = ∑ x, ‖B.gf (nL w) x‖ ^ 2 := rfl
  rw [e1, e2, e3]
  simp only [← Finset.mul_sum]
  ring

theorem L1_low {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) : ∃ c : ℝ, 0 < c ∧ ∀ h, c * ‖h‖ ≤ ‖B.L1 h‖ := by
  obtain ⟨K, hK, hA⟩ := (B.L1 : QL X →ₗ[ℝ] (Idx X → ℍ[ℝ])).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (B.L1_inj hm hB))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun h => ?_⟩
  rw [inv_mul_le_iff₀ hK']
  simpa using hA.le_mul_dist h 0

/-- **For some `r` the action and the gauge fixing vanish together only at the flat field.** -/
theorem exists_pen {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) : ∃ r : ℝ, 0 < r ∧ ∀ u : Lk X, B.act u = 0 → B.gg r u = 0 → u = 1 := by
  obtain ⟨c, hc, hl⟩ := B.L1_low hm hB
  obtain ⟨r, hr, h⟩ := zero_unique B.strict_F1 B.F1_one hc hl
  refine ⟨r, hr, fun u h1 h2 => ?_⟩
  have a1 : 0 ≤ 1 / 2 * ∑ x, ‖B.gf (quL u) x‖ ^ 2 := by positivity
  have a2 := pen_nonneg r u
  unfold gg at h2
  have a3 : pen r u = 0 := by linarith
  have a4 : 1 / 2 * ∑ x, ‖B.gf (quL u) x‖ ^ 2 = 0 := by linarith
  have hd : ‖quL u - 1‖ ≤ r := by
    rw [← dist_eq_norm]
    have := le_max_right (0 : ℝ) (dist (quL u) 1 - r)
    unfold pen at a3
    linarith
  have hw : ∀ x μ, quL u x μ ≠ 0 := fun x μ => qu_ne_zero _
  have e : rtL (quL u) = u := by funext x μ; exact rt_qu _
  have hF := B.sq_F1 hw
  rw [e, h1, a4] at hF
  have hz : ∑ x, ∑ μ, 1 / 2 * (‖quL u x μ‖ - 1) ^ 2 = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => by
    show 1 / 2 * (‖qu (u x μ)‖ - 1) ^ 2 = 0
    rw [norm_qu]; norm_num
  rw [hz] at hF
  have hF0 : B.F1 (quL u) = 0 := by
    have hs : ∑ k, ‖B.F1 (quL u) k‖ ^ 2 = 0 := by linarith
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hs k (Finset.mem_univ k)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  exact quL_injective ((h _ hd hF0).trans quL_one.symm)

/-! ## Laplace's method on the links -/

/-- The quadratic form on the links. -/
def q1 (h : QL X) : ℝ := 1 / 2 * ∑ k, ‖B.L1 h k‖ ^ 2

/-- The function on `ℍ^{links}`. -/
def f1 (r : ℝ) (w : QL X) : ℝ := B.act (rtL w) + B.gg r (rtL w) + ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2

theorem measurable_rtL : Measurable (rtL (X := X)) :=
  measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => measurable_rt.comp ((measurable_pi_apply μ).comp (measurable_pi_apply x))

theorem measurable_rtS : Measurable (rtS (X := X)) := measurable_pi_lambda _ fun x => measurable_rt.comp (measurable_pi_apply x)

theorem prod_wt (β : ℝ) (w : QL X) : ∏ x, ∏ μ, wt β (w x μ) = exp (-(β * ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2)) := by
  simp only [wt, ← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem prod_wt_sites (β : ℝ) (y : QS X) : ∏ x, wt β (y x) = exp (-(β * ∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2)) := by
  simp only [wt, ← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem near_dir {ι : Type*} [Fintype ι] {δ r : ℝ} (hδ : δ ≤ r / 2) (hδ1 : δ < 1) {y z : ι → ℍ[ℝ]} (hr : r ≤ dist y z) (h : ∀ i, |‖y i‖ - 1| < δ) (hr0 : 0 < r) :
    (∀ i, y i ≠ 0) ∧ r / 2 ≤ dist (fun i => nrm (y i)) z := by
  have h0 : ∀ i, y i ≠ 0 := fun i hi => by have := h i; rw [hi, norm_zero, zero_sub, abs_neg, abs_one] at this; linarith
  refine ⟨h0, ?_⟩
  have h1 : dist y (fun i => nrm (y i)) ≤ r / 2 := (dist_pi_le_iff (by linarith)).2 fun i => by
    rw [dist_eq_norm, dist_nrm (h0 i)]; exact (h i).le.trans hδ
  linarith [dist_triangle y (fun i => nrm (y i)) z]

/-- A continuous function that is positive on a compact set is bounded below there. -/
theorem pos_below {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {f : Y → ℝ} (hf : Continuous f) (h : ∀ y ∈ K, 0 < f y) : ∃ κ : ℝ, 0 < κ ∧ ∀ y ∈ K, κ ≤ f y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f y₀, h y₀ hy₀, fun y hy => hmin hy⟩

theorem finrank_QL : Module.finrank ℝ (QL X) = 16 * Fintype.card X := by
  simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]; ring

theorem finrank_QS : Module.finrank ℝ (QS X) = 4 * Fintype.card X := by
  simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]; ring

theorem f1_low (r : ℝ) (w : QL X) : ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2 ≤ B.f1 r w := by
  unfold f1; linarith [B.act_nonneg (rtL w), B.gg_nonneg r (rtL w)]

theorem measurable_f1 (r : ℝ) : Measurable (B.f1 r) := by
  have h1 : Measurable fun w : QL X => B.act (rtL w) + B.gg r (rtL w) := ((B.continuous_act.add (B.continuous_gg r)).measurable).comp measurable_rtL
  have h2 : Measurable fun w : QL X => ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2 := (by fun_prop : Continuous fun w : QL X => ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2).measurable
  exact h1.add h2

/-- The integral on `ℍ^{links}` is the one on the group. -/
theorem integral_f1 (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ w, exp (-(β * B.f1 r w)) = gam β ^ (4 * Fintype.card X) * ∫ u, exp (-(β * (B.act u + B.gg r u))) ∂lkHaar X := by
  have hc : Continuous fun u : Lk X => exp (-(β * (B.act u + B.gg r u))) := by have := B.continuous_act; have := B.continuous_gg r; fun_prop
  rw [← integral_links hβ hc.measurable]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show exp _ = (∏ x, ∏ μ, wt β (w x μ)) * exp _
  rw [prod_wt, ← exp_add]
  congr 1
  unfold f1 rtL; ring

theorem integrable_wtL : Integrable fun w : QL X => exp (-∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2) := by
  have h : ∀ w : QL X, exp (-∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2) = ∏ x, ∏ μ, wt 1 (w x μ) := fun w => by rw [prod_wt, one_mul]
  simp only [h]
  exact Integrable.fintype_prod (f := fun (_ : X) (v : Fin 4 → ℍ[ℝ]) => ∏ μ, wt 1 (v μ)) fun _ => Integrable.fintype_prod (f := fun (_ : Fin 4) v => wt 1 v) fun _ => integrable_wt one_pos

theorem integrable_wtS : Integrable fun y : QS X => exp (-∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2) := by
  have h : ∀ y : QS X, exp (-∑ x, 1 / 2 * (‖y x‖ - 1) ^ 2) = ∏ x, wt 1 (y x) := fun y => by rw [prod_wt_sites, one_mul]
  simp only [h]
  exact Integrable.fintype_prod (f := fun (_ : X) v => wt 1 v) fun _ => integrable_wt one_pos

/-- **Laplace's method on the links.** -/
theorem links_limit {m : ℝ} (hm : 0 < m) (hB : B.Gapped m) {r : ℝ} (hr : 0 < r) (hpen : ∀ u : Lk X, B.act u = 0 → B.gg r u = 0 → u = 1) :
    Tendsto (fun β => (√β) ^ (16 * Fintype.card X) * gam β ^ (4 * Fintype.card X) * ∫ u, exp (-(β * (B.act u + B.gg r u))) ∂lkHaar X) atTop (𝓝 (∫ h, exp (-B.q1 h))) := by
  classical
  have hq : QForm B.q1 := qform_of_inj B.L1 (B.L1_inj hm hB)
  have hint : Integrable (fun w => exp (-B.f1 r w)) := integrable_wtL.mono' (by have := B.measurable_f1 r; fun_prop) (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]; exact B.f1_low r w)
  have h := laplace (volume : Measure (QL X)) (P := Unit) (l := ⊤) (f := fun _ => B.f1 r) (q := B.q1) hq {1} (fun _ => B.measurable_f1 r)
    (fun _ w => (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => by positivity).trans (B.f1_low r w)) (C := ∫ w, exp (-B.f1 r w)) (fun _ => hint) (fun _ => le_rfl) ?_ ?_
  · rw [Finset.card_singleton, Nat.cast_one, one_mul, finrank_QL] at h
    have h2 := h.comp (tendsto_id.prodMk (tendsto_top : Tendsto (fun _ : ℝ => ()) atTop ⊤))
    refine h2.congr' ((eventually_gt_atTop 0).mono fun β hβ => ?_)
    simp only [Function.comp_apply, id]
    rw [B.integral_f1 r hβ, mul_assoc]
  · -- near the flat field
    intro η hη
    obtain ⟨c, hc, hl⟩ := hq.low
    set C : ℝ := Fintype.card (Idx X) * (‖B.L1‖ + 1) / c with hC
    have hC0 : 0 ≤ C := by positivity
    set η₁ := min 1 (η / (C + 1)) with hη₁
    have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
    obtain ⟨r₁, hr₁, h1⟩ := fixed_zero B.strict_F1 B.F1_one hη₁0
    -- near `1` no link is zero and the penalty is zero
    have hnz : ∀ᶠ w : QL X in 𝓝 1, ∀ x μ, w x μ ≠ 0 := by
      refine eventually_all.2 fun x => eventually_all.2 fun μ => ?_
      have hc1 : ContinuousAt (fun w : QL X => w x μ) 1 := (lk x μ).continuous.continuousAt
      exact hc1.eventually_ne one_ne_zero
    have hpn : ∀ᶠ w : QL X in 𝓝 1, dist (nL w) 1 < r := by
      have hc1 : ContinuousAt (fun w : QL X => nL w) 1 := strict_nL.continuousAt
      have := hc1.dist (continuousAt_const (y := (1 : QL X)))
      refine this.eventually (gt_mem_nhds ?_)
      show dist (nL (1 : QL X)) 1 < r
      rw [nL_one, dist_self]; exact hr
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hnz.and hpn)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr => Eventually.of_forall fun _ c' hc' => ?_⟩
    rw [Finset.mem_singleton] at hc'
    subst hc'
    refine ⟨1, by rw [sub_self, norm_zero]; linarith, fun w hw => ?_⟩
    have hw1 := h1 w (ball_subset_ball (hρr.trans (min_le_left _ _)) hw)
    obtain ⟨hw2, hw3⟩ := h2 w (ball_subset_ball (hρr.trans (min_le_right _ _)) hw)
    have hp0 : pen r (rtL w) = 0 := by unfold pen; rw [quL_rtL hw2]; exact max_eq_left (by linarith)
    have e : B.f1 r w = 1 / 2 * ∑ k, ‖B.F1 w k‖ ^ 2 := by rw [B.sq_F1 hw2]; unfold f1 gg; rw [hp0]; ring
    rw [e]
    have h3 := local_of_deriv (F := B.F1) (L := B.L1) (q := B.q1) hc (fun _ => rfl) hl hη₁0.le (min_le_left _ _) hw1
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hq.nonneg _))
    calc η₁ * C ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
      _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · -- away from it
    intro ρ hρ
    set δ := min (ρ / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hρ) (by norm_num)
    have hK : IsCompact {u : Lk X | ρ / 2 ≤ dist (quL u) 1} := (isClosed_le continuous_const (continuous_quL.dist continuous_const)).isCompact
    obtain ⟨κ, hκ, hκK⟩ := pos_below hK (B.continuous_act.add (B.continuous_gg r)) fun u hu => by
      have h1 := B.act_nonneg u
      have h2 := B.gg_nonneg r u
      refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 => ?_
      have hu1 := hpen u (by show B.act u = 0; have : 0 = B.act u + B.gg r u := h0; linarith) (by have : 0 = B.act u + B.gg r u := h0; linarith)
      have : ρ / 2 ≤ dist (quL u) 1 := hu
      rw [hu1, quL_one, dist_self] at this
      linarith
    refine ⟨min κ (1 / 2 * δ ^ 2), lt_min hκ (by positivity), Eventually.of_forall fun _ w hw => ?_⟩
    have hw' : ρ ≤ dist w 1 := hw 1 (Finset.mem_singleton_self 1)
    by_cases hnear : ∀ x μ, |‖w x μ‖ - 1| < δ
    · refine (min_le_left _ _).trans ?_
      have h0 : ∀ x μ, w x μ ≠ 0 := fun x μ hi => by have := hnear x μ; rw [hi, norm_zero, zero_sub, abs_neg, abs_one] at this; have := min_le_right (ρ / 2) (1 / 2 : ℝ); linarith
      have h1 : dist w (nL w) ≤ ρ / 2 := (dist_pi_le_iff (by linarith)).2 fun x => (dist_pi_le_iff (by linarith)).2 fun μ => by
        rw [dist_eq_norm]; show ‖w x μ - nrm (w x μ)‖ ≤ _
        rw [dist_nrm (h0 x μ)]; exact (hnear x μ).le.trans (min_le_left _ _)
      have h2 : ρ / 2 ≤ dist (quL (rtL w)) 1 := by rw [quL_rtL h0]; linarith [dist_triangle w (nL w) 1]
      have h3 := hκK (rtL w) h2
      have h4 : 0 ≤ ∑ x, ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      unfold f1
      exact h3.trans (le_add_of_nonneg_right h4)
    · push Not at hnear
      obtain ⟨x, μ, hx⟩ := hnear
      refine (min_le_right _ _).trans (le_trans ?_ (B.f1_low r w))
      have h1 : 1 / 2 * δ ^ 2 ≤ 1 / 2 * (‖w x μ‖ - 1) ^ 2 := by
        rw [← sq_abs (‖w x μ‖ - 1)]; gcongr
      exact h1.trans ((Finset.single_le_sum (f := fun μ => 1 / 2 * (‖w x μ‖ - 1) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ μ)).trans
        (Finset.single_le_sum (f := fun x => ∑ μ, 1 / 2 * (‖w x μ‖ - 1) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ x)))

end Bg

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.Bg.links_limit
