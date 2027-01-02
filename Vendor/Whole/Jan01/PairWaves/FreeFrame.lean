import Vendor.Whole.Jan01.PairWaves.TideForce

/-!
# The metric of the others, for one who falls freely for a while

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped ContDiff

/-! ## 1. Growth from the path -/

theorem fderiv_le4 {f : Coord 4 → ℝ} {p : Coord 4} {c : ℝ} (h : ∀ a, |coordPartial a f p| ≤ c) : ‖fderiv ℝ f p‖ ≤ 4 * c := by
  have c0 : 0 ≤ c := (abs_nonneg _).trans (h 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Covariance.fderiv_vec, Real.norm_eq_abs]
  have b := bsum (c := ‖v‖ * c) fun a => bmul (show |v a| ≤ ‖v‖ from norm_le_pi_norm v a) (h a)
  simp only [smul_eq_mul]; linarith

/-- **A number that is nought on the axis of time grows at most with the distance from it.** -/
theorem axis_bound {f : Coord 4 → ℝ} {c : ℝ} {q : Coord 4} (hf : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → DifferentiableAt ℝ f p) (h : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → ‖space p‖ ≤ ‖space q‖ → ∀ a, |coordPartial a f p| ≤ c) (h0 : f (ev (q 0) 0) = 0) : |f q| ≤ 4 * c * ‖space q‖ := by
  have n0 : ‖ev (q 0) 0‖ ≤ ‖q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [ev_zero]; exact norm_le_pi_norm q 0
    · rw [ev_succ]; simp
  have c1 : segment ℝ (ev (q 0) 0) q ⊆ Metric.closedBall 0 ‖q‖ := (convex_closedBall (0 : Coord 4) ‖q‖).segment_subset (by rwa [mem_closedBall_zero_iff]) (by rw [mem_closedBall_zero_iff])
  have c2 : segment ℝ (ev (q 0) 0) q ⊆ space ⁻¹' Metric.closedBall 0 ‖space q‖ := ((convex_closedBall (0 : Coord 3) ‖space q‖).linear_preimage space.toLinearMap).segment_subset
    (by show space (ev (q 0) 0) ∈ Metric.closedBall (0 : Coord 3) ‖space q‖; rw [space_ev, mem_closedBall_zero_iff, norm_zero]; exact norm_nonneg _) (by show space q ∈ Metric.closedBall (0 : Coord 3) ‖space q‖; rw [mem_closedBall_zero_iff])
  have m := (convex_segment (ev (q 0) 0) q).norm_image_sub_le_of_norm_fderiv_le (f := f) (C := 4 * c) (𝕜 := ℝ) (fun p hp => hf p (by simpa using c1 hp)) (fun p hp => fderiv_le4 (h p (by simpa using c1 hp) (by simpa using c2 hp))) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [h0, sub_zero, Real.norm_eq_abs] at m
  have d : ‖q - ev (q 0) 0‖ ≤ ‖space q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [Pi.sub_apply, ev_zero, sub_self, norm_zero]; exact norm_nonneg _
    · rw [Pi.sub_apply, ev_succ]; have := norm_le_pi_norm (space q) j; rw [space_apply] at this; simpa using this
  have c0 : 0 ≤ 4 * c := by have := (abs_nonneg _).trans (h q le_rfl le_rfl 0); linarith
  exact m.trans (mul_le_mul_of_nonneg_left d c0)

/-! ## 2. The coordinates -/

/-- **Coordinates of one who falls freely for a while** at the event and carries the axes along: all along the axis of time the metric is flat and its first changes are nought. And there is no matter at the event. -/
structure FreeAlong (g : MetricField 4) : Prop where
  smooth : ∀ a b, ContDiffAt ℝ ∞ (fun p => g p a b) 0
  symm : ∀ᶠ p in 𝓝 (0 : Coord 4), (g p).IsSymm
  flat : ∀ᶠ t in 𝓝 (0 : ℝ), g (ev t 0) = eta 4
  still : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c a b, coordPartial c (fun p => g p a b) (ev t 0) = 0
  empty : ∀ j, ricci g 0 j 0 = 0

/-- The second changes of the metric at the event. -/
def tideAt (g : MetricField 4) (c d : Fin 4) : Mat4 := Matrix.of fun a b => coordPartial c (coordPartial d fun p => g p a b) 0

section free
variable {g : MetricField 4}

theorem ev00 : ev 0 0 = (0 : Coord 4) := by simp [ev]

theorem FreeAlong.normal (f : FreeAlong g) : NormalAt g := ⟨f.smooth, by have := f.flat.self_of_nhds; rwa [ev00] at this, fun c a b => by have := f.still.self_of_nhds c a b; rwa [ev00] at this⟩

theorem ev_line (u : ℝ) (y : Coord 3) : HasDerivAt (fun u : ℝ => ev u y) (Pi.single 0 1) u := by
  have := ((hasDerivAt_id' u).smul_const (Pi.single 0 1 : Coord 4)).add_const (inc y)
  rw [one_smul] at this; exact this

/-- The Ricci tensor where the metric is flat to the first order, in its second changes. -/
theorem normal_ricci (n : NormalAt g) (k j : Fin 4) : ricci g k j 0 = ∑ l, ((1 / 2 : ℝ) * ∑ m, eta 4 l m * low1 (tideAt g l) m j k - (1 / 2 : ℝ) * ∑ m, eta 4 l m * low1 (tideAt g j) m l k) := by
  have sm := n.sm
  have z : Covariance.SmoothM 2 (0 : MetricField 4) 0 := fun a b => contDiffAt_const
  have e := onTop_eq g 0 0
  have e' : (fun p => g p + (0 : ℝ) • (0 : MetricField 4) p) = g := funext fun p => by simp
  rw [e'] at e
  have det : (perturb (eta 4) (onTop g 0 0) 1 0).det ≠ 0 := by rw [e, n.flat]; exact eta_det_ne
  have R := ricci_mid (onTop_smooth sm z 0) det k j
  rw [e] at R
  rw [R]
  have d1 : ∀ i, Covariance.dM i (onTop g 0 0) 0 = 0 := fun i => by
    ext a b; show coordPartial i (fun p => onTop g 0 0 p a b) 0 = 0; rw [onTop_d sm z, n.still]; simp
  have l1 : ∀ l i j, lowered (onTop g 0 0) l i j 0 = 0 := fun l i j => by rw [onTop_low sm z]; simp [lowered, n.still]
  have l2 : ∀ a l i j, coordPartial a (lowered (onTop g 0 0) l i j) 0 = low1 (tideAt g a) l i j := fun a l i j => by rw [onTop_dlow sm z, coordPartial_lowered sm, zero_mul, add_zero]; rfl
  have s : ∀ k i j, symC (eta 4) (onTop g 0 0) 1 k i j 0 = 0 := fun k i j => by simp only [symC, l1, mul_zero, Finset.sum_const_zero]
  have inv : (g 0)⁻¹ = eta 4 := by rw [n.flat, eta_inv]
  simp only [midSym, d1, l1, l2, s, inv]; simp

theorem FreeAlong.tide (f : FreeAlong g) : Tide (tideAt g) := by
  have sm : ∀ d a b, ContDiffAt ℝ ∞ (coordPartial d fun p => g p a b) 0 := fun d a b => contDiffAt_coordPartial (f.smooth a b) (by simp) d
  have time : ∀ d a b, tideAt g 0 d a b = 0 := fun d a b => by
    have h1 : HasDerivAt (fun u : ℝ => coordPartial d (fun p => g p a b) (ev u 0)) (coordPartial 0 (coordPartial d fun p => g p a b) 0) 0 := by
      have := ((sm d a b).differentiableAt (by simp)).hasFDerivAt
      rw [← ev00] at this
      exact (this.comp_hasDerivAt (0 : ℝ) (ev_line 0 0)).congr_deriv (by rw [ev00]; try rfl)
    have h2 : HasDerivAt (fun u : ℝ => coordPartial d (fun p => g p a b) (ev u 0)) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (f.still.mono fun u hu => hu d a b)
    exact h1.unique h2
  have sym : ∀ c d a b, tideAt g c d a b = tideAt g c d b a := fun c d a b => by
    have e : (fun p => g p a b) =ᶠ[𝓝 0] fun p => g p b a := f.symm.mono fun p hp => hp.apply b a
    exact Covariance.coordPartial_congr c (coordPartial_eventuallyEq e d)
  have comm : ∀ c d a b, tideAt g c d a b = tideAt g d c a b := fun c d a b => Covariance.coordPartial_comm ((f.smooth a b).of_le two_top) c d
  refine ⟨sym, comm, time, fun j hj => ?_⟩
  have t2 : ∀ d a b, tideAt g d 0 a b = 0 := fun d a b => by rw [comm, time]
  have R := normal_ricci f.normal 0 j
  rw [f.empty] at R
  simp only [low1, Fin.sum_univ_four, eta, Matrix.diagonal_apply, Fin.reduceEq, if_true, if_false, time, t2] at R
  simp only [sym _ _ j 0] at R
  linear_combination (-2) * R

/-- **Near the event the metric and its changes are those of its tide**, up to a part smaller by the distance; and it is flat up to the square of the distance from the axis of time. -/
theorem free_sized (f : FreeAlong g) : ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ q : Coord 4, ‖q‖ < r₀ → (g q).det ≠ 0 ∧ Covariance.SmoothM 2 g q ∧ (∀ a b, |(g q)⁻¹ a b| ≤ C) ∧ (∀ a b, |(g q)⁻¹ a b - eta 4 a b| ≤ C * ‖space q‖ ^ 2) ∧
    (∀ c a b, |coordPartial c (fun p => g p a b) q| ≤ C * ‖space q‖) ∧ (∀ c d a b, |coordPartial c (coordPartial d fun p => g p a b) q| ≤ C) ∧ (∀ a b, |((g q)⁻¹ - eta 4 + eta 4 * (g q - eta 4) * eta 4) a b| ≤ C * ‖space q‖ ^ 4) ∧
    (∀ a b, |(g q - eta 4 - tide0 (tideAt g) q) a b| ≤ C * ‖q‖ * ‖space q‖ ^ 2) ∧ (∀ c a b, |(jet1 g q - tide1 (tideAt g) q) c a b| ≤ C * ‖q‖ * ‖space q‖) ∧ (∀ c d a b, |(jet2 g q - tideAt g) c d a b| ≤ C * ‖q‖) := by
  have n := f.normal
  have td := f.tide
  -- the second changes grow evenly
  have lip : ∀ x : Fin 4 × Fin 4 × Fin 4 × Fin 4, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝 (0 : Coord 4), |coordPartial x.1 (coordPartial x.2.1 fun p => g p x.2.2.1 x.2.2.2) q - tideAt g x.1 x.2.1 x.2.2.1 x.2.2.2| ≤ K * ‖q‖ := fun x => by
    have s : ContDiffAt ℝ 1 (coordPartial x.1 (coordPartial x.2.1 fun p => g p x.2.2.1 x.2.2.2)) 0 := (contDiffAt_coordPartial (contDiffAt_coordPartial (f.smooth _ _) (m := ∞) (by simp) _) (m := ∞) (by simp) _).of_le (WithTop.coe_le_coe.2 le_top)
    obtain ⟨K, t, ht, hK⟩ := s.exists_lipschitzOnWith
    refine ⟨K, K.2, ?_⟩
    filter_upwards [ht] with q hq
    have := hK.dist_le_mul q hq 0 (mem_of_mem_nhds ht)
    rwa [Real.dist_eq, dist_zero_right] at this
  choose K K0 hK using lip
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ x, K x := ⟨_, rfl⟩
  have KM : ∀ x, K x ≤ M := fun x => by rw [hM]; exact Finset.single_le_sum (fun x _ => K0 x) (Finset.mem_univ x)
  have M0 : 0 ≤ M := (K0 (0, 0, 0, 0)).trans (KM _)
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ c, ∑ d, ∑ a, ∑ b, |tideAt g c d a b| := ⟨_, rfl⟩
  have TL : ∀ c d a b, |tideAt g c d a b| ≤ L := fun c d a b => by
    rw [hL]
    refine (Finset.single_le_sum (f := fun b => |tideAt g c d a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans ?_
    refine (Finset.single_le_sum (f := fun a => ∑ b, |tideAt g c d a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans ?_
    refine (Finset.single_le_sum (f := fun d => ∑ a, ∑ b, |tideAt g c d a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ d)).trans ?_
    exact Finset.single_le_sum (f := fun c => ∑ d, ∑ a, ∑ b, |tideAt g c d a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  have L0 : 0 ≤ L := (abs_nonneg _).trans (TL 0 0 0 0)
  -- one ball for all
  have axis : Tendsto (fun q : Coord 4 => q 0) (𝓝 0) (𝓝 0) := (continuous_apply (0 : Fin 4)).tendsto' _ _ rfl
  have all := ((normal_inv n).and (eventually_all.2 hK)).and ((axis.eventually f.flat).and (axis.eventually f.still))
  obtain ⟨r₁, r10, hr⟩ := Metric.eventually_nhds_iff.1 all
  have hr' : ∀ q : Coord 4, ‖q‖ < r₁ → _ := fun q hq => hr (by rwa [dist_zero_right])
  obtain ⟨G, hG⟩ : ∃ G, G = 16 * M + 16 * L := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨1 + 2 + G + 100000 * (1 + G) ^ 2, min r₁ 1, by nlinarith, by positivity, min_le_right _ _, fun q hq => ?_⟩
  have q1 : ‖q‖ < r₁ := hq.trans_le (min_le_left _ _)
  have qo : ‖q‖ ≤ 1 := (hq.trans_le (min_le_right _ _)).le
  have n0 := norm_nonneg q
  have sq : ‖space q‖ ≤ ‖q‖ := (pi_norm_le_iff_of_nonneg n0).2 fun j => by rw [space_apply]; exact norm_le_pi_norm q _
  have s0 := norm_nonneg (space q)
  have so : ‖space q‖ ≤ 1 := sq.trans qo
  obtain ⟨⟨⟨det, sm, inv⟩, D2⟩, fl, st⟩ := hr' q q1
  have D2' : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → ∀ c d a b, |coordPartial c (coordPartial d fun p => g p a b) p - tideAt g c d a b| ≤ M * ‖q‖ := fun p hp c d a b =>
    ((hr' p (hp.trans_lt q1)).1.2 (c, d, a, b)).trans (mul_le_mul (KM _) hp (norm_nonneg _) M0)
  have sm' : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → Covariance.SmoothM 2 g p := fun p hp => (hr' p (hp.trans_lt q1)).1.1.2.1
  have t2 : ∀ d a b, tideAt g d 0 a b = 0 := fun d a b => by rw [td.comm, td.time]
  have t1d : ∀ c a b p, DifferentiableAt ℝ (fun q => tide1 (tideAt g) q c a b) p := fun c a b p => by
    change DifferentiableAt ℝ (fun q : Coord 4 => ∑ d, tideAt g c d a b * q d) p; fun_prop
  have t0d : ∀ a b p, DifferentiableAt ℝ (fun q => tide0 (tideAt g) q a b) p := fun a b p => (tide_smooth a b).differentiable (by simp) p
  have ax1 : ∀ c a b, tide1 (tideAt g) (ev (q 0) 0) c a b = 0 := fun c a b => by
    simp only [tide1, Matrix.of_apply, Fin.sum_univ_four, t2, show ev (q 0) 0 1 = (0 : ℝ) from ev_succ _ _ 0, show ev (q 0) 0 2 = (0 : ℝ) from ev_succ _ _ 1, show ev (q 0) 0 3 = (0 : ℝ) from ev_succ _ _ 2]; ring
  have ax0 : ∀ a b, tide0 (tideAt g) (ev (q 0) 0) a b = 0 := fun a b => by
    simp only [tide0, Matrix.of_apply, Fin.sum_univ_four, t2, td.time, show ev (q 0) 0 1 = (0 : ℝ) from ev_succ _ _ 0, show ev (q 0) 0 2 = (0 : ℝ) from ev_succ _ _ 1, show ev (q 0) 0 3 = (0 : ℝ) from ev_succ _ _ 2]; ring
  have pax : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → (g (ev (p 0) 0) = eta 4 ∧ ∀ c a b, coordPartial c (fun p => g p a b) (ev (p 0) 0) = 0) := fun p hp => ⟨(hr' p (hp.trans_lt q1)).2.1, (hr' p (hp.trans_lt q1)).2.2⟩
  have ax1' : ∀ (p : Coord 4) c a b, tide1 (tideAt g) (ev (p 0) 0) c a b = 0 := fun p c a b => by
    simp only [tide1, Matrix.of_apply, Fin.sum_univ_four, t2, show ev (p 0) 0 1 = (0 : ℝ) from ev_succ _ _ 0, show ev (p 0) 0 2 = (0 : ℝ) from ev_succ _ _ 1, show ev (p 0) 0 3 = (0 : ℝ) from ev_succ _ _ 2]; ring
  -- the first changes, and the metric itself
  have D1 : ∀ p : Coord 4, ‖p‖ ≤ ‖q‖ → ‖space p‖ ≤ ‖space q‖ → ∀ c a b, |coordPartial c (fun p => g p a b) p - tide1 (tideAt g) p c a b| ≤ 4 * (M * ‖q‖) * ‖space q‖ := fun p hp hs c a b => by
    have b0 := axis_bound (f := fun p => coordPartial c (fun p => g p a b) p - tide1 (tideAt g) p c a b) (q := p) (c := M * ‖q‖) (fun x hx => (differentiableAt_coordPartial (sm' x (hx.trans hp) a b) c).sub (t1d c a b x))
      (fun x hx _ e => by
        rw [coordPartial_sub (differentiableAt_coordPartial (sm' x (hx.trans hp) a b) c) (t1d c a b x), tide1_d, td.comm c e]
        exact D2' x (hx.trans hp) e c a b) (by rw [(pax p hp).2, ax1', sub_zero])
    exact b0.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have D0 : ∀ a b, |g q a b - eta 4 a b - tide0 (tideAt g) q a b| ≤ 4 * (4 * (M * ‖q‖) * ‖space q‖) * ‖space q‖ := fun a b =>
    axis_bound (f := fun p => g p a b - eta 4 a b - tide0 (tideAt g) p a b) (fun x hx => (((sm' x hx a b).differentiableAt (by norm_num)).sub_const _).sub (t0d a b x))
      (fun x hx hs e => by
        have dg := (sm' x hx a b).differentiableAt (by norm_num)
        rw [coordPartial_sub (dg.sub_const _) (t0d a b x), tide0_d td, coordPartial_sub dg (differentiableAt_const _), coordPartial_const, sub_zero]
        exact D1 x hx hs e a b) (by rw [fl, ax0]; ring)
  have T1 : ∀ c a b, |tide1 (tideAt g) q c a b| ≤ 4 * L * ‖space q‖ := fun c a b => by
    have e : tide1 (tideAt g) q c a b = ∑ d, tideAt g c d a b * (if d = 0 then 0 else q d) := by
      simp only [tide1, Matrix.of_apply]; exact Finset.sum_congr rfl fun d _ => by
        by_cases hd : d = 0
        · rw [if_pos hd, hd, t2]; ring
        · rw [if_neg hd]
    rw [e]
    have := bsum (c := L * ‖space q‖) fun d => bmul (TL c d a b) (show |if d = 0 then 0 else q d| ≤ ‖space q‖ from by
      split_ifs with hd
      · simpa using s0
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hd; have := norm_le_pi_norm (space q) j; rwa [space_apply] at this)
    linarith
  have g1 : ∀ c a b, |coordPartial c (fun p => g p a b) q| ≤ G * ‖space q‖ := fun c a b => by
    have a1 := D1 q le_rfl le_rfl c a b; have a2 := T1 c a b
    have e : coordPartial c (fun p => g p a b) q = (coordPartial c (fun p => g p a b) q - tide1 (tideAt g) q c a b) + tide1 (tideAt g) q c a b := by ring
    rw [e]; refine (badd a1 a2).trans ?_
    have : 4 * (M * ‖q‖) * ‖space q‖ ≤ 4 * M * ‖space q‖ := by have := mul_le_mul_of_nonneg_left qo M0; nlinarith
    rw [hG]; nlinarith [mul_nonneg M0 s0, mul_nonneg L0 s0]
  have g0 : ∀ a b, |(g q - eta 4) a b| ≤ 4 * G * ‖space q‖ ^ 2 := fun a b => by
    have := axis_bound (f := fun p => g p a b - eta 4 a b) (q := q) (c := G * ‖space q‖) (fun x hx => ((sm' x hx a b).differentiableAt (by norm_num)).sub_const _) (fun x hx hs e => by
      have dg := (sm' x hx a b).differentiableAt (by norm_num)
      rw [coordPartial_sub dg (differentiableAt_const _), coordPartial_const, sub_zero]
      have a1 := D1 x hx hs e a b
      have a2 : |tide1 (tideAt g) x e a b| ≤ 4 * L * ‖space q‖ := by
        have e' : tide1 (tideAt g) x e a b = ∑ d, tideAt g e d a b * (if d = 0 then 0 else x d) := by
          simp only [tide1, Matrix.of_apply]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : d = 0
          · rw [if_pos hd, hd, t2]; ring
          · rw [if_neg hd]
        rw [e']
        have := bsum (c := L * ‖space q‖) fun d => bmul (TL e d a b) (show |if d = 0 then 0 else x d| ≤ ‖space q‖ from by
          split_ifs with hd
          · simpa using s0
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hd; have := norm_le_pi_norm (space x) j; rw [space_apply] at this; exact this.trans hs)
        linarith
      have e : coordPartial e (fun p => g p a b) x = (coordPartial e (fun p => g p a b) x - tide1 (tideAt g) x e a b) + tide1 (tideAt g) x e a b := by ring
      rw [e]; refine (badd a1 a2).trans ?_
      have : 4 * (M * ‖q‖) * ‖space q‖ ≤ 4 * M * ‖space q‖ := by have := mul_le_mul_of_nonneg_left qo M0; nlinarith
      rw [hG]; nlinarith [mul_nonneg M0 s0, mul_nonneg L0 s0]) (by rw [fl]; ring)
    rw [Matrix.sub_apply]; refine this.trans (le_of_eq (by ring))
  -- the inverse
  have i1 : (g q)⁻¹ - eta 4 = -((g q)⁻¹ * (g q - eta 4) * eta 4) := by
    have a1 : (g q)⁻¹ * g q = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det)
    rw [Matrix.mul_sub, a1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, eta_mul_eta, Matrix.mul_one]; abel
  have i2 : (g q)⁻¹ - eta 4 + eta 4 * (g q - eta 4) * eta 4 = -(((g q)⁻¹ - eta 4) * (g q - eta 4) * eta 4) := by
    have a1 : (g q)⁻¹ - eta 4 + eta 4 * (g q - eta 4) * eta 4 = -((g q)⁻¹ * (g q - eta 4) * eta 4) + eta 4 * (g q - eta 4) * eta 4 := by rw [i1]
    rw [a1, Matrix.sub_mul (g q)⁻¹ (eta 4), Matrix.sub_mul]; abel
  have b1 : ∀ a b, |((g q)⁻¹ - eta 4) a b| ≤ 128 * G * ‖space q‖ ^ 2 := fun a b => by
    rw [i1, Matrix.neg_apply, abs_neg]; exact (bmat inv g0 eta_one a b).trans (le_of_eq (by ring))
  have b2 : ∀ a b, |((g q)⁻¹ - eta 4 + eta 4 * (g q - eta 4) * eta 4) a b| ≤ 8192 * G ^ 2 * ‖space q‖ ^ 4 := fun a b => by
    rw [i2, Matrix.neg_apply, abs_neg]; exact (bmat b1 g0 eta_one a b).trans (le_of_eq (by ring))
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + 2 + G + 100000 * (1 + G) ^ 2 := ⟨_, rfl⟩
  rw [← hC]
  have c1 : 2 ≤ C := by rw [hC]; nlinarith
  have c2 : 128 * G ≤ C := by rw [hC]; nlinarith
  have c3 : G ≤ C := by rw [hC]; nlinarith
  have c4 : 8192 * G ^ 2 ≤ C := by rw [hC]; nlinarith
  have c5 : 16 * M ≤ C := by have : 16 * M ≤ G := by rw [hG]; linarith
                             exact this.trans c3
  have c6 : M + L ≤ C := by have : M + L ≤ G := by rw [hG]; linarith
                            exact this.trans c3
  refine ⟨det, sm, fun a b => (inv a b).trans c1, fun a b => ?_, fun c a b => (g1 c a b).trans (mul_le_mul_of_nonneg_right c3 s0), fun c d a b => ?_, fun a b => (b2 a b).trans (mul_le_mul_of_nonneg_right c4 (by positivity)), fun a b => ?_, fun c a b => ?_, fun c d a b => ?_⟩
  · have := b1 a b; rw [Matrix.sub_apply] at this; exact this.trans (mul_le_mul_of_nonneg_right c2 (by positivity))
  · have a1 := D2' q le_rfl c d a b; have a2 := TL c d a b
    have e : coordPartial c (coordPartial d fun p => g p a b) q = (coordPartial c (coordPartial d fun p => g p a b) q - tideAt g c d a b) + tideAt g c d a b := by ring
    rw [e]; refine (badd a1 a2).trans (le_trans ?_ c6); nlinarith
  · rw [Matrix.sub_apply, Matrix.sub_apply]; refine (D0 a b).trans ?_
    have := mul_le_mul_of_nonneg_right c5 (by positivity : 0 ≤ ‖q‖ * ‖space q‖ ^ 2); nlinarith
  · show |coordPartial c (fun p => g p a b) q - tide1 (tideAt g) q c a b| ≤ _
    refine (D1 q le_rfl le_rfl c a b).trans ?_
    have := mul_le_mul_of_nonneg_right c5 (by positivity : 0 ≤ ‖q‖ * ‖space q‖); nlinarith [mul_nonneg M0 (mul_nonneg n0 s0)]
  · show |coordPartial c (coordPartial d fun p => g p a b) q - tideAt g c d a b| ≤ _
    refine (D2' q le_rfl c d a b).trans (mul_le_mul_of_nonneg_right (le_trans ?_ c5) n0); linarith
end free

end RH.PairWaves

end

#print axioms RH.PairWaves.axis_bound
#print axioms RH.PairWaves.normal_ricci
#print axioms RH.PairWaves.FreeAlong.tide
#print axioms RH.PairWaves.free_sized
