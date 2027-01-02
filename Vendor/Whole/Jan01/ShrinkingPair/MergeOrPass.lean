import Vendor.Whole.Jan01.ShrinkingPair.SmallMoves

/-!
# Two drifting holes merge or pass, and the distance that decides it

Tom, 2027-01-01: "Let them move". Two bodies with as much charge as mass do not act on each other while they stand (`Balanced.lean`). Let them drift. If nothing acted they would pass at some distance `b`, on straight lines. They do act, and there is one distance `b₀`: closer than that they come together, farther than that they part for ever.

The motion is along shortest lines of the space `f(r) (dx² + dy² + dz²)` of the places of one seen from the other:
* for a small body at a large one `f = V³ (2 + w V)`, `V = 1 + M/r`, at every speed, derived in `SmallMoves.path_is_shortest`;
* for two bodies of any sizes that drift slowly `f = (1 + M/r)³ − 2μM²/r³` (`drift`), `M` the whole mass, `μ = m₀m₁/M`. **This law is put in**: it is Ferrell and Eardley's (1987), from Einstein's and Maxwell's equations to second order in the speed. `drift_small`: for a small second body it is the one derived.

* **`merge_or_pass`**: for every `f` with one valley (`Valley`): with `b < b₀` and moving inwards the distance falls for ever and goes to zero; with `b > b₀` from outside the valley it stays above the valley's place and goes to infinity.
* **`small_valley`**: the valley for a small body at every energy. At slow speed `b₀ = (3√3/2) M` (`slow_small`).
* **`two_holes`**: for every two masses there is such a `b₀`. **`equal_holes`**: for two equal ones it is exactly **`(3 + √3)/2` times the whole mass**.

**What it teaches.** At rest pull and push cancel; in motion the pull wins, and close by it wins for good. Newton's and Coulomb's laws have nothing of this: there the two would go straight on at every `b`.

**Triviality check.** The equation in one variable is `(r f r')² = 2E (r² f − b²)` (`Radial`), and the rest is that a function without a zero keeps its sign. The numbers are those of a cubic.

**Not here.** The derivation of `drift` for two bodies of like size. That the merging takes for ever by the far clock is in the word "goes to zero"; what comes out of it is not. Waves that carry energy away: at slow speed they are of higher order. That a motion exists for all times.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.MergeOrPass

open Filter Topology Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves

local notation "pd" => coordPartial

/-! ## 1. One variable -/

/-- A length `f` that is smooth and positive, with its slope. -/
structure Length (f f' : ℝ → ℝ) : Prop where
  pos : ∀ r, 0 < r → 0 < f r
  deriv : ∀ r, 0 < r → HasDerivAt f (f' r) r
  cont : ContinuousOn f' (Ioi 0)

theorem Length.contf {f f' : ℝ → ℝ} (F : Length f f') : ContinuousOn f (Ioi 0) := fun r hr => (F.deriv r hr).continuousAt.continuousWithinAt

/-- The distance `ϱ` and `j = x · P`, for the energy `E` and the square `A` of the angular momentum. -/
structure Radial (f f' : ℝ → ℝ) (E A : ℝ) (ϱ j : ℝ → ℝ) : Prop where
  pos : ∀ s, 0 ≤ s → 0 < ϱ s
  dr : ∀ s, 0 ≤ s → HasDerivAt ϱ (j s / (f (ϱ s) * ϱ s)) s
  dj : ∀ s, 0 ≤ s → HasDerivAt j (E * (2 * f (ϱ s) + ϱ s * f' (ϱ s)) / f (ϱ s)) s
  eq : ∀ s, 0 ≤ s → j s ^ 2 = 2 * E * (ϱ s ^ 2 * f (ϱ s)) - A

section radial
variable {f f' : ℝ → ℝ} {E A : ℝ} {ϱ j : ℝ → ℝ} (F : Length f f') (R : Radial f f' E A ϱ j)

theorem Radial.cr (R : Radial f f' E A ϱ j) (s : ℝ) : ContinuousOn ϱ (Icc 0 s) := fun u hu => (R.dr u hu.1).continuousAt.continuousWithinAt
theorem Radial.cj (R : Radial f f' E A ϱ j) (s : ℝ) : ContinuousOn j (Icc 0 s) := fun u hu => (R.dj u hu.1).continuousAt.continuousWithinAt

include F R in
/-- **With too little angular momentum the two come together.** -/
theorem falls (h : ∀ r, 0 < r → A < 2 * E * (r ^ 2 * f r)) (h0 : j 0 < 0) : StrictAntiOn ϱ (Ici 0) ∧ Tendsto ϱ atTop (𝓝 0) := by
  have hne : ∀ s, 0 ≤ s → j s ≠ 0 := fun s hs hj => by
    have h1 := R.eq s hs
    have h2 := h _ (R.pos s hs)
    rw [hj] at h1; norm_num at h1; linarith
  have hneg : ∀ s, 0 ≤ s → j s < 0 := fun s hs => by
    by_contra hc
    push Not at hc
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs (R.cj s) ⟨h0.le, hc⟩
    exact hne u hu.1 hu0
  have hanti : StrictAntiOn ϱ (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun s hs => (R.dr s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs' : 0 ≤ s := le_of_lt hs
    rw [(R.dr s hs').deriv]
    exact div_neg_of_neg_of_pos (hneg s hs') (mul_pos (F.pos _ (R.pos s hs')) (R.pos s hs'))
  refine ⟨hanti, ?_⟩
  have small : ∀ ε, 0 < ε → ∃ s, 0 ≤ s ∧ ϱ s < ε := fun ε hε => by
    by_contra hc
    push Not at hc
    have hle : ∀ s, 0 ≤ s → ϱ s ≤ ϱ 0 := fun s hs => hanti.antitoneOn (mem_Ici.2 le_rfl) hs hs
    have hK : IsCompact (Icc ε (ϱ 0)) := isCompact_Icc
    have hsub : Icc ε (ϱ 0) ⊆ Ioi 0 := fun r hr => hε.trans_le hr.1
    have hcf := F.contf.mono hsub
    have hc1 : ContinuousOn (fun r => √(2 * E * (r ^ 2 * f r) - A) / (f r * r)) (Icc ε (ϱ 0)) := by
      refine ContinuousOn.div (Real.continuous_sqrt.comp_continuousOn (((continuousOn_pow 2).mul hcf).const_smul (2 * E) |>.sub continuousOn_const)) (hcf.mul continuousOn_id) fun r hr => ?_
      exact (mul_pos (F.pos r (hsub hr)) (hsub hr)).ne'
    obtain ⟨r₁, hr₁, hmin⟩ := hK.exists_isMinOn ⟨ϱ 0, hc 0 le_rfl, le_rfl⟩ hc1
    set δ := √(2 * E * (r₁ ^ 2 * f r₁) - A) / (f r₁ * r₁)
    have hδ : 0 < δ := div_pos (Real.sqrt_pos.2 (by linarith [h r₁ (hsub hr₁)])) (mul_pos (F.pos r₁ (hsub hr₁)) (hsub hr₁))
    have hd : ∀ s, 0 ≤ s → j s / (f (ϱ s) * ϱ s) ≤ -δ := fun s hs => by
      have h1 : δ ≤ √(2 * E * (ϱ s ^ 2 * f (ϱ s)) - A) / (f (ϱ s) * ϱ s) := hmin ⟨hc s hs, hle s hs⟩
      have h2 : √(2 * E * (ϱ s ^ 2 * f (ϱ s)) - A) = -j s := by rw [← R.eq s hs, Real.sqrt_sq_eq_abs, abs_of_neg (hneg s hs)]
      rw [h2, neg_div] at h1; linarith
    have hT : 0 ≤ ϱ 0 / δ := div_nonneg (R.pos 0 le_rfl).le hδ.le
    have h3 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (0 : ℝ)) (f := ϱ) (C := -δ) (fun s hs => (R.dr s hs).continuousAt.continuousWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; exact (R.dr s (le_of_lt hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(R.dr s (le_of_lt hs)).deriv]; exact hd s (le_of_lt hs)) 0 (mem_Ici.2 le_rfl) (ϱ 0 / δ) hT hT
    have h4 : -δ * (ϱ 0 / δ - 0) = -ϱ 0 := by field_simp; ring
    rw [h4] at h3
    linarith [R.pos _ hT]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨s, hs, h1⟩ := small ε hε
  refine ⟨s, fun t ht => ?_⟩
  have ht0 := hs.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_pos (R.pos t ht0)]
  exact (hanti.antitoneOn hs (mem_Ici.2 ht0) ht).trans_lt h1

include R in
theorem stays_out {r₁ : ℝ} (h1 : 2 * E * (r₁ ^ 2 * f r₁) < A) (h0 : r₁ < ϱ 0) (s : ℝ) (hs : 0 ≤ s) : r₁ < ϱ s := by
  by_contra hc
  push Not at hc
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs (R.cr s) ⟨hc, h0.le⟩
  have h2 := R.eq u hu.1
  rw [hu0] at h2
  nlinarith [sq_nonneg (j u)]

include F R in
/-- **With enough of it they part for ever.** -/
theorem parts {r₁ : ℝ} (hr₁ : 0 < r₁) (h1 : 2 * E * (r₁ ^ 2 * f r₁) < A) (hE : 0 < E) (hg : ∀ r, r₁ < r → 0 < 2 * f r + r * f' r) (h0 : r₁ < ϱ 0) : (∀ s, 0 ≤ s → r₁ < ϱ s) ∧ Tendsto ϱ atTop atTop := by
  refine ⟨stays_out R h1 h0, ?_⟩
  have cG : ContinuousAt (fun r => 2 * E * (r ^ 2 * f r)) r₁ := (((continuousAt_id.pow 2).mul (F.deriv r₁ hr₁).continuousAt).const_smul (2 * E))
  obtain ⟨r₂, h12, hr2⟩ : ∃ r₂, r₁ < r₂ ∧ ∀ r ∈ Icc r₁ r₂, 2 * E * (r ^ 2 * f r) < A := by
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 (cG.eventually (gt_mem_nhds h1))
    refine ⟨r₁ + η / 2, by linarith, fun r hr => hb r ?_⟩
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h02 : r₂ < ϱ 0 := by
    by_contra hc
    push Not at hc
    have h3 := hr2 (ϱ 0) ⟨h0.le, hc⟩
    have h4 := R.eq 0 le_rfl
    nlinarith [sq_nonneg (j 0)]
  have out := stays_out R (hr2 r₂ ⟨h12.le, le_rfl⟩) h02
  have jmono : StrictMonoOn j (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs => (R.dj s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs' : 0 ≤ s := le_of_lt hs
    rw [(R.dj s hs').deriv]
    exact div_pos (mul_pos hE (hg _ (h12.trans (out s hs')))) (F.pos _ (R.pos s hs'))
  have unb : ∀ B, ∃ s, 0 ≤ s ∧ B < ϱ s := fun B => by
    by_contra hc
    push Not at hc
    have hsub : Icc r₂ B ⊆ Ioi 0 := fun r hr => (hr₁.trans h12).trans_le hr.1
    have hcf := F.contf.mono hsub
    have hc1 : ContinuousOn (fun r => E * (2 * f r + r * f' r) / f r) (Icc r₂ B) :=
      (continuousOn_const.mul ((continuousOn_const.mul hcf).add (continuousOn_id.mul (F.cont.mono hsub)))).div hcf fun r hr => (F.pos r (hsub hr)).ne'
    have hc2 : ContinuousOn (fun r => 2 * E * (r ^ 2 * f r) - A) (Icc r₂ B) := (continuousOn_const.mul ((continuousOn_pow 2).mul hcf)).sub continuousOn_const
    have hne : (Icc r₂ B).Nonempty := ⟨ϱ 0, (out 0 le_rfl).le, hc 0 le_rfl⟩
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc1
    obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc2
    set δ := E * (2 * f a + a * f' a) / f a
    have hδ : 0 < δ := div_pos (mul_pos hE (hg a (h12.trans_le ha.1))) (F.pos a (hsub ha))
    set C := 2 * E * (b ^ 2 * f b) - A
    have hC : ∀ s, 0 ≤ s → j s ^ 2 ≤ C := fun s hs => by rw [R.eq s hs]; exact hmax ⟨(out s hs).le, hc s hs⟩
    have hT : 0 ≤ (|C| + 1 + |j 0|) / δ := by positivity
    have h3 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici (0 : ℝ)) (f := j) (C := δ) (fun s hs => (R.dj s hs).continuousAt.continuousWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; exact (R.dj s (le_of_lt hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(R.dj s (le_of_lt hs)).deriv]; exact hmin ⟨(out s (le_of_lt hs)).le, hc s (le_of_lt hs)⟩) 0 (mem_Ici.2 le_rfl) _ hT hT
    have h4 : δ * ((|C| + 1 + |j 0|) / δ - 0) = |C| + 1 + |j 0| := by field_simp; ring
    rw [h4] at h3
    have h5 := hC _ hT
    have h6 := neg_abs_le (j 0)
    have h7 : |C| + 1 ≤ j ((|C| + 1 + |j 0|) / δ) := by linarith
    nlinarith [abs_nonneg C, le_abs_self C]
  obtain ⟨s₀, hs₀, h3⟩ := unb (ϱ 0)
  obtain ⟨u, hu, hup⟩ : ∃ u, 0 ≤ u ∧ 0 < j u := by
    by_contra hc
    push Not at hc
    have hanti : AntitoneOn ϱ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (R.dr s hs).continuousAt.continuousWithinAt) (fun s hs => by rw [interior_Ici] at hs; exact (R.dr s (le_of_lt hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have hs' : 0 ≤ s := le_of_lt hs
      rw [(R.dr s hs').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hc s hs') (mul_pos (F.pos _ (R.pos s hs')) (R.pos s hs')).le
    linarith [hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs₀) hs₀]
  have rmono : StrictMonoOn ϱ (Ici u) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici u) (fun s hs => (R.dr s (hu.trans hs)).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs' : 0 ≤ s := hu.trans (le_of_lt hs)
    rw [(R.dr s hs').deriv]
    exact div_pos (hup.trans (jmono (mem_Ici.2 hu) (mem_Ici.2 hs') hs)) (mul_pos (F.pos _ (R.pos s hs')) (R.pos s hs'))
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu, le_rfl⟩ (R.cr u)
  obtain ⟨t, ht, h4⟩ := unb (max B (ϱ c))
  have htu : u < t := by
    by_contra hcon
    push Not at hcon
    have := hcmax (show t ∈ Icc 0 u from ⟨ht, hcon⟩)
    exact absurd (this.trans (le_max_right B _)) (not_le.2 h4)
  filter_upwards [eventually_ge_atTop t] with v hv
  exact ((le_max_left B _).trans h4.le).trans (rmono.monotoneOn (mem_Ici.2 htu.le) (mem_Ici.2 (htu.le.trans hv)) hv)

end radial

/-! ## 2. Shortest lines round a centre -/

/-- The space `f(r) (dx² + dy² + dz²)`. -/
def round (f : ℝ → ℝ) : MetricField 3 := conf fun q => f (radius q)

/-- A shortest line in it, from the parameter `0` on, that does not meet the centre. -/
structure Line (f : ℝ → ℝ) (y : ℝ → Coord 3) : Prop where
  off : ∀ s, 0 ≤ s → y s ≠ 0
  twice : ∀ s, 0 ≤ s → TwiceDiffAt y s
  law : ∀ s, 0 ≤ s → IsGeodesicAt (round f) y s

/-- Twice the energy. -/
def twiceE (f : ℝ → ℝ) (y : ℝ → Coord 3) : ℝ := quad (round f) (y 0) (vel y 0)

/-- `x · P`: negative while it comes nearer. -/
def inward (f : ℝ → ℝ) (y : ℝ → Coord 3) (s : ℝ) : ℝ := ∑ l, y s l * (f (radius (y s)) * vel y s l)

/-- The square of the angular momentum. -/
def turnSq (f : ℝ → ℝ) (y : ℝ → Coord 3) : ℝ := radius (y 0) ^ 2 * ∑ l, (f (radius (y 0)) * vel y 0 l) ^ 2 - inward f y 0 ^ 2

theorem radius_sq (q : Coord 3) : radius q ^ 2 = ∑ l, q l ^ 2 := by rw [Fin.sum_univ_three]; exact Real.sq_sqrt (by positivity)

section line
variable {f f' : ℝ → ℝ} {y : ℝ → Coord 3}

/-- **The motion in the distance.** -/
theorem radial_of_line (F : Length f f') (Y : Line f y) : Radial f f' (twiceE f y / 2) (turnSq f y) (fun s => radius (y s)) (inward f y) := by
  have rp : ∀ s, 0 ≤ s → 0 < radius (y s) := fun s hs => Real.sqrt_pos.2 (radius_sq_pos (Y.off s hs))
  have dfr : ∀ s, 0 ≤ s → DifferentiableAt ℝ (fun q => f (radius q)) (y s) := fun s hs => (F.deriv _ (rp s hs)).differentiableAt.comp (y s) ((contDiffAt_radius (Y.off s hs)).differentiableAt (by norm_num))
  have f0 : ∀ s, 0 ≤ s → f (radius (y s)) ≠ 0 := fun s hs => (F.pos _ (rp s hs)).ne'
  have slopef : ∀ s, 0 ≤ s → ∀ l, pd l (fun q => f (radius q)) (y s) = f' (radius (y s)) * (y s l / radius (y s)) := fun s hs l => by
    rw [coordPartial_real_comp (F.deriv _ (rp s hs)).differentiableAt ((contDiffAt_radius (Y.off s hs)).differentiableAt (by norm_num)), (F.deriv _ (rp s hs)).deriv, coordPartial_radius (Y.off s hs)]
  have law : ∀ s, 0 ≤ s → ∀ l, HasDerivAt (fun u => f (radius (y u)) * vel y u l) (1 / 2 * (f' (radius (y s)) * (y s l / radius (y s)) * ∑ i, vel y s i ^ 2)) s := fun s hs l => by
    have h1 := (geodesic_conf (Ω := fun q => f (radius q)) (dfr s hs) (f0 s hs) (Y.twice s hs)).1 (Y.law s hs) l
    rwa [slopef s hs] at h1
  have dy : ∀ s, 0 ≤ s → ∀ l, HasDerivAt (fun u => y u l) (vel y s l) s := fun s hs l => ((Y.twice s hs).1 l).hasDerivAt
  have dr : ∀ s, 0 ≤ s → HasDerivAt (fun s => radius (y s)) (inward f y s / (f (radius (y s)) * radius (y s))) s := fun s hs => by
    have h1 := hasDerivAt_along (γ := y) ((contDiffAt_radius (Y.off s hs)).differentiableAt (by norm_num)) (Y.twice s hs).1
    refine h1.congr_deriv ?_
    rw [inward, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coordPartial_radius (Y.off s hs)]
    have := f0 s hs
    have := (rp s hs).ne'
    field_simp
  have en : ∀ s, 0 ≤ s → f (radius (y s)) * ∑ i, vel y s i ^ 2 = twiceE f y := fun s hs => by
    have h1 : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => quad (round f) (y u) (vel y u)) 0 u := fun u hu => hasDerivAt_speed (regular_conf (dfr u hu.1) (f0 u hu.1)) (Y.twice u hu.1) (Y.law u hu.1)
    have h2 := constant_of_has_deriv_right_zero (fun u hu => (h1 u hu).continuousAt.continuousWithinAt) (fun u hu => (h1 u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) s (right_mem_Icc.2 hs)
    rw [← quad_conf (Ω := fun q => f (radius q))]; exact h2
  have dj : ∀ s, 0 ≤ s → HasDerivAt (inward f y) (twiceE f y / 2 * (2 * f (radius (y s)) + radius (y s) * f' (radius (y s))) / f (radius (y s))) s := fun s hs => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (dy s hs l).mul (law s hs l)
    refine h1.congr_deriv ?_
    have hn := f0 s hs
    have hr := (rp s hs).ne'
    have rs := radius_sq (y s)
    rw [← en s hs, Finset.sum_add_distrib]
    have e1 : ∑ l, vel y s l * (f (radius (y s)) * vel y s l) = f (radius (y s)) * ∑ i, vel y s i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ l, y s l * (1 / 2 * (f' (radius (y s)) * (y s l / radius (y s)) * ∑ i, vel y s i ^ 2)) = 1 / 2 * (f' (radius (y s)) * radius (y s) * ∑ i, vel y s i ^ 2) := by
      have : ∀ l, y s l * (1 / 2 * (f' (radius (y s)) * (y s l / radius (y s)) * ∑ i, vel y s i ^ 2)) = (1 / 2 * (f' (radius (y s)) * (∑ i, vel y s i ^ 2) / radius (y s))) * y s l ^ 2 := fun l => by ring
      simp only [this, ← Finset.mul_sum, ← rs]
      field_simp
    rw [e1, e2]
    field_simp
  have ang : ∀ s, 0 ≤ s → radius (y s) ^ 2 * ∑ l, (f (radius (y s)) * vel y s l) ^ 2 - inward f y s ^ 2 = turnSq f y := fun s hs => by
    have h1 : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => radius (y u) ^ 2 * ∑ l, (f (radius (y u)) * vel y u l) ^ 2 - inward f y u ^ 2) 0 u := fun u hu => by
      have a1 := (dr u hu.1).pow 2
      have a2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (law u hu.1 l).pow 2
      refine ((a1.mul a2).sub ((dj u hu.1).pow 2)).congr_deriv ?_
      have hn := f0 u hu.1
      have hr := (rp u hu.1).ne'
      have e1 : ∑ l, (f (radius (y u)) * vel y u l) ^ 2 = f (radius (y u)) * twiceE f y := by rw [← en u hu.1, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have e2 : ∑ l, ((2 : ℕ) : ℝ) * (f (radius (y u)) * vel y u l) ^ (2 - 1) * (1 / 2 * (f' (radius (y u)) * (y u l / radius (y u)) * ∑ i, vel y u i ^ 2)) = f' (radius (y u)) / radius (y u) * (twiceE f y / f (radius (y u))) * inward f y u := by
        have h3 : ∑ i, vel y u i ^ 2 = twiceE f y / f (radius (y u)) := by rw [← en u hu.1]; field_simp
        rw [h3, inward, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by push_cast; ring
      simp only [Pi.pow_apply]
      rw [e1, e2]
      push_cast
      field_simp
      ring
    exact constant_of_has_deriv_right_zero (fun u hu => (h1 u hu).continuousAt.continuousWithinAt) (fun u hu => (h1 u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) s (right_mem_Icc.2 hs)
  refine ⟨rp, dr, dj, fun s hs => ?_⟩
  have h1 := ang s hs
  have e1 : ∑ l, (f (radius (y s)) * vel y s l) ^ 2 = f (radius (y s)) * twiceE f y := by rw [← en s hs, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1] at h1
  linear_combination -h1

end line

/-! ## 3. Merge or pass -/

/-- `r² f(r)` falls up to `r₀` and rises from there. -/
structure Valley (f f' : ℝ → ℝ) (r₀ : ℝ) : Prop where
  pos : 0 < r₀
  down : ∀ r ∈ Ioo 0 r₀, 2 * f r + r * f' r ≤ 0
  up : ∀ r, r₀ < r → 0 < 2 * f r + r * f' r

theorem Valley.least {f f' : ℝ → ℝ} {r₀ : ℝ} (F : Length f f') (v : Valley f f' r₀) {r : ℝ} (hr : 0 < r) : r₀ ^ 2 * f r₀ ≤ r ^ 2 * f r := by
  have d : ∀ r, 0 < r → HasDerivAt (fun r => r ^ 2 * f r) (r * (2 * f r + r * f' r)) r := fun r hr => by
    refine ((hasDerivAt_pow 2 r).mul (F.deriv r hr)).congr_deriv ?_
    push_cast; ring
  rcases le_total r r₀ with h | h
  · have hsub : Icc r r₀ ⊆ Ioi 0 := fun u hu => hr.trans_le hu.1
    exact antitoneOn_of_deriv_nonpos (convex_Icc r r₀) (fun u hu => (d u (hsub hu)).continuousAt.continuousWithinAt) (fun u hu => by rw [interior_Icc] at hu; exact (d u (hr.trans hu.1)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(d u (hr.trans hu.1)).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (hr.trans hu.1).le (v.down u ⟨hr.trans hu.1, hu.2⟩)) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  · have hsub : Icc r₀ r ⊆ Ioi 0 := fun u hu => v.pos.trans_le hu.1
    exact monotoneOn_of_deriv_nonneg (convex_Icc r₀ r) (fun u hu => (d u (hsub hu)).continuousAt.continuousWithinAt) (fun u hu => by rw [interior_Icc] at hu; exact (d u (v.pos.trans hu.1)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(d u (v.pos.trans hu.1)).deriv]; exact (mul_pos (v.pos.trans hu.1) (v.up u hu.1)).le) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

/-- **Merge or pass.** `b` is the distance at which the two would pass on straight lines: the angular momentum over the momentum far away, where `f` is `f∞`. Put `b₀² = r₀² f(r₀)/f∞`. Nearer than `b₀` and moving inwards the distance goes to zero; farther than `b₀`, from outside `r₀`, it stays above `r₀` and goes to infinity. -/
theorem merge_or_pass {f f' : ℝ → ℝ} {r₀ c b₀ b : ℝ} (F : Length f f') (v : Valley f f' r₀) (hc : 0 < c) (h0 : 0 < b₀) (hb₀ : b₀ ^ 2 * c = r₀ ^ 2 * f r₀) {y : ℝ → Coord 3} (Y : Line f y) (hE : 0 < twiceE f y) (hb : 0 ≤ b) (hA : turnSq f y = b ^ 2 * (c * twiceE f y)) :
    (b < b₀ → inward f y 0 < 0 → StrictAntiOn (fun s => radius (y s)) (Ici 0) ∧ Tendsto (fun s => radius (y s)) atTop (𝓝 0)) ∧
      (b₀ < b → r₀ < radius (y 0) → (∀ s, 0 ≤ s → r₀ < radius (y s)) ∧ Tendsto (fun s => radius (y s)) atTop atTop) := by
  have R := radial_of_line F Y
  constructor
  · intro hlt hin
    refine falls F R (fun r hr => ?_) hin
    have h1 := v.least F hr
    have h2 : b ^ 2 < b₀ ^ 2 := by nlinarith
    have h3 : b ^ 2 * c < r ^ 2 * f r := by nlinarith
    rw [hA]; nlinarith
  · intro hlt hout
    refine parts F R v.pos ?_ (by linarith) v.up hout
    have h2 : b₀ ^ 2 < b ^ 2 := by nlinarith
    have h3 : r₀ ^ 2 * f r₀ < b ^ 2 * c := by nlinarith
    rw [hA]; nlinarith

/-! ## 4. The small body at a large one -/

/-- `V³ (2 + w V)` with `V = 1 + M/r`. -/
def smallF (M w r : ℝ) : ℝ := (1 + M / r) ^ 3 * (2 + w * (1 + M / r))

def smallF' (M w r : ℝ) : ℝ := 2 * (1 + M / r) ^ 2 * (3 + 2 * (w * (1 + M / r))) * (-(M / r ^ 2))

theorem small_length {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w) : Length (smallF M w) (smallF' M w) := by
  have dV : ∀ r, 0 < r → HasDerivAt (fun r : ℝ => 1 + M / r) (-(M / r ^ 2)) r := fun r hr => by
    have h1 := ((hasDerivAt_inv hr.ne').const_mul M).const_add 1
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp only [div_eq_mul_inv])).congr_deriv ?_
    ring
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have : 0 < 1 + M / r := by positivity
    unfold smallF; positivity
  · refine (((dV r hr).pow 3).mul (((dV r hr).const_mul w).const_add 2)).congr_deriv ?_
    unfold smallF'; push_cast; simp only [Pi.pow_apply]; ring
  · have c1 : ContinuousOn (fun r : ℝ => M / r) (Ioi 0) := continuousOn_const.div continuousOn_id fun r hr => ne_of_gt hr
    have c2 : ContinuousOn (fun r : ℝ => M / r ^ 2) (Ioi 0) := continuousOn_const.div (continuousOn_pow 2) fun r hr => (pow_pos hr 2).ne'
    unfold smallF'
    fun_prop

/-- **The valley of a small body with the energy `w`**: at the place where `V = 1 + M/r` is the positive root of `w V² + (1 − 2w) V = 3`. -/
theorem small_valley {M w v : ℝ} (hM : 0 < M) (hw : 0 ≤ w) (hv : 1 < v) (hroot : w * v ^ 2 + (1 - 2 * w) * v = 3) : Valley (smallF M w) (smallF' M w) (M / (v - 1)) := by
  have hv1 : 0 < v - 1 := by linarith
  have key : ∀ r, 0 < r → 2 * smallF M w r + r * smallF' M w r = 2 * (1 + M / r) ^ 2 * ((v - (1 + M / r)) * (w * ((1 + M / r) + v) + (1 - 2 * w))) := fun r hr => by
    have e : r * (M / r ^ 2) = (1 + M / r) - 1 := by field_simp; ring
    have e2 : r * smallF' M w r = -(2 * (1 + M / r) ^ 2 * (3 + 2 * (w * (1 + M / r))) * ((1 + M / r) - 1)) := by rw [← e, smallF']; ring
    rw [e2, smallF]
    linear_combination (-(2 * (1 + M / r) ^ 2)) * hroot
  have inner : ∀ r, 0 < r → 0 < w * ((1 + M / r) + v) + (1 - 2 * w) := fun r hr => by
    have : 0 < M / r := by positivity
    nlinarith
  refine ⟨by positivity, fun r hr => ?_, fun r hr => ?_⟩
  · rw [key r hr.1]
    have h1 : v - 1 < M / r := by rw [lt_div_iff₀ hr.1, mul_comm]; exact (lt_div_iff₀ hv1).1 hr.2
    have h2 := inner r hr.1
    have h3 : v - (1 + M / r) < 0 := by linarith
    have h4 : 0 < 2 * (1 + M / r) ^ 2 := by have : 0 < M / r := div_pos hM hr.1; positivity
    exact (mul_neg_of_pos_of_neg h4 (mul_neg_of_neg_of_pos h3 h2)).le
  · have hr0 : 0 < r := lt_trans (by positivity) hr
    rw [key r hr0]
    have h1 : M / r < v - 1 := by rw [div_lt_iff₀ hr0, mul_comm]; exact (div_lt_iff₀ hv1).1 hr
    have h2 := inner r hr0
    have h3 : 0 < v - (1 + M / r) := by linarith
    have h4 : 0 < 2 * (1 + M / r) ^ 2 := by have : 0 < M / r := div_pos hM hr0; positivity
    exact mul_pos h4 (mul_pos h3 h2)

/-- There is such a root at every energy, between `2` and `3`. -/
theorem small_root {w : ℝ} (hw : 0 ≤ w) : ∃ v, 1 < v ∧ v ≤ 3 ∧ w * v ^ 2 + (1 - 2 * w) * v = 3 := by
  have hc : ContinuousOn (fun v : ℝ => w * v ^ 2 + (1 - 2 * w) * v) (Icc 2 3) := by fun_prop
  obtain ⟨v, hv, h⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hc (show (3 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨v, by linarith [hv.1], hv.2, h⟩

/-- **A small body at a large one, at every speed**: there is a distance `b₀` that decides. -/
theorem small_merges {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w) : ∃ r₀ b₀ : ℝ, 0 < r₀ ∧ 0 < b₀ ∧ ∀ y, Line (smallF M w) y → 0 < twiceE (smallF M w) y → ∀ b, 0 ≤ b → turnSq (smallF M w) y = b ^ 2 * ((2 + w) * twiceE (smallF M w) y) →
    (b < b₀ → inward (smallF M w) y 0 < 0 → Tendsto (fun s => radius (y s)) atTop (𝓝 0)) ∧ (b₀ < b → r₀ < radius (y 0) → (∀ s, 0 ≤ s → r₀ < radius (y s)) ∧ Tendsto (fun s => radius (y s)) atTop atTop) := by
  obtain ⟨v, hv, -, hroot⟩ := small_root hw
  have F := small_length hM hw
  have W := small_valley hM hw hv hroot
  have p := F.pos _ W.pos
  have hc : 0 < 2 + w := by linarith
  have hX : 0 < (M / (v - 1)) ^ 2 * smallF M w (M / (v - 1)) / (2 + w) := div_pos (mul_pos (pow_pos W.pos 2) p) hc
  refine ⟨_, √((M / (v - 1)) ^ 2 * smallF M w (M / (v - 1)) / (2 + w)), W.pos, Real.sqrt_pos.2 hX, fun y Y hE b hb hA => ?_⟩
  have hb₀ : √((M / (v - 1)) ^ 2 * smallF M w (M / (v - 1)) / (2 + w)) ^ 2 * (2 + w) = (M / (v - 1)) ^ 2 * smallF M w (M / (v - 1)) := by rw [Real.sq_sqrt hX.le, div_mul_cancel₀ _ hc.ne']
  have h := merge_or_pass F W hc (Real.sqrt_pos.2 hX) hb₀ Y hE hb hA
  exact ⟨fun h1 h2 => (h.1 h1 h2).2, h.2⟩

/-- **For a slow small body it is `(3√3/2) M`**, and the valley is at `M/2`. -/
theorem slow_small {M : ℝ} (hM : 0 < M) : Valley (smallF M 0) (smallF' M 0) (M / 2) ∧ (3 * √3 / 2 * M) ^ 2 * 2 = (M / 2) ^ 2 * smallF M 0 (M / 2) := by
  have h := small_valley (w := 0) (v := 3) hM le_rfl (by norm_num) (by norm_num)
  norm_num at h
  refine ⟨h, ?_⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : smallF M 0 (M / 2) = 54 := by unfold smallF; have := hM.ne'; field_simp; norm_num
  rw [e]
  linear_combination (9 / 2 * M ^ 2) * h3

/-! ## 5. Two bodies of any sizes that drift slowly -/

/-- Ferrell and Eardley's length for the place of one body seen from the other: `M` the whole mass, `μ = m₀m₁/M`. Put in. -/
def drift (M μ r : ℝ) : ℝ := (1 + M / r) ^ 3 - 2 * μ * M ^ 2 / r ^ 3

def drift' (M μ r : ℝ) : ℝ := -(3 * M / r ^ 2) * (1 + M / r) ^ 2 + 6 * μ * M ^ 2 / r ^ 4

/-- For a small second body it is the length derived in `SmallMoves.lean`, up to a factor. -/
theorem drift_small (M r : ℝ) : 2 * drift M 0 r = smallF M 0 r := by unfold drift smallF; ring

theorem drift_sq {M μ r : ℝ} (hr : 0 < r) : r ^ 2 * drift M μ r = r ^ 2 + 3 * M * r + 3 * M ^ 2 + M ^ 2 * (M - 2 * μ) / r := by unfold drift; field_simp; ring

theorem drift_length {M μ : ℝ} (hM : 0 < M) (hμ : 2 * μ < M) : Length (drift M μ) (drift' M μ) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have h1 := drift_sq (M := M) (μ := μ) hr
    have h2 : 0 < M - 2 * μ := by linarith
    have h3 : 0 < r ^ 2 * drift M μ r := by rw [h1]; positivity
    exact pos_of_mul_pos_right h3 (sq_nonneg r)
  · have dV : HasDerivAt (fun r : ℝ => 1 + M * r⁻¹) (-(M / r ^ 2)) r := (((hasDerivAt_inv hr.ne').const_mul M).const_add 1).congr_deriv (by ring)
    have dW : HasDerivAt (fun r : ℝ => 2 * μ * M ^ 2 * (r ^ 3)⁻¹) (-(6 * μ * M ^ 2 / r ^ 4)) r := by
      refine (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr.ne')).const_mul (2 * μ * M ^ 2)).congr_deriv ?_
      have := hr.ne'
      push_cast; field_simp; ring
    have e : drift M μ = fun r => (1 + M * r⁻¹) ^ 3 - 2 * μ * M ^ 2 * (r ^ 3)⁻¹ := funext fun r => by unfold drift; simp only [div_eq_mul_inv]
    rw [e]
    refine ((dV.pow 3).sub dW).congr_deriv ?_
    unfold drift'; push_cast; simp only [div_eq_mul_inv]; ring
  · have c1 : ContinuousOn (fun r : ℝ => M / r) (Ioi 0) := continuousOn_const.div continuousOn_id fun r hr => ne_of_gt hr
    have c2 : ContinuousOn (fun r : ℝ => 3 * M / r ^ 2) (Ioi 0) := continuousOn_const.div (continuousOn_pow 2) fun r hr => (pow_pos hr 2).ne'
    have c3 : ContinuousOn (fun r : ℝ => 6 * μ * M ^ 2 / r ^ 4) (Ioi 0) := continuousOn_const.div (continuousOn_pow 4) fun r hr => (pow_pos hr 4).ne'
    unfold drift'
    exact (c2.neg.mul ((continuousOn_const.add c1).pow 2)).add c3

/-- The valley is at the root of `2r³ + 3M r² = M² (M − 2μ)`. -/
theorem drift_valley {M μ r₀ : ℝ} (hM : 0 < M) (h0 : 0 < r₀) (hroot : 2 * r₀ ^ 3 + 3 * M * r₀ ^ 2 = M ^ 2 * (M - 2 * μ)) : Valley (drift M μ) (drift' M μ) r₀ := by
  have key : ∀ r, 0 < r → 2 * drift M μ r + r * drift' M μ r = (r - r₀) * (2 * (r ^ 2 + r * r₀ + r₀ ^ 2) + 3 * M * (r + r₀)) / r ^ 3 := fun r hr => by
    have hn := hr.ne'
    have e : 2 * drift M μ r + r * drift' M μ r = (2 * r ^ 3 + 3 * M * r ^ 2 - M ^ 2 * (M - 2 * μ)) / r ^ 3 := by unfold drift drift'; field_simp; ring
    rw [e, ← hroot]; congr 1; ring
  refine ⟨h0, fun r hr => ?_, fun r hr => ?_⟩
  · rw [key r hr.1]
    have h1 : 0 < 2 * (r ^ 2 + r * r₀ + r₀ ^ 2) + 3 * M * (r + r₀) := by have := hr.1; positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) h1.le) (pow_pos hr.1 3).le
  · have hr0 := h0.trans hr
    rw [key r hr0]
    have h1 : 0 < 2 * (r ^ 2 + r * r₀ + r₀ ^ 2) + 3 * M * (r + r₀) := by positivity
    exact div_pos (mul_pos (by linarith) h1) (pow_pos hr0 3)

/-- **For every two masses there is a distance that decides.** -/
theorem two_holes {m₀ m₁ : ℝ} (h0 : 0 < m₀) (h1 : 0 < m₁) :
    let f := drift (m₀ + m₁) (m₀ * m₁ / (m₀ + m₁))
    ∃ r₀ b₀ : ℝ, 0 < r₀ ∧ 0 < b₀ ∧ ∀ y, Line f y → 0 < twiceE f y → ∀ b, 0 ≤ b → turnSq f y = b ^ 2 * (1 * twiceE f y) →
      (b < b₀ → inward f y 0 < 0 → Tendsto (fun s => radius (y s)) atTop (𝓝 0)) ∧ (b₀ < b → r₀ < radius (y 0) → (∀ s, 0 ≤ s → r₀ < radius (y s)) ∧ Tendsto (fun s => radius (y s)) atTop atTop) := by
  intro f
  set M := m₀ + m₁
  set μ := m₀ * m₁ / M
  have hM : 0 < M := add_pos h0 h1
  have hμ0 : 0 < μ := div_pos (mul_pos h0 h1) hM
  have hμ : 2 * μ < M := by
    have : 2 * (m₀ * m₁) < M * M := by show 2 * (m₀ * m₁) < (m₀ + m₁) * (m₀ + m₁); nlinarith
    show 2 * (m₀ * m₁ / M) < M
    rw [mul_div_assoc', div_lt_iff₀ hM]; exact this
  have hk : 0 < M ^ 2 * (M - 2 * μ) := mul_pos (pow_pos hM 2) (by linarith)
  have hc : ContinuousOn (fun r : ℝ => 2 * r ^ 3 + 3 * M * r ^ 2) (Icc 0 M) := by fun_prop
  obtain ⟨r₀, hr, hroot⟩ := intermediate_value_Icc hM.le hc (show M ^ 2 * (M - 2 * μ) ∈ Icc _ _ from ⟨by rw [show (2 : ℝ) * 0 ^ 3 + 3 * M * 0 ^ 2 = 0 by ring]; exact hk.le, by nlinarith [pow_pos hM 3, mul_pos (pow_pos hM 2) hμ0]⟩)
  have hroot' : 2 * r₀ ^ 3 + 3 * M * r₀ ^ 2 = M ^ 2 * (M - 2 * μ) := hroot
  have hr0 : 0 < r₀ := by
    rcases hr.1.lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2] at hroot'; norm_num at hroot'; rcases hroot' with h3 | h3 <;> linarith
  have F := drift_length hM hμ
  have W := drift_valley hM hr0 hroot'
  have p := F.pos _ hr0
  refine ⟨r₀, √(r₀ ^ 2 * f r₀), hr0, Real.sqrt_pos.2 (mul_pos (pow_pos hr0 2) p), fun y Y hE b hb hA => ?_⟩
  have h := merge_or_pass F W one_pos (Real.sqrt_pos.2 (mul_pos (pow_pos hr0 2) p)) (by rw [Real.sq_sqrt (mul_pos (pow_pos hr0 2) p).le, mul_one]) Y hE hb hA
  exact ⟨fun h1 h2 => (h.1 h1 h2).2, h.2⟩

/-- **Two equal holes merge exactly when they would pass nearer than `(3 + √3)/2` times their whole mass `M`.** If they pass, they are never nearer than `(√3 − 1)/2 · M`. -/
theorem equal_holes {M : ℝ} (hM : 0 < M) {y : ℝ → Coord 3} (Y : Line (drift M (M / 4)) y) (hE : 0 < twiceE (drift M (M / 4)) y) {b : ℝ} (hb : 0 ≤ b) (hA : turnSq (drift M (M / 4)) y = b ^ 2 * (1 * twiceE (drift M (M / 4)) y)) :
    (b < (3 + √3) / 2 * M → inward (drift M (M / 4)) y 0 < 0 → StrictAntiOn (fun s => radius (y s)) (Ici 0) ∧ Tendsto (fun s => radius (y s)) atTop (𝓝 0)) ∧
      ((3 + √3) / 2 * M < b → (√3 - 1) / 2 * M < radius (y 0) → (∀ s, 0 ≤ s → (√3 - 1) / 2 * M < radius (y s)) ∧ Tendsto (fun s => radius (y s)) atTop atTop) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h31 : 1 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hr0 : 0 < (√3 - 1) / 2 * M := mul_pos (by linarith) hM
  have hroot : 2 * ((√3 - 1) / 2 * M) ^ 3 + 3 * M * ((√3 - 1) / 2 * M) ^ 2 = M ^ 2 * (M - 2 * (M / 4)) := by
    linear_combination (M ^ 3 * (√3 / 4)) * h3
  have F := drift_length (μ := M / 4) hM (by linarith)
  have W := drift_valley hM hr0 hroot
  refine merge_or_pass F W one_pos (by positivity) ?_ Y hE hb hA
  rw [drift_sq hr0, mul_one]
  have hn := hM.ne'
  have h4 : M ^ 2 * (M - 2 * (M / 4)) / ((√3 - 1) / 2 * M) = (√3 + 1) / 2 * M ^ 2 := by
    rw [div_eq_iff hr0.ne']; linear_combination (-(M ^ 3 / 4)) * h3
  rw [h4]; ring

end RH.ShrinkingPair.MergeOrPass

end

#print axioms RH.ShrinkingPair.MergeOrPass.merge_or_pass
#print axioms RH.ShrinkingPair.MergeOrPass.small_valley
#print axioms RH.ShrinkingPair.MergeOrPass.small_merges
#print axioms RH.ShrinkingPair.MergeOrPass.slow_small
#print axioms RH.ShrinkingPair.MergeOrPass.two_holes
#print axioms RH.ShrinkingPair.MergeOrPass.equal_holes
