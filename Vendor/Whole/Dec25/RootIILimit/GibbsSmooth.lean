import Vendor.Whole.Dec25.RootIILimit.GibbsWork

/-!
# The thermal heat of the lattice is differentiable in the temperature and the coupling, and the first law with nothing assumed

`GibbsWork.lean` has `dQ = T dS + (⟨V⟩ − ⟨V⟩_lowest) dε` as an equivalence: the heat is differentiable along a path exactly when the entropy is, with that relation. Here both are proved
to be differentiable along every differentiable path of `t > 0`, `ε > 0`.

* `remainder_lipschitz`: `R_s(t, ε) = Z(t + s, ε) − Z(t, ε) + s E(t, ε)`, `E = ∑ λ_k e^{−tλ_k}`, is Lipschitz in `(t, ε)` with a constant `s² L`, from `|λ_k(ε') − λ_k(ε)| ≤ |ε' − ε| λ_k/π²`
  (`lamN_bounds`).
* **`thermQ_path_differentiable`**: so the slopes of `E` along a path are, up to `s L`, the slopes of the differentiable function `(Z(t, ε) − Z(t + s, ε))/s`; they converge.
* **`thermal_first_law'`**, **`gowdy_thermal_first_law'`**: the first law of the thermal states with no hypothesis on the heat or the entropy.

Used by name: `lamN_bounds` (`ManyPoints/Coupled.lean`), `hasSum_circleZ` (`CircleTrace.lean`), `hasDerivAt_circleZ_path`, `thermal_first_law`, `gowdy_thermal_first_law`
(`GibbsWork.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit.Gibbs
open RH.GravityLaw.CircleBox (circleZ hasSum_circleZ circleZ_pos)

open scoped Topology

/-! ## 1. One level -/

/-- The remainder of one level. -/
def remT (s t x : ℝ) : ℝ := Real.exp (-((t + s) * x)) - Real.exp (-(t * x)) + s * (x * Real.exp (-(t * x)))

theorem remT_eq (s t x : ℝ) : remT s t x = Real.exp (-(t * x)) * (Real.exp (-(s * x)) - 1 + s * x) := by
  rw [remT, show -((t + s) * x) = -(t * x) + -(s * x) by ring, Real.exp_add]; ring

theorem exp_rem {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x ^ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-x) * (x + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h3.le
  refine ⟨by linarith, ?_⟩
  have h5 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    refine le_of_mul_le_mul_right (h4.trans ?_) (show 0 < x + 1 by linarith)
    nlinarith [pow_nonneg hx 3]
  linarith

theorem sq_exp_le {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) : x ^ 2 * Real.exp (-(m * x)) ≤ 8 / m ^ 2 * Real.exp (-(m / 2 * x)) := by
  have h1 := Real.pow_div_factorial_le_exp (m / 2 * x) (by positivity) 2
  have h2 : Real.exp (-(m / 2 * x)) = Real.exp (m / 2 * x) * Real.exp (-(m * x)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))) (Real.exp_pos _).le
  norm_num [Nat.factorial]; field_simp; ring

theorem cube_exp_le {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) : x ^ 3 * Real.exp (-(m * x)) ≤ 48 / m ^ 3 * Real.exp (-(m / 2 * x)) := by
  have h1 := Real.pow_div_factorial_le_exp (m / 2 * x) (by positivity) 3
  have h2 : Real.exp (-(m / 2 * x)) = Real.exp (m / 2 * x) * Real.exp (-(m * x)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))) (Real.exp_pos _).le
  norm_num [Nat.factorial]; field_simp; ring

/-- The remainder in the time. -/
theorem remT_time {s m t t₀ x : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (ht : m ≤ t) (ht₀ : m ≤ t₀) (hx : 0 ≤ x) :
    |remT s t x - remT s t₀ x| ≤ s ^ 2 * |t - t₀| * (48 / m ^ 3 * Real.exp (-(m / 2 * x))) := by
  obtain ⟨g0, g1⟩ := exp_rem (mul_nonneg hs hx)
  have h1 : |Real.exp (-(t * x)) - Real.exp (-(t₀ * x))| ≤ x * Real.exp (-(m * x)) * |t - t₀| := by
    have := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => Real.exp (-(u * x))) (f' := fun u => -(x * Real.exp (-(u * x))))
      (C := x * Real.exp (-(m * x))) (fun u _ => (by
        simpa [mul_comm] using (((hasDerivAt_id u).mul_const x).neg).exp : HasDerivAt _ _ u).hasDerivWithinAt) (fun u hu => by
        rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hu hx))) hx) (show t₀ ∈ Ici m from ht₀) (show t ∈ Ici m from ht)
    simpa [Real.norm_eq_abs] using this
  rw [remT_eq, remT_eq, ← sub_mul, abs_mul, abs_of_nonneg g0]
  calc _ ≤ x * Real.exp (-(m * x)) * |t - t₀| * (s * x) ^ 2 := mul_le_mul h1 g1 g0 (by positivity)
    _ = s ^ 2 * |t - t₀| * (x ^ 3 * Real.exp (-(m * x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_exp_le hm hx) (by positivity)

/-- The remainder in the level. -/
theorem remT_level {s m μ a x y h : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hμ : μ ≤ a) (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) (h0 : |y - x| ≤ h * a) :
    |remT s (2 * m) y - remT s (2 * m) x| ≤ s ^ 2 * h * (104 / m ^ 2 * Real.exp (-(m / 2 * μ))) := by
  set t := 2 * m with ht
  have hd : ∀ u ∈ Ici a, HasDerivWithinAt (remT s t) (Real.exp (-(t * u)) * (t * (1 - s * u - Real.exp (-(s * u))) + s * (1 - Real.exp (-(s * u))))) (Ici a) u := fun u _ => by
    have e : ∀ c : ℝ, HasDerivAt (fun x => Real.exp (-(c * x))) (Real.exp (-(c * u)) * -c) u := fun c => by
      simpa using (((hasDerivAt_id u).const_mul c).neg).exp
    have := ((e t).mul (((e s).sub_const 1).add ((hasDerivAt_id u).const_mul s)))
    refine ((this.congr_of_eventuallyEq (Eventually.of_forall fun x => remT_eq s t x)).congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.add_apply, id]; ring
  have hb : ∀ u ∈ Ici a, ‖Real.exp (-(t * u)) * (t * (1 - s * u - Real.exp (-(s * u))) + s * (1 - Real.exp (-(s * u))))‖ ≤
      s ^ 2 * (104 / m ^ 2 * Real.exp (-(m / 2 * μ))) / a := fun u hu => by
    have hu' : a ≤ u := hu
    have hu0 : 0 < u := ha.trans_le hu'
    obtain ⟨g0, g1⟩ := exp_rem (mul_nonneg hs hu0.le)
    have g2 : Real.exp (-(s * u)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hu0.le))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, le_div_iff₀ ha]
    have k1 : |t * (1 - s * u - Real.exp (-(s * u))) + s * (1 - Real.exp (-(s * u)))| ≤ s ^ 2 * (t * u ^ 2 + u) := by
      have t0 : 0 ≤ t := by positivity
      have a1 := mul_le_mul_of_nonneg_left g1 t0
      have a2 := mul_nonneg t0 g0
      have a3 : s * (1 - Real.exp (-(s * u))) ≤ s * (s * u) := mul_le_mul_of_nonneg_left (by linarith) hs
      have a4 : 0 ≤ s * (1 - Real.exp (-(s * u))) := mul_nonneg hs (by linarith)
      have a5 : 0 ≤ s ^ 2 * u := by positivity
      have a6 : 0 ≤ t * (s * u) ^ 2 := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have k2 : Real.exp (-(t * u)) ≤ Real.exp (-(m * u)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hu0.le))
    have k3 := cube_exp_le hm hu0.le
    have k4 := sq_exp_le hm hu0.le
    have k5 : Real.exp (-(m / 2 * u)) ≤ Real.exp (-(m / 2 * μ)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hμ.trans hu') (by positivity)))
    calc _ ≤ Real.exp (-(m * u)) * (s ^ 2 * (t * u ^ 2 + u)) * u := by gcongr
      _ = s ^ 2 * (t * (u ^ 3 * Real.exp (-(m * u))) + u ^ 2 * Real.exp (-(m * u))) := by ring
      _ ≤ s ^ 2 * (t * (48 / m ^ 3 * Real.exp (-(m / 2 * u))) + 8 / m ^ 2 * Real.exp (-(m / 2 * u))) := by gcongr
      _ = s ^ 2 * (104 / m ^ 2 * Real.exp (-(m / 2 * u))) := by rw [ht]; field_simp; ring
      _ ≤ _ := by gcongr
  have h1 := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (show x ∈ Ici a from hx) (show y ∈ Ici a from hy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans (le_of_eq ?_))
  field_simp

/-! ## 2. All the levels -/

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ}

/-- The sum `∑ λ_k e^{−tλ_k}`, through the thermal heat. -/
def enZ (n : ℕ) (ε t : ℝ) : ℝ := circleZ T ε t (n + 1) * (thermQ T n ε t + lamN T (n + 1) 0 ε)

theorem hasSum_enZ {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : HasSum (fun k => lamN T (n + 1) k ε * Real.exp (-(t * lamN T (n + 1) k ε))) (enZ T n ε t) := by
  have he := levels_lattice T n hε
  have h := ((hasSum_gQ he ht).add ((hasSum_gW he ht).mul_left (lamN T (n + 1) 0 ε))).mul_left (circleZ T ε t (n + 1))
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  rw [← circleZ_mul_thermW T hε ht k]
  change _ = circleZ T ε t (n + 1) * (levN T n ε k * thermW T n ε t k + lamN T (n + 1) 0 ε * thermW T n ε t k)
  rw [levN]; ring

/-- **The remainder is Lipschitz with the constant `s² L`.** -/
theorem remainder_lipschitz {m : ℝ} (hm : 0 < m) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s, 0 < s → ∀ t, m ≤ t → ∀ ε, 0 ≤ ε → ∀ ε₀, 0 ≤ ε₀ →
    |(circleZ T ε (t + s) (n + 1) - circleZ T ε t (n + 1) + s * enZ T n ε t) -
      (circleZ T ε₀ (2 * m + s) (n + 1) - circleZ T ε₀ (2 * m) (n + 1) + s * enZ T n ε₀ (2 * m))| ≤ s ^ 2 * L * (|t - 2 * m| + |ε - ε₀|) := by
  set W := circleZ T 0 (m / 2) (n + 1) with hW
  have hWs := hasSum_circleZ T (n + 1) le_rfl (half_pos hm)
  have hW0 : 0 ≤ W := (circleZ_pos T (n + 1) le_rfl (half_pos hm)).le
  have hrem : ∀ {s t ε : ℝ}, 0 < s → 0 < t → 0 ≤ ε → HasSum (fun k => remT s t (lamN T (n + 1) k ε))
      (circleZ T ε (t + s) (n + 1) - circleZ T ε t (n + 1) + s * enZ T n ε t) := fun {s t ε} hs ht hε =>
    ((hasSum_circleZ T (n + 1) hε (add_pos ht hs)).sub (hasSum_circleZ T (n + 1) hε ht)).add ((hasSum_enZ T hε ht).mul_left s)
  refine ⟨(48 / m ^ 3 + 104 / m ^ 2) * W, by positivity, fun s hs t ht ε hε ε₀ hε₀ => ?_⟩
  have h2m : 0 < 2 * m := by linarith
  have hsum := (hrem hs (hm.trans_le ht) hε).sub (hrem hs h2m hε₀)
  have hpos : ∀ k, 0 < lamN T (n + 1) k 0 := fun k => lt_of_lt_of_le (by positivity) (lamN_lower_bound T (n + 1) le_rfl k)
  have hterm : ∀ k, |remT s t (lamN T (n + 1) k ε) - remT s (2 * m) (lamN T (n + 1) k ε₀)| ≤
      s ^ 2 * (48 / m ^ 3 * |t - 2 * m| + 104 / m ^ 2 * |ε - ε₀|) * Real.exp (-(m / 2 * lamN T (n + 1) k 0)) := fun k => by
    have b1 := (lamN_bounds T (n + 1) le_rfl hε k).1
    have b0 := (lamN_bounds T (n + 1) le_rfl hε₀ k).1
    have a1 := remT_time (x := lamN T (n + 1) k ε) hs.le hm ht (by linarith : m ≤ 2 * m) ((hpos k).le.trans b1)
    have a2 : Real.exp (-(m / 2 * lamN T (n + 1) k ε)) ≤ Real.exp (-(m / 2 * lamN T (n + 1) k 0)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left b1 (by positivity)))
    have pi1 : 1 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have a3 : |remT s (2 * m) (lamN T (n + 1) k ε) - remT s (2 * m) (lamN T (n + 1) k ε₀)| ≤
        s ^ 2 * |ε - ε₀| * (104 / m ^ 2 * Real.exp (-(m / 2 * lamN T (n + 1) k 0))) := by
      rcases le_total ε₀ ε with h | h
      · obtain ⟨c1, c2⟩ := lamN_bounds T (n + 1) hε₀ h k
        refine remT_level hs.le hm b0 ((hpos k).trans_le b0) le_rfl c1 ?_
        rw [abs_of_nonneg (sub_nonneg.2 c1), abs_of_nonneg (sub_nonneg.2 h)]
        nlinarith [mul_le_mul_of_nonneg_right pi1 (mul_nonneg (sub_nonneg.2 h) ((hpos k).le.trans b0))]
      · obtain ⟨c1, c2⟩ := lamN_bounds T (n + 1) hε h k
        refine remT_level hs.le hm b1 ((hpos k).trans_le b1) c1 le_rfl ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 c1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
        nlinarith [mul_le_mul_of_nonneg_right pi1 (mul_nonneg (sub_nonneg.2 h) ((hpos k).le.trans b1))]
    calc _ ≤ |remT s t (lamN T (n + 1) k ε) - remT s (2 * m) (lamN T (n + 1) k ε)| + |remT s (2 * m) (lamN T (n + 1) k ε) - remT s (2 * m) (lamN T (n + 1) k ε₀)| :=
          abs_sub_le _ _ _
      _ ≤ s ^ 2 * |t - 2 * m| * (48 / m ^ 3 * Real.exp (-(m / 2 * lamN T (n + 1) k 0))) + s ^ 2 * |ε - ε₀| * (104 / m ^ 2 * Real.exp (-(m / 2 * lamN T (n + 1) k 0))) :=
          add_le_add (a1.trans (by gcongr)) a3
      _ = _ := by ring
  have hmaj := hWs.mul_left (s ^ 2 * (48 / m ^ 3 * |t - 2 * m| + 104 / m ^ 2 * |ε - ε₀|))
  have h1 : |_| ≤ _ := abs_le.2 ⟨neg_le.1 (hasSum_le (fun k => neg_le.1 (abs_le.1 (hterm k)).1) hsum.neg hmaj), hasSum_le (fun k => (abs_le.1 (hterm k)).2) hsum hmaj⟩
  refine h1.trans ?_
  rw [← hW]
  have x1 := abs_nonneg (t - 2 * m)
  have x2 := abs_nonneg (ε - ε₀)
  have y1 : 0 ≤ 48 / m ^ 3 := by positivity
  have y2 : 0 ≤ 104 / m ^ 2 := by positivity
  have : (48 / m ^ 3 * |t - 2 * m| + 104 / m ^ 2 * |ε - ε₀|) ≤ (48 / m ^ 3 + 104 / m ^ 2) * (|t - 2 * m| + |ε - ε₀|) := by
    nlinarith [mul_nonneg y1 x2, mul_nonneg y2 x1]
  calc _ ≤ s ^ 2 * ((48 / m ^ 3 + 104 / m ^ 2) * (|t - 2 * m| + |ε - ε₀|)) * W := by gcongr
    _ = _ := by ring

/-! ## 3. The heat along a path -/

/-- A real function that is, for every `δ > 0`, eventually within `δ` of some number has a limit. -/
theorem exists_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} (h : ∀ δ > 0, ∃ c, ∀ᶠ x in l, |f x - c| ≤ δ) : ∃ d, Tendsto f l (𝓝 d) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩)
  obtain ⟨c, hc⟩ := h (δ / 3) (by positivity)
  refine ⟨f '' {x | |f x - c| ≤ δ / 3}, image_mem_map hc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' := abs_le.1 (show |f x - c| ≤ δ / 3 from hx)
  have hy' := abs_le.1 (show |f y - c| ≤ δ / 3 from hy)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem enZ_path_differentiable {t ε : ℝ → ℝ} {t' ε' τ : ℝ} (ht : HasDerivAt t t' τ) (hε : HasDerivAt ε ε' τ) (t0 : 0 < t τ) (e0 : 0 < ε τ) :
    ∃ d, HasDerivAt (fun r => enZ T n (ε r) (t r)) d τ := by
  obtain ⟨L, hL0, hL⟩ := remainder_lipschitz T (n := n) (half_pos t0)
  rw [show 2 * (t τ / 2) = t τ by ring] at hL
  simp only [hasDerivAt_iff_tendsto_slope]
  refine exists_limit fun δ hδ => ?_
  set M := |t'| + |ε'| + 2 with hM
  have hM0 : 0 < M := by positivity
  set s := δ / (2 * (L * M + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsL : s * (L * M) ≤ δ / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hL0 hM0.le]
  -- the differentiable part
  have p1 := hasDerivAt_circleZ_path T (n := n) ht hε t0 e0
  have p2 := hasDerivAt_circleZ_path T (n := n) (ht.add_const s) hε (add_pos t0 hs0) e0
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun r => (circleZ T (ε r) (t r) (n + 1) - circleZ T (ε r) (t r + s) (n + 1)) / s) d τ := ⟨_, (p1.sub p2).div_const s⟩
  refine ⟨d, ?_⟩
  have q1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (Metric.closedBall_mem_nhds d (half_pos hδ))
  have q2 := (hasDerivAt_iff_tendsto_slope.1 ht).eventually (Metric.closedBall_mem_nhds t' one_pos)
  have q3 := (hasDerivAt_iff_tendsto_slope.1 hε).eventually (Metric.closedBall_mem_nhds ε' one_pos)
  have q4 := (ht.continuousAt.eventually (lt_mem_nhds (half_lt_self t0))).filter_mono (nhdsWithin_le_nhds (s := {τ}ᶜ))
  have q5 := (hε.continuousAt.eventually (lt_mem_nhds e0)).filter_mono (nhdsWithin_le_nhds (s := {τ}ᶜ))
  filter_upwards [q1, q2, q3, q4, q5, self_mem_nhdsWithin] with r r1 r2 r3 r4 r5 r6
  have hne : 0 < |r - τ| := abs_pos.2 (sub_ne_zero.2 r6)
  have hne' : r - τ ≠ 0 := sub_ne_zero.2 r6
  have lip : ∀ {f : ℝ → ℝ} {f' : ℝ}, slope f τ r ∈ Metric.closedBall f' 1 → |f r - f τ| ≤ (|f'| + 1) * |r - τ| := fun {f f'} h => by
    rw [Metric.mem_closedBall, Real.dist_eq, slope_def_field] at h
    have h1 : |(f r - f τ) / (r - τ)| ≤ |f'| + 1 := by
      have := abs_sub_abs_le_abs_sub ((f r - f τ) / (r - τ)) f'; linarith
    rwa [abs_div, div_le_iff₀ hne] at h1
  have l1 := lip r2
  have l2 := lip r3
  have h1 := hL s hs0 (t r) r4.le (ε r) r5.le (ε τ) e0.le
  have h2 : |t r - t τ| + |ε r - ε τ| ≤ M * |r - τ| := by rw [hM]; linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [Real.dist_eq] at r1
  set f := fun r => enZ T n (ε r) (t r) with hf
  set g := fun r => (circleZ T (ε r) (t r) (n + 1) - circleZ T (ε r) (t r + s) (n + 1)) / s with hg
  have h4 : |slope f τ r - slope g τ r| ≤ δ / 2 := by
    have e : slope f τ r - slope g τ r = ((circleZ T (ε r) (t r + s) (n + 1) - circleZ T (ε r) (t r) (n + 1) + s * enZ T n (ε r) (t r)) -
        (circleZ T (ε τ) (t τ + s) (n + 1) - circleZ T (ε τ) (t τ) (n + 1) + s * enZ T n (ε τ) (t τ))) / (s * (r - τ)) := by
      rw [slope_def_field, slope_def_field]; simp only [hf, hg]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos hs0, div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    calc _ = s * (L * M) * (s * |r - τ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsL (by positivity)
  have h5 := abs_sub_le (slope f τ r) (slope g τ r) d
  linarith

/-- **The thermal heat is differentiable along every differentiable path** of inverse temperatures `t > 0` and couplings `ε > 0`. -/
theorem thermQ_path_differentiable {t ε : ℝ → ℝ} {t' ε' τ : ℝ} (ht : HasDerivAt t t' τ) (hε : HasDerivAt ε ε' τ) (t0 : 0 < t τ) (e0 : 0 < ε τ) :
    ∃ Q', HasDerivAt (fun r => thermQ T n (ε r) (t r)) Q' τ := by
  obtain ⟨d, hd⟩ := enZ_path_differentiable T (n := n) ht hε t0 e0
  have p1 := hasDerivAt_circleZ_path T (n := n) ht hε t0 e0
  have d2 : HasDerivAt (fun s => lamN T (n + 1) 0 (ε s)) (meanV (vac T (n + 1) e0.le) * ε') τ :=
    ((hasDerivWithinAt_lowest T n e0.le).hasDerivAt (Ici_mem_nhds e0)).comp τ hε
  refine ⟨_, ((hd.div p1 (circleZ_pos T (n + 1) e0.le t0).ne').sub d2).congr_of_eventuallyEq ?_⟩
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds t0), hε.continuousAt.eventually (lt_mem_nhds e0)] with r r1 r2
  show _ = enZ T n (ε r) (t r) / circleZ T (ε r) (t r) (n + 1) - lamN T (n + 1) 0 (ε r)
  rw [enZ, mul_div_cancel_left₀ _ (circleZ_pos T (n + 1) (le_of_lt r2) r1).ne', add_sub_cancel_right]

/-! ## 4. The first law -/

/-- **`dQ = T dS + work` for the thermal states of the lattice, with nothing assumed**: along every differentiable path of `t > 0`, `ε > 0` the thermal heat and entropy are differentiable,
and `Q' = S'/t + (⟨V⟩ − ⟨V⟩_lowest) ε'`. -/
theorem thermal_first_law' {t ε : ℝ → ℝ} {t' ε' τ : ℝ} (ht : HasDerivAt t t' τ) (hε : HasDerivAt ε ε' τ) (t0 : 0 < t τ) (e0 : 0 < ε τ) :
    ∃ Q' S' : ℝ, HasDerivAt (fun r => thermQ T n (ε r) (t r)) Q' τ ∧ HasDerivAt (fun r => thermS T n (ε r) (t r)) S' τ ∧
      Q' = 1 / t τ * S' + (thermV T n (ε τ) (t τ) - meanV (vac T (n + 1) e0.le)) * ε' := by
  obtain ⟨Q', hQ⟩ := thermQ_path_differentiable T (n := n) ht hε t0 e0
  refine ⟨Q', t τ * (Q' - (thermV T n (ε τ) (t τ) - meanV (vac T (n + 1) e0.le)) * ε'), hQ, ?_, by field_simp; ring⟩
  refine ((thermal_first_law T (n := n) ht hε t0 e0).2 _).2 (hQ.congr_deriv ?_)
  field_simp; ring

/-- **The first law of the thermal states of the Gowdy lattice, with nothing assumed**: `ρ = ħZ(n+1)/2L`, `ε(τ) = e^{−2τ}/(ħZ)²`, any differentiable temperature `Θ(τ) > 0`:
`d(ρQ)/dτ = Θ dS/dτ − 2ρε(⟨V⟩ − ⟨V⟩_lowest)`. -/
theorem gowdy_thermal_first_law' {ħ Z L : ℝ} (hZ : 0 < ħ * Z) (hL : 0 < L) {Θ : ℝ → ℝ} {Θ' τ : ℝ} (hΘ : HasDerivAt Θ Θ' τ) (h0 : 0 < Θ τ) :
    let ρ := ħ * Z * ((n : ℝ) + 1) / (2 * L)
    let ε := fun s : ℝ => Real.exp (-2 * s) / (ħ * Z) ^ 2
    ∀ he : 0 ≤ ε τ, ∃ Q' S' : ℝ, HasDerivAt (fun r => ρ * thermQ T n (ε r) (ρ / Θ r)) Q' τ ∧ HasDerivAt (fun r => thermS T n (ε r) (ρ / Θ r)) S' τ ∧
      Q' = Θ τ * S' - 2 * (ρ * ε τ * (thermV T n (ε τ) (ρ / Θ τ) - meanV (vac T (n + 1) he))) := by
  intro ρ ε he
  have hρ : 0 < ρ := by positivity
  have e0 : 0 < ε τ := by positivity
  have hε : HasDerivAt ε (-2 * ε τ) τ := ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp only [ε, id]; ring)
  have ht : HasDerivAt (fun r => ρ / Θ r) (-(ρ * Θ') / Θ τ ^ 2) τ := ((hasDerivAt_const τ ρ).div hΘ h0.ne').congr_deriv (by ring)
  obtain ⟨Q', S', h1, h2, h3⟩ := thermal_first_law' T (n := n) ht hε (div_pos hρ h0) e0
  exact ⟨_, S', (gowdy_thermal_first_law T (n := n) hZ hL hΘ h0 he S').1 h2, h2, rfl⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.remainder_lipschitz
#print axioms RH.GravityLaw.RootIILimit.thermQ_path_differentiable
#print axioms RH.GravityLaw.RootIILimit.thermal_first_law'
#print axioms RH.GravityLaw.RootIILimit.gowdy_thermal_first_law'
