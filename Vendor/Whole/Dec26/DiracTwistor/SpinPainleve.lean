import Vendor.Whole.Dec26.DiracTwistor.SpinValue

/-!
# The electron's constant around a spinning hole solves Painlevé's third equation

Tom, 2026-12-26: "work on how the values change with the spin".

`spinValue_law` is an equation of first order for the value `ℓ` in `α = aω` and `β = aμ`. It has its own curves. With `α + β = c z w`, `α − β = c z / w` (`curvePt`), a curve is `w(z)` with `z w' = −2 ℓ w`.

* **`painleve_three`**: along such a curve `w'' = w'²/w − w'/z − 2kc (w² − 1)/z + c² (w³ − 1/w)`: Painlevé's third equation, with the four constants `−2kc, 2kc, c², −c²`.
* **`curve_exists`**: through every point of the range with `|aμ| < aω` there is such a curve.
* **`spinValue_painleve`**: so near every such point the value of the electron's constant is `−z w'/(2w)` for a solution `w` of Painlevé's third equation.

**What it teaches.** The electron's value without spin is a whole number, on two lines it is a square root, and in between it follows one of the six equations that Painlevé found, whose general solutions are functions of their
own kind. The angular momentum `k` is the constant in that equation. The rest mass and the energy are its variables, `c² z² = (aω)² − (aμ)²`: the hole's spin squared times the electron's momentum squared far away.

**Triviality check.** The equation is proved from `spinValue_law`, and the curves exist by the theorem on ordinary differential equations, so the statement is about something. The reduction is known (Batic, Schmid and Winklmeier,
arXiv:math-ph/0402047); new here is the proof in Lean, from the angular equation of the curved metric to the Painlevé equation.

What is not here: which solution of Painlevé's equation it is, by its behaviour at `z = 0`, and that it is not one of the classical ones. Larger spins are in `GlobalPainleve.lean`, the bound electron, `|aω| < |aμ|`, in `BoundPainleve.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

/-- The point `(aω, aμ)` with `aω + aμ = c z w` and `aω − aμ = c z / w`. -/
def curvePt (c z w : ℝ) : ℝ × ℝ := (c * z * (w + w⁻¹) / 2, c * z * (w - w⁻¹) / 2)

/-- `(aω)² − (aμ)² = c² z²`. -/
theorem curvePt_sq (c z : ℝ) {w : ℝ} (hw : w ≠ 0) : (curvePt c z w).1 ^ 2 - (curvePt c z w).2 ^ 2 = c ^ 2 * z ^ 2 := by
  simp only [curvePt]; field_simp; ring

/-- Every point with `|aμ| < aω` is of this form, with `z = 1`. -/
theorem exists_curvePt {p : ℝ × ℝ} (h : |p.2| < p.1) : ∃ c w : ℝ, 0 < c ∧ 0 < w ∧ curvePt c 1 w = p := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have x0 : 0 < p.1 + p.2 := by linarith
  have y0 : 0 < p.1 - p.2 := by linarith
  have sx := Real.sq_sqrt x0.le
  have sy := Real.sq_sqrt y0.le
  have px := Real.sqrt_pos.2 x0
  have py := Real.sqrt_pos.2 y0
  refine ⟨√(p.1 + p.2) * √(p.1 - p.2), √(p.1 + p.2) / √(p.1 - p.2), by positivity, by positivity, Prod.ext ?_ ?_⟩
  · simp only [curvePt]; field_simp; linarith
  · simp only [curvePt]; field_simp; linarith

variable {k ν c : ℝ} {m n : ℕ} {σ : ℝ}

/-- The slope of the curve. -/
def curveSlope (k ν c z w : ℝ) : ℝ := -2 * spinValue k ν (curvePt c z w) * w / z

/-- **Painlevé's third equation.** -/
theorem painleve_three (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {w : ℝ → ℝ} {z : ℝ} (hz : 0 < z) (hw : 0 < w z) (hp : ‖curvePt c z (w z)‖ < 1 / 2)
    (h : ∀ᶠ s in 𝓝 z, HasDerivAt w (curveSlope k ν c s (w s)) s) :
    HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 - 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  have hw' := h.self_of_nhds
  have e : deriv w =ᶠ[𝓝 z] fun s => curveSlope k ν c s (w s) := h.mono fun s hs => hs.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  rw [hw'.deriv]
  have law := spinValue_law hk hσ hν hp
  obtain ⟨x, y, d, _⟩ := spinValue_deriv hk hσ hν hp
  have fx : fderiv ℝ (spinValue k ν) (curvePt c z (w z)) (1, 0) = -y := by rw [d.fderiv]; simp
  have fy : fderiv ℝ (spinValue k ν) (curvePt c z (w z)) (0, 1) = -x := by rw [d.fderiv]; simp
  rw [fx, fy] at law
  set l := spinValue k ν (curvePt c z (w z)) with hl
  set w₁ := curveSlope k ν c z (w z) with hw1
  have hw1' : w₁ = -2 * l * w z / z := rfl
  have hinv := hw'.fun_inv hw.ne'
  have d1 : HasDerivAt (fun s => curvePt c s (w s)) ((c * (w z + (w z)⁻¹) + c * z * (w₁ + -w₁ / w z ^ 2)) / 2, (c * (w z - (w z)⁻¹) + c * z * (w₁ - -w₁ / w z ^ 2)) / 2) z := by
    have a := (hasDerivAt_id' z).const_mul c
    rw [mul_one] at a
    exact ((a.fun_mul (hw'.fun_add hinv)).div_const 2).prodMk ((a.fun_mul (hw'.fun_sub hinv)).div_const 2)
  have d2 := d.comp_hasDerivAt z d1
  have d3 := ((d2.const_mul (-2)).fun_mul hw').fun_div (hasDerivAt_id' z) hz.ne'
  refine d3.congr_deriv ?_
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [curvePt] at law
  rw [show (spinValue k ν ∘ fun s => curvePt c s (w s)) z = l from rfl, hw1']
  generalize w z = W at *
  have hW := hw.ne'
  have hz0 := hz.ne'
  -- the law without fractions
  have law2 : -2 * l * c * z * (W ^ 2 + 1) * W * x - 2 * l * c * z * (W ^ 2 - 1) * W * y + c * z * (W ^ 2 + 1) * W * y + c * z * (W ^ 2 - 1) * W * x + 2 * k * c * z * (W ^ 2 - 1) * W - c ^ 2 * z ^ 2 * (W ^ 4 - 1) = 0 := by
    have h2 := congrArg (fun t => t * (2 * W ^ 2)) law
    simp only [zero_mul] at h2
    rw [← h2]
    field_simp
    ring
  rw [← sub_eq_zero, ← zero_div (W * z ^ 2), ← law2]
  field_simp
  ring

/-- An equation `w' = F(z, w)` on an open set of the plane, with `F` continuous and its derivative in `w` bounded by a continuous function, has a solution through every point. -/
theorem exists_local_curve {F : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (oΩ : IsOpen Ω) (cF : ContinuousOn (fun x : ℝ × ℝ => F x.1 x.2) Ω) (cG : ContinuousOn G Ω)
    (dw : ∀ x ∈ Ω, ∃ D : ℝ, HasDerivAt (F x.1) D x.2 ∧ ‖D‖ ≤ G x) {z₀ w₀ : ℝ} (h0 : (z₀, w₀) ∈ Ω) : ∃ w : ℝ → ℝ, w z₀ = w₀ ∧ ∀ᶠ z in 𝓝 z₀, (z, w z) ∈ Ω ∧ HasDerivAt w (F z (w z)) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oΩ (z₀, w₀) h0
  obtain ⟨e, he0, he⟩ : ∃ e > 0, e < ε := ⟨ε / 2, by positivity, by linarith⟩
  let K : Set (ℝ × ℝ) := Icc (z₀ - e) (z₀ + e) ×ˢ Metric.closedBall w₀ e
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall w₀ e)
  have hKΩ : K ⊆ Ω := fun x hx => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, lt_of_le_of_lt (Metric.mem_closedBall.1 hx.2) he⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1.1, hx.1.2])
  have hmid : (z₀, w₀) ∈ K := ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self he0.le⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (cF.mono hKΩ)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (cG.mono hKΩ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hmid)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hmid)
  obtain ⟨δ, hδ, hδe, hδM⟩ : ∃ δ > 0, δ ≤ e ∧ M * δ ≤ e := by
    refine ⟨min e (e / (M + 1)), lt_min he0 (by positivity), min_le_left _ _, ?_⟩
    calc M * min e (e / (M + 1)) ≤ (M + 1) * (e / (M + 1)) := mul_le_mul (by linarith) (min_le_right _ _) (le_min he0.le (by positivity)) (by linarith)
      _ = e := by field_simp
  have sub : ∀ t ∈ Icc (z₀ - δ) (z₀ + δ), t ∈ Icc (z₀ - e) (z₀ + e) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hPL : IsPicardLindelof F (⟨z₀, by linarith, by linarith⟩ : Icc (z₀ - δ) (z₀ + δ)) w₀ ⟨e, he0.le⟩ 0 ⟨M, hM0⟩ ⟨L, hL0⟩ := by
    refine ⟨fun t ht => ?_, fun x hx => ?_, fun t ht x hx => hM (t, x) ⟨sub t ht, hx⟩, ?_⟩
    · choose! D hD using fun (x : ℝ) (hx : x ∈ Metric.closedBall w₀ e) => dw (t, x) (hKΩ ⟨sub t ht, hx⟩)
      exact (convex_closedBall w₀ e).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := D) (fun x hx => (hD x hx).1.hasDerivWithinAt)
        fun x hx => (hD x hx).2.trans ((le_abs_self _).trans (hL (t, x) ⟨sub t ht, hx⟩))
    · exact cF.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => hKΩ ⟨sub t ht, hx⟩
    · show M * max (z₀ + δ - z₀) (z₀ - (z₀ - δ)) ≤ e - 0
      rw [add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero]
      exact hδM
  obtain ⟨w, hw0, hw'⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hw0 : w z₀ = w₀ := hw0
  have hin : Ioo (z₀ - δ) (z₀ + δ) ∈ 𝓝 z₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hd : ∀ t ∈ Ioo (z₀ - δ) (z₀ + δ), HasDerivAt w (F t (w t)) t := fun t ht => (hw' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hc : ContinuousAt (fun t => (t, w t)) z₀ := continuousAt_id.prodMk (hd z₀ ⟨by linarith, by linarith⟩).continuousAt
  have hΩ : ∀ᶠ t in 𝓝 z₀, (t, w t) ∈ Ω := hc.eventually (oΩ.mem_nhds (by show (z₀, w z₀) ∈ Ω; rw [hw0]; exact h0))
  refine ⟨w, hw0, ?_⟩
  filter_upwards [hin, hΩ] with t ht h2
  exact ⟨h2, hd t ht⟩

/-- The bound for the derivative of `curveSlope` in `w`. -/
def slopeBound (k ν c : ℝ) (x : ℝ × ℝ) : ℝ := 2 * (|c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2| + |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) * x.2 / x.1 + 2 * |spinValue k ν (curvePt c x.1 x.2)| / x.1

theorem curveSlope_deriv (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {x : ℝ × ℝ} (x1 : 0 < x.1) (x2 : 0 < x.2) (hp : ‖curvePt c x.1 x.2‖ < 1 / 2) :
    ∃ D : ℝ, HasDerivAt (curveSlope k ν c x.1) D x.2 ∧ ‖D‖ ≤ slopeBound k ν c x := by
  obtain ⟨X, Y, d, _, _, _, _, _, bX, bY⟩ := spinValue_deriv hk hσ hν hp
  have i := (hasDerivAt_id' x.2).fun_inv x2.ne'
  have dP : HasDerivAt (fun w => curvePt c x.1 w) (c * x.1 * (1 + -1 / x.2 ^ 2) / 2, c * x.1 * (1 - -1 / x.2 ^ 2) / 2) x.2 :=
    ((((hasDerivAt_id' x.2).fun_add i).const_mul (c * x.1)).div_const 2).prodMk ((((hasDerivAt_id' x.2).fun_sub i).const_mul (c * x.1)).div_const 2)
  have dV := d.comp_hasDerivAt x.2 dP
  refine ⟨_, ((dV.const_mul (-2)).fun_mul (hasDerivAt_id' x.2)).div_const x.1, ?_⟩
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [show (spinValue k ν ∘ fun w => curvePt c x.1 w) x.2 = spinValue k ν (curvePt c x.1 x.2) from rfl]
  have r1 : c * x.1 * (1 + -1 / x.2 ^ 2) / 2 = c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  have r2 : c * x.1 * (1 - -1 / x.2 ^ 2) / 2 = c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  rw [r1, r2, slopeBound]
  generalize c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 = a
  generalize c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 = b
  generalize spinValue k ν (curvePt c x.1 x.2) = v
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos x1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ x1.le
  have b1 : |Y * a| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) bY
  have b2 : |X * b| ≤ |b| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) bX
  have b3 : |Y * a + X * b| ≤ |a| + |b| := (abs_add_le _ _).trans (add_le_add b1 b2)
  calc |-2 * -(Y * a + X * b) * x.2 + -2 * v * 1| = |2 * (Y * a + X * b) * x.2 + -(2 * v)| := by congr 1; ring
    _ ≤ |2 * (Y * a + X * b) * x.2| + |-(2 * v)| := abs_add_le _ _
    _ = 2 * |Y * a + X * b| * x.2 + 2 * |v| := by rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos x2]
    _ ≤ _ := by gcongr

/-- **Through every point there is a curve.** -/
theorem curve_exists (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {z₀ w₀ : ℝ} (hz : 0 < z₀) (hw : 0 < w₀) (hp : ‖curvePt c z₀ w₀‖ < 1 / 2) :
    ∃ w : ℝ → ℝ, w z₀ = w₀ ∧ ∀ᶠ z in 𝓝 z₀, 0 < z ∧ 0 < w z ∧ ‖curvePt c z (w z)‖ < 1 / 2 ∧ HasDerivAt w (curveSlope k ν c z (w z)) z := by
  let Q : Set (ℝ × ℝ) := {x | 0 < x.1} ∩ {x | 0 < x.2}
  have oQ : IsOpen Q := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have cinv : ContinuousOn (fun x : ℝ × ℝ => x.2⁻¹) Q := continuousOn_snd.inv₀ fun x hx => hx.2.ne'
  have cP : ContinuousOn (fun x : ℝ × ℝ => curvePt c x.1 x.2) Q :=
    (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.add cinv)).div_const 2).prodMk (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.sub cinv)).div_const 2)
  let Ω : Set (ℝ × ℝ) := Q ∩ {x | ‖curvePt c x.1 x.2‖ < 1 / 2}
  have oΩ : IsOpen Ω := cP.norm.isOpen_inter_preimage oQ isOpen_Iio
  have cV : ContinuousOn (spinValue k ν) {p : ℝ × ℝ | ‖p‖ < 1 / 2} := fun p hp => by
    obtain ⟨x, y, d, _⟩ := spinValue_deriv hk hσ hν hp
    exact d.continuousAt.continuousWithinAt
  have cV' : ContinuousOn (fun x : ℝ × ℝ => spinValue k ν (curvePt c x.1 x.2)) Ω := cV.comp (cP.mono inter_subset_left) fun x hx => hx.2
  have n1 : ∀ x ∈ Ω, x.1 ≠ 0 := fun x hx => hx.1.1.ne'
  have cF : ContinuousOn (fun x : ℝ × ℝ => curveSlope k ν c x.1 x.2) Ω := ((continuousOn_const.mul cV').mul continuousOn_snd).div continuousOn_fst n1
  have cinv' : ContinuousOn (fun x : ℝ × ℝ => (x.2 ^ 2)⁻¹) Ω := (continuousOn_snd.pow 2).inv₀ fun x hx => pow_ne_zero 2 hx.1.2.ne'
  have a1 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2|) Ω := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.sub cinv')).div_const 2).abs
  have a2 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) Ω := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.add cinv')).div_const 2).abs
  have cG : ContinuousOn (slopeBound k ν c) Ω := (((continuousOn_const.mul (a1.add a2)).mul continuousOn_snd).div continuousOn_fst n1).add ((continuousOn_const.mul cV'.abs).div continuousOn_fst n1)
  obtain ⟨w, h0, h⟩ := exists_local_curve oΩ cF cG (fun x hx => curveSlope_deriv hk hσ hν hx.1.1 hx.1.2 hx.2) (z₀ := z₀) (w₀ := w₀) ⟨⟨hz, hw⟩, hp⟩
  exact ⟨w, h0, h.mono fun z hz => ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩⟩

/-- **The values of the electron's constant solve Painlevé's third equation**: near every point of the range with `|aμ| < aω`, along a curve through it, the value is `−z w'/(2w)` for a solution `w` of Painlevé's third equation. -/
theorem spinValue_painleve (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {p : ℝ × ℝ} (hp : ‖p‖ < 1 / 2) (hc : |p.2| < p.1) :
    ∃ (c : ℝ) (w : ℝ → ℝ), 0 < c ∧ curvePt c 1 (w 1) = p ∧ ∀ᶠ z in 𝓝 1, 0 < z ∧ 0 < w z ∧ ‖curvePt c z (w z)‖ < 1 / 2 ∧ spinValue k ν (curvePt c z (w z)) = -(z * deriv w z) / (2 * w z) ∧
      HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 - 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  obtain ⟨c, w₀, hc0, hw0, rfl⟩ := exists_curvePt hc
  obtain ⟨w, h1, h2⟩ := curve_exists hk hσ hν one_pos hw0 hp
  refine ⟨c, w, hc0, by rw [h1], ?_⟩
  filter_upwards [h2, h2.eventually_nhds] with z hz hz'
  obtain ⟨z0, w0, hb, d⟩ := hz
  refine ⟨z0, w0, hb, ?_, painleve_three hk hσ hν z0 w0 hb (hz'.mono fun s hs => hs.2.2.2)⟩
  rw [d.deriv, curveSlope]
  field_simp

end RH.DiracTwistor
