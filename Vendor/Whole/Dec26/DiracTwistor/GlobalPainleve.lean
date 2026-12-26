import Vendor.Whole.Dec26.DiracTwistor.GlobalValue

/-!
# Painlevé's third equation at every spin

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

The reduction of `SpinPainleve.lean`, now for `allValue k j`, which is there for every spin: the law holds everywhere (`allValue_law`), so its curves do not stop at the edge of the range where the bands are apart.

* **`painleve_everywhere`**: along a curve of the law `w'' = w'²/w − w'/z − 2kc (w² − 1)/z + c² (w³ − 1/w)`.
* `curve_everywhere`: there is a curve through every point with `|aμ| < aω`.
* **`allValue_painleve`**: near every such point the value with the name `j` is `−z w'/(2w)`, `w` a solution of Painlevé's third equation.

The reduction is known: Batic, Schmid and Winklmeier, arXiv:math-ph/0402047.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

variable {k c : ℝ} {m : ℕ}

/-- The slope of the curve. -/
def bigSlope (k : ℝ) (j : ℤ) (c z w : ℝ) : ℝ := -2 * allValue k j (curvePt c z w) * w / z

/-- **Painlevé's third equation**, along a curve of the law, at every spin. -/
theorem painleve_everywhere (hk : |k| = m + 1 / 2) (j : ℤ) {w : ℝ → ℝ} {z : ℝ} (hz : 0 < z) (hw : 0 < w z)
    (h : ∀ᶠ s in 𝓝 z, HasDerivAt w (bigSlope k j c s (w s)) s) :
    HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 - 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  have hw' := h.self_of_nhds
  have e : deriv w =ᶠ[𝓝 z] fun s => bigSlope k j c s (w s) := h.mono fun s hs => hs.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  rw [hw'.deriv]
  have law := allValue_law hk j (curvePt c z (w z))
  obtain ⟨x, y, d, _⟩ := allValue_deriv hk j (curvePt c z (w z))
  have fx : fderiv ℝ (allValue k j) (curvePt c z (w z)) (1, 0) = -y := by rw [d.fderiv]; simp
  have fy : fderiv ℝ (allValue k j) (curvePt c z (w z)) (0, 1) = -x := by rw [d.fderiv]; simp
  rw [fx, fy] at law
  set l := allValue k j (curvePt c z (w z)) with hl
  set w₁ := bigSlope k j c z (w z) with hw1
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
  rw [show (allValue k j ∘ fun s => curvePt c s (w s)) z = l from rfl, hw1']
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

/-- The bound for the derivative of `bigSlope` in `w`. -/
def bigBound (k : ℝ) (j : ℤ) (c : ℝ) (x : ℝ × ℝ) : ℝ := 2 * (|c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2| + |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) * x.2 / x.1 + 2 * |allValue k j (curvePt c x.1 x.2)| / x.1

theorem bigSlope_deriv (hk : |k| = m + 1 / 2) (j : ℤ) {x : ℝ × ℝ} (x1 : 0 < x.1) (x2 : 0 < x.2) :
    ∃ D : ℝ, HasDerivAt (bigSlope k j c x.1) D x.2 ∧ ‖D‖ ≤ bigBound k j c x := by
  obtain ⟨X, Y, d, _, _, _, _, _, bX, bY⟩ := allValue_deriv hk j (curvePt c x.1 x.2)
  have i := (hasDerivAt_id' x.2).fun_inv x2.ne'
  have dP : HasDerivAt (fun w => curvePt c x.1 w) (c * x.1 * (1 + -1 / x.2 ^ 2) / 2, c * x.1 * (1 - -1 / x.2 ^ 2) / 2) x.2 :=
    ((((hasDerivAt_id' x.2).fun_add i).const_mul (c * x.1)).div_const 2).prodMk ((((hasDerivAt_id' x.2).fun_sub i).const_mul (c * x.1)).div_const 2)
  have dV := d.comp_hasDerivAt x.2 dP
  refine ⟨_, ((dV.const_mul (-2)).fun_mul (hasDerivAt_id' x.2)).div_const x.1, ?_⟩
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [show (allValue k j ∘ fun w => curvePt c x.1 w) x.2 = allValue k j (curvePt c x.1 x.2) from rfl]
  have r1 : c * x.1 * (1 + -1 / x.2 ^ 2) / 2 = c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  have r2 : c * x.1 * (1 - -1 / x.2 ^ 2) / 2 = c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  rw [r1, r2, bigBound]
  generalize c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 = a
  generalize c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 = b
  generalize allValue k j (curvePt c x.1 x.2) = v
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
theorem curve_everywhere (hk : |k| = m + 1 / 2) (j : ℤ) {z₀ w₀ : ℝ} (hz : 0 < z₀) (hw : 0 < w₀) :
    ∃ w : ℝ → ℝ, w z₀ = w₀ ∧ ∀ᶠ z in 𝓝 z₀, 0 < z ∧ 0 < w z ∧ HasDerivAt w (bigSlope k j c z (w z)) z := by
  let Q : Set (ℝ × ℝ) := {x | 0 < x.1} ∩ {x | 0 < x.2}
  have oQ : IsOpen Q := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have cinv : ContinuousOn (fun x : ℝ × ℝ => x.2⁻¹) Q := continuousOn_snd.inv₀ fun x hx => hx.2.ne'
  have cP : ContinuousOn (fun x : ℝ × ℝ => curvePt c x.1 x.2) Q :=
    (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.add cinv)).div_const 2).prodMk (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.sub cinv)).div_const 2)
  have cV : Continuous (allValue k j) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact allValue_lipschitz k j p p'
  have cV' : ContinuousOn (fun x : ℝ × ℝ => allValue k j (curvePt c x.1 x.2)) Q := cV.comp_continuousOn cP
  have n1 : ∀ x ∈ Q, x.1 ≠ 0 := fun x hx => hx.1.ne'
  have cF : ContinuousOn (fun x : ℝ × ℝ => bigSlope k j c x.1 x.2) Q := ((continuousOn_const.mul cV').mul continuousOn_snd).div continuousOn_fst n1
  have cinv' : ContinuousOn (fun x : ℝ × ℝ => (x.2 ^ 2)⁻¹) Q := (continuousOn_snd.pow 2).inv₀ fun x hx => pow_ne_zero 2 hx.2.ne'
  have a1 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2|) Q := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.sub cinv')).div_const 2).abs
  have a2 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) Q := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.add cinv')).div_const 2).abs
  have cG : ContinuousOn (bigBound k j c) Q := (((continuousOn_const.mul (a1.add a2)).mul continuousOn_snd).div continuousOn_fst n1).add ((continuousOn_const.mul cV'.abs).div continuousOn_fst n1)
  obtain ⟨w, h0, h⟩ := exists_local_curve oQ cF cG (fun x hx => bigSlope_deriv hk j hx.1 hx.2) (z₀ := z₀) (w₀ := w₀) ⟨hz, hw⟩
  exact ⟨w, h0, h.mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩⟩

/-- **The values of the electron's constant solve Painlevé's third equation**: near every point with `|aμ| < aω`, however large, along a curve through it, the value is `−z w'/(2w)` for a solution `w` of Painlevé's third equation. -/
theorem allValue_painleve (hk : |k| = m + 1 / 2) (j : ℤ) {p : ℝ × ℝ} (hc : |p.2| < p.1) :
    ∃ (c : ℝ) (w : ℝ → ℝ), 0 < c ∧ curvePt c 1 (w 1) = p ∧ ∀ᶠ z in 𝓝 1, 0 < z ∧ 0 < w z ∧ allValue k j (curvePt c z (w z)) = -(z * deriv w z) / (2 * w z) ∧
      HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 - 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  obtain ⟨c, w₀, hc0, hw0, rfl⟩ := exists_curvePt hc
  obtain ⟨w, h1, h2⟩ := curve_everywhere hk j one_pos hw0
  refine ⟨c, w, hc0, by rw [h1], ?_⟩
  filter_upwards [h2, h2.eventually_nhds] with z hz hz'
  obtain ⟨z0, w0, d⟩ := hz
  refine ⟨z0, w0, ?_, painleve_everywhere hk j z0 w0 (hz'.mono fun s hs => hs.2.2)⟩
  rw [d.deriv, bigSlope]
  field_simp

end RH.DiracTwistor
