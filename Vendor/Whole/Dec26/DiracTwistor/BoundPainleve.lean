import Vendor.Whole.Dec26.DiracTwistor.GlobalFlip
import Vendor.Whole.Dec26.DiracTwistor.GlobalPainleve

/-!
# Painlevé's third equation for the bound electron

Tom, 2026-12-26: "the bound electron, where aω is below |aμ|".

An electron with `ω < μ` cannot get away from the hole. In the plane of `aω` and `aμ` it is the region `|aω| < |aμ|`, where `(aω)² − (aμ)²` is negative: the "time" `z` of `GlobalPainleve.lean` would be imaginary. With `aμ + aω = c z w`,
`aμ − aω = c z/w` (`boundPt`) it is real again.

* **`painleve_bound`**: along a curve of the law `w'' = w'²/w − w'/z − 2kc (w² + 1)/z + c² (w³ − 1/w)`: Painlevé's third equation with the constants `−2kc, −2kc, c², −c²`. For the free electron the first two were `−2kc, 2kc`.
* `bound_curve`: there is a curve through every point with `|aω| < aμ`.
* **`bound_painleve`**: near every point with `|aω| < |aμ|`, for either sign of the mass, the value with the name `j` is `∓ z w'/(2w)`, `w` a solution.

**What it teaches.** Free and bound are the same equation with one sign different, the sign of the constant term beside the angular momentum. What is imaginary in the wave far from the hole, the momentum `√(ω² − μ²)`, does not make
anything imaginary here: the electron's constant has a derivative also at `ω = μ` (`allValue_deriv`), and the change of sign is only in the variables. `GlobalPainleve.lean` has `|aμ| < aω`; a negative energy is the same with the axis turned over (`allValue_turn`). What is left are the
two lines `aω = ±aμ`, where the values are exact (`allValue_line`, `allValue_line_zero`, `allValue_flip`).

**Triviality check.** `|c² z²| = (aμ)² − (aω)²` (`boundPt_sq`): the squared spin times the squared rate at which the bound wave dies away. The curves exist, by the theorem on ordinary differential equations. The equation for real `ω > μ` is
known (Batic, Schmid and Winklmeier, arXiv:math-ph/0402047).

Around a hole with a horizon no electron stays at any energy, it falls in (`HorizonBound.lean`); around a charge with no horizon it does, and `z` is then `α` (`ChargedElectron.lean`).

What is not here: which solution of Painlevé's equation it is.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

variable {k c : ℝ} {m : ℕ}

/-- The point `(aω, aμ)` with `aμ + aω = c z w` and `aμ − aω = c z / w`. -/
def boundPt (c z w : ℝ) : ℝ × ℝ := (c * z * (w - w⁻¹) / 2, c * z * (w + w⁻¹) / 2)

/-- `(aμ)² − (aω)² = c² z²`. -/
theorem boundPt_sq (c z : ℝ) {w : ℝ} (hw : w ≠ 0) : (boundPt c z w).2 ^ 2 - (boundPt c z w).1 ^ 2 = c ^ 2 * z ^ 2 := by
  simp only [boundPt]; field_simp; ring

/-- Every point with `|aω| < aμ` is of this form, with `z = 1`. -/
theorem exists_boundPt {p : ℝ × ℝ} (h : |p.1| < p.2) : ∃ c w : ℝ, 0 < c ∧ 0 < w ∧ boundPt c 1 w = p := by
  obtain ⟨c, w, hc, hw, e⟩ := exists_curvePt (p := (p.2, p.1)) h
  exact ⟨c, w, hc, hw, Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩

/-- The slope of the curve. -/
def boundSlope (k : ℝ) (j : ℤ) (c z w : ℝ) : ℝ := -2 * allValue k j (boundPt c z w) * w / z

/-- **Painlevé's third equation for the bound electron**: one sign is different, `w² + 1` for `w² − 1`. -/
theorem painleve_bound (hk : |k| = m + 1 / 2) (j : ℤ) {w : ℝ → ℝ} {z : ℝ} (hz : 0 < z) (hw : 0 < w z)
    (h : ∀ᶠ s in 𝓝 z, HasDerivAt w (boundSlope k j c s (w s)) s) :
    HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 + 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  have hw' := h.self_of_nhds
  have e : deriv w =ᶠ[𝓝 z] fun s => boundSlope k j c s (w s) := h.mono fun s hs => hs.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  rw [hw'.deriv]
  have law := allValue_law hk j (boundPt c z (w z))
  obtain ⟨x, y, d, _⟩ := allValue_deriv hk j (boundPt c z (w z))
  have fx : fderiv ℝ (allValue k j) (boundPt c z (w z)) (1, 0) = -y := by rw [d.fderiv]; simp
  have fy : fderiv ℝ (allValue k j) (boundPt c z (w z)) (0, 1) = -x := by rw [d.fderiv]; simp
  rw [fx, fy] at law
  set l := allValue k j (boundPt c z (w z)) with hl
  set w₁ := boundSlope k j c z (w z) with hw1
  have hw1' : w₁ = -2 * l * w z / z := rfl
  have hinv := hw'.fun_inv hw.ne'
  have d1 : HasDerivAt (fun s => boundPt c s (w s)) ((c * (w z - (w z)⁻¹) + c * z * (w₁ - -w₁ / w z ^ 2)) / 2, (c * (w z + (w z)⁻¹) + c * z * (w₁ + -w₁ / w z ^ 2)) / 2) z := by
    have a := (hasDerivAt_id' z).const_mul c
    rw [mul_one] at a
    exact ((a.fun_mul (hw'.fun_sub hinv)).div_const 2).prodMk ((a.fun_mul (hw'.fun_add hinv)).div_const 2)
  have d2 := d.comp_hasDerivAt z d1
  have d3 := ((d2.const_mul (-2)).fun_mul hw').fun_div (hasDerivAt_id' z) hz.ne'
  refine d3.congr_deriv ?_
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [boundPt] at law
  rw [show (allValue k j ∘ fun s => boundPt c s (w s)) z = l from rfl, hw1']
  generalize w z = W at *
  have hW := hw.ne'
  have hz0 := hz.ne'
  -- the law without fractions
  have law2 : -2 * l * c * z * (W ^ 2 - 1) * W * x - 2 * l * c * z * (W ^ 2 + 1) * W * y + c * z * (W ^ 2 - 1) * W * y + c * z * (W ^ 2 + 1) * W * x + 2 * k * c * z * (W ^ 2 + 1) * W - c ^ 2 * z ^ 2 * (W ^ 4 - 1) = 0 := by
    have h2 := congrArg (fun t => t * (2 * W ^ 2)) law
    simp only [zero_mul] at h2
    rw [← h2]
    field_simp
    ring
  rw [← sub_eq_zero, ← zero_div (W * z ^ 2), ← law2]
  field_simp
  ring

/-- The bound for the derivative of `boundSlope` in `w`. -/
def boundBound (k : ℝ) (j : ℤ) (c : ℝ) (x : ℝ × ℝ) : ℝ := 2 * (|c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2| + |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) * x.2 / x.1 + 2 * |allValue k j (boundPt c x.1 x.2)| / x.1

theorem boundSlope_deriv (hk : |k| = m + 1 / 2) (j : ℤ) {x : ℝ × ℝ} (x1 : 0 < x.1) (x2 : 0 < x.2) :
    ∃ D : ℝ, HasDerivAt (boundSlope k j c x.1) D x.2 ∧ ‖D‖ ≤ boundBound k j c x := by
  obtain ⟨X, Y, d, _, _, _, _, _, bX, bY⟩ := allValue_deriv hk j (boundPt c x.1 x.2)
  have i := (hasDerivAt_id' x.2).fun_inv x2.ne'
  have dP : HasDerivAt (fun w => boundPt c x.1 w) (c * x.1 * (1 - -1 / x.2 ^ 2) / 2, c * x.1 * (1 + -1 / x.2 ^ 2) / 2) x.2 :=
    ((((hasDerivAt_id' x.2).fun_sub i).const_mul (c * x.1)).div_const 2).prodMk ((((hasDerivAt_id' x.2).fun_add i).const_mul (c * x.1)).div_const 2)
  have dV := d.comp_hasDerivAt x.2 dP
  refine ⟨_, ((dV.const_mul (-2)).fun_mul (hasDerivAt_id' x.2)).div_const x.1, ?_⟩
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [show (allValue k j ∘ fun w => boundPt c x.1 w) x.2 = allValue k j (boundPt c x.1 x.2) from rfl]
  have r1 : c * x.1 * (1 + -1 / x.2 ^ 2) / 2 = c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  have r2 : c * x.1 * (1 - -1 / x.2 ^ 2) / 2 = c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 := by rw [neg_div, one_div]; ring
  rw [r1, r2, boundBound]
  generalize c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2 = a
  generalize c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2 = b
  generalize allValue k j (boundPt c x.1 x.2) = v
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos x1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ x1.le
  have b1 : |X * a| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) bX
  have b2 : |Y * b| ≤ |b| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) bY
  have b3 : |Y * b + X * a| ≤ |a| + |b| := (abs_add_le _ _).trans (by linarith)
  calc |-2 * -(Y * b + X * a) * x.2 + -2 * v * 1| = |2 * (Y * b + X * a) * x.2 + -(2 * v)| := by congr 1; ring
    _ ≤ |2 * (Y * b + X * a) * x.2| + |-(2 * v)| := abs_add_le _ _
    _ = 2 * |Y * b + X * a| * x.2 + 2 * |v| := by rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos x2]
    _ ≤ _ := by gcongr

/-- **Through every point there is a curve.** -/
theorem bound_curve (hk : |k| = m + 1 / 2) (j : ℤ) {z₀ w₀ : ℝ} (hz : 0 < z₀) (hw : 0 < w₀) :
    ∃ w : ℝ → ℝ, w z₀ = w₀ ∧ ∀ᶠ z in 𝓝 z₀, 0 < z ∧ 0 < w z ∧ HasDerivAt w (boundSlope k j c z (w z)) z := by
  let Q : Set (ℝ × ℝ) := {x | 0 < x.1} ∩ {x | 0 < x.2}
  have oQ : IsOpen Q := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have cinv : ContinuousOn (fun x : ℝ × ℝ => x.2⁻¹) Q := continuousOn_snd.inv₀ fun x hx => hx.2.ne'
  have cP : ContinuousOn (fun x : ℝ × ℝ => boundPt c x.1 x.2) Q :=
    (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.sub cinv)).div_const 2).prodMk (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_snd.add cinv)).div_const 2)
  have cV : Continuous (allValue k j) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact allValue_lipschitz k j p p'
  have cV' : ContinuousOn (fun x : ℝ × ℝ => allValue k j (boundPt c x.1 x.2)) Q := cV.comp_continuousOn cP
  have n1 : ∀ x ∈ Q, x.1 ≠ 0 := fun x hx => hx.1.ne'
  have cF : ContinuousOn (fun x : ℝ × ℝ => boundSlope k j c x.1 x.2) Q := ((continuousOn_const.mul cV').mul continuousOn_snd).div continuousOn_fst n1
  have cinv' : ContinuousOn (fun x : ℝ × ℝ => (x.2 ^ 2)⁻¹) Q := (continuousOn_snd.pow 2).inv₀ fun x hx => pow_ne_zero 2 hx.2.ne'
  have a1 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 - (x.2 ^ 2)⁻¹) / 2|) Q := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.sub cinv')).div_const 2).abs
  have a2 : ContinuousOn (fun x : ℝ × ℝ => |c * x.1 * (1 + (x.2 ^ 2)⁻¹) / 2|) Q := (((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.add cinv')).div_const 2).abs
  have cG : ContinuousOn (boundBound k j c) Q := (((continuousOn_const.mul (a1.add a2)).mul continuousOn_snd).div continuousOn_fst n1).add ((continuousOn_const.mul cV'.abs).div continuousOn_fst n1)
  obtain ⟨w, h0, h⟩ := exists_local_curve oQ cF cG (fun x hx => boundSlope_deriv hk j hx.1 hx.2) (z₀ := z₀) (w₀ := w₀) ⟨hz, hw⟩
  exact ⟨w, h0, h.mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩⟩

/-- **The values of the bound electron's constant solve Painlevé's third equation**: near every point with `|aω| < |aμ|`, however large; `τ` is the sign of the mass. -/
theorem bound_painleve (hk : |k| = m + 1 / 2) (j : ℤ) {p : ℝ × ℝ} (hp : |p.1| < |p.2|) :
    ∃ (c τ : ℝ) (w : ℝ → ℝ), 0 < c ∧ τ ^ 2 = 1 ∧ ((boundPt c 1 (w 1)).1, τ * (boundPt c 1 (w 1)).2) = p ∧ ∀ᶠ z in 𝓝 1, 0 < z ∧ 0 < w z ∧
      allValue k j ((boundPt c z (w z)).1, τ * (boundPt c z (w z)).2) = -(τ * (z * deriv w z)) / (2 * w z) ∧
      HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 + 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := by
  -- for a positive mass
  have pos : ∀ (i : ℤ) {q : ℝ × ℝ}, |q.1| < q.2 → ∃ (c : ℝ) (w : ℝ → ℝ), 0 < c ∧ boundPt c 1 (w 1) = q ∧ ∀ᶠ z in 𝓝 1, 0 < z ∧ 0 < w z ∧ allValue k i (boundPt c z (w z)) = -(z * deriv w z) / (2 * w z) ∧
      HasDerivAt (deriv w) (deriv w z ^ 2 / w z - deriv w z / z - 2 * k * c * (w z ^ 2 + 1) / z + c ^ 2 * (w z ^ 3 - 1 / w z)) z := fun i {q} hq => by
    obtain ⟨c, w₀, hc0, hw0, rfl⟩ := exists_boundPt hq
    obtain ⟨w, h1, h2⟩ := bound_curve hk i one_pos hw0 (c := c)
    refine ⟨c, w, hc0, by rw [h1], ?_⟩
    filter_upwards [h2, h2.eventually_nhds] with z hz hz'
    obtain ⟨z0, w0, d⟩ := hz
    refine ⟨z0, w0, ?_, painleve_bound hk i z0 w0 (hz'.mono fun s hs => hs.2.2)⟩
    rw [d.deriv, boundSlope]
    field_simp
  rcases le_or_gt 0 p.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hp
    obtain ⟨c, w, hc, e, h⟩ := pos j hp
    refine ⟨c, 1, w, hc, by norm_num, by rw [one_mul]; exact e, h.mono fun z hz => ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩⟩
    rw [one_mul, one_mul]; exact hz.2.2.1
  · -- the other sign of the mass, by the symmetry
    rw [abs_of_neg h0] at hp
    obtain ⟨c, w, hc, e, h⟩ := pos (-1 - j) (q := (p.1, -p.2)) hp
    refine ⟨c, -1, w, hc, by norm_num, ?_, h.mono fun z hz => ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩⟩
    · rw [e]; simp
    · rw [neg_one_mul, allValue_flip hk j, hz.2.2.1]; ring

end RH.DiracTwistor
