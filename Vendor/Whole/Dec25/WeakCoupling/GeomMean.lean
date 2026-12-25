import Vendor.Whole.Dec25.WeakCoupling.PullRatio

/-!
# A pointwise geometric mean of translates of one kernel does not control the ratio

`bondMove_le` rests on this: the product of the plaquette weights is pointwise the geometric mean of the translates of the moved product.
For the partition function that is enough. For the ratio it is not:

* **`geomMean_ratio`**: for every `e ∈ (0, 1)` and every `r < 1` there is a symmetric kernel with positive entries on a space of two points
  such that it and its translate by the exchange of the points both have the ratio `e`, while their pointwise geometric mean does not have
  the ratio `r`.

The example has the structure of the bond move that is used in `bondMove_le`: the two kernels are translates of **one** kernel, their mean is
invariant under the translations, and so is its vacuum (it is `(1, 1)`). What the example does not have is locality: a lattice, a kernel that is
a product over cells, and gauge invariance.

How it fails: the `2 × 2` minor of the mean is that of the factors (`minor_eq`), and the ratio is the minor over the square of the top
eigenvalue. The mean has a smaller top eigenvalue. So the ratio is lost through the top eigenvalue alone. How far the top eigenvalues of the two
theories on the lattice are apart is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open RH.TransferOperator

/-- The kernel `[[a, b], [b, c]]` on two points, as an operator. -/
def two (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![a, b; b, c]

theorem two_zero (a b c : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : two a b c f 0 = a * f 0 + b * f 1 := by
  have h : two a b c f 0 = ∑ j, !![a, b; b, c] 0 j * f j := rfl
  rw [h, Fin.sum_univ_two]; simp

theorem two_one (a b c : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : two a b c f 1 = b * f 0 + c * f 1 := by
  have h : two a b c f 1 = ∑ j, !![a, b; b, c] 1 j * f j := rfl
  rw [h, Fin.sum_univ_two]; simp

theorem norm_two (f : EuclideanSpace ℝ (Fin 2)) : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

theorem inner_two (f g : EuclideanSpace ℝ (Fin 2)) : inner ℝ f g = f 0 * g 0 + f 1 * g 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- `(p, q)` normalised is the vacuum of `(p, q) ⊗ (p, q) + e (q, -p) ⊗ (q, -p)`, with ratio `e`. -/
theorem two_hasRatio {p q e : ℝ} (hp : 0 < p) (he : 0 ≤ e) :
    HasRatio (two (p ^ 2 + e * q ^ 2) (p * q * (1 - e)) (q ^ 2 + e * p ^ 2)) e := by
  have hs : 0 < p ^ 2 + q ^ 2 := by positivity
  have hn := Real.sqrt_pos.2 hs
  have hn2 := Real.sq_sqrt hs.le
  set n := Real.sqrt (p ^ 2 + q ^ 2)
  refine ⟨p ^ 2 + q ^ 2, WithLp.toLp 2 ![p / n, q / n], hs, ?_, ?_, fun f hf => ?_⟩
  · have h : ‖(WithLp.toLp 2 ![p / n, q / n] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_two]
      show (p / n) ^ 2 + (q / n) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, hn2, div_self hs.ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p / n, q / n] : EuclideanSpace ℝ (Fin 2))]
  · ext i
    fin_cases i
    · refine (two_zero _ _ _ _).trans ?_
      show (p ^ 2 + e * q ^ 2) * (p / n) + p * q * (1 - e) * (q / n) = (p ^ 2 + q ^ 2) * (p / n)
      field_simp; ring
    · refine (two_one _ _ _ _).trans ?_
      show p * q * (1 - e) * (p / n) + (q ^ 2 + e * p ^ 2) * (q / n) = (p ^ 2 + q ^ 2) * (q / n)
      field_simp; ring
  · rw [inner_two] at hf
    have hf' : p / n * f 0 + q / n * f 1 = 0 := hf
    have h0 : p * f 0 + q * f 1 = 0 := by
      have : (p * f 0 + q * f 1) / n = 0 := by rw [← hf']; ring
      exact (div_eq_zero_iff.1 this).resolve_right hn.ne'
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_two, two_zero, two_one, mul_pow, norm_two]
    have e1 : (p ^ 2 + e * q ^ 2) * f 0 + p * q * (1 - e) * f 1 = e * (p ^ 2 + q ^ 2) * f 0 := by linear_combination p * (1 - e) * h0
    have e2 : p * q * (1 - e) * f 0 + (q ^ 2 + e * p ^ 2) * f 1 = e * (p ^ 2 + q ^ 2) * f 1 := by linear_combination q * (1 - e) * h0
    rw [e1, e2]
    exact le_of_eq (by ring)

/-- A kernel invariant under the exchange of the two points has no ratio below `(D - B)/(D + B)`. -/
theorem two_ratio_ge {D B r : ℝ} (hB : 0 ≤ B) (hBD : B ≤ D) (h : HasRatio (two D B D) r) : D - B ≤ |r| * (D + B) := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h
  have hΩ2 : Ω 0 ^ 2 + Ω 1 ^ 2 = 1 := by rw [← norm_two, hΩ]; norm_num
  have t0 : D * Ω 0 + B * Ω 1 = lam * Ω 0 := by rw [← two_zero D B D Ω, hT]; rfl
  have t1 : B * Ω 0 + D * Ω 1 = lam * Ω 1 := by rw [← two_one D B D Ω, hT]; rfl
  have hle : lam ≤ D + B := by
    have e : lam = D + 2 * B * (Ω 0 * Ω 1) := by
      have : lam * (Ω 0 ^ 2 + Ω 1 ^ 2) = D * (Ω 0 ^ 2 + Ω 1 ^ 2) + 2 * B * (Ω 0 * Ω 1) := by linear_combination -(Ω 0) * t0 - Ω 1 * t1
      rwa [hΩ2, mul_one, mul_one] at this
    have h2 : 2 * (Ω 0 * Ω 1) ≤ 1 := by nlinarith [sq_nonneg (Ω 0 - Ω 1)]
    rw [e]; nlinarith
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Ω 1), Ω 0]
  have f0 : f 0 = -(Ω 1) := rfl
  have f1 : f 1 = Ω 0 := rfl
  have hfn : ‖f‖ = 1 := by
    have h2 : ‖f‖ ^ 2 = 1 := by rw [norm_two, f0, f1]; linarith
    nlinarith [norm_nonneg f]
  have h3 := hf f (by rw [inner_two, f0, f1]; ring)
  rw [hfn, mul_one] at h3
  have h4 : (D - B) ^ 2 ≤ ‖two D B D f‖ ^ 2 := by
    rw [norm_two, two_zero, two_one, f0, f1]
    have h5 : 0 ≤ 1 - 2 * (Ω 0 * Ω 1) := by nlinarith [sq_nonneg (Ω 0 - Ω 1)]
    have e : (D * -(Ω 1) + B * Ω 0) ^ 2 + (B * -(Ω 1) + D * Ω 0) ^ 2 =
        (D ^ 2 + B ^ 2) * (Ω 0 ^ 2 + Ω 1 ^ 2) - 4 * D * B * (Ω 0 * Ω 1) := by ring
    rw [e, hΩ2]
    nlinarith [mul_nonneg (mul_nonneg (hB.trans hBD) hB) h5]
  have h6 : D - B ≤ ‖two D B D f‖ := le_of_sq_le_sq h4 (norm_nonneg _)
  calc D - B ≤ r * lam := h6.trans h3
    _ ≤ |r| * lam := mul_le_mul_of_nonneg_right (le_abs_self r) hl.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (abs_nonneg r)

/-- The minor of the mean is the minor of the factor. -/
theorem minor_eq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (b : ℝ) : Real.sqrt (a * c) * Real.sqrt (a * c) - b * b = a * c - b * b := by
  rw [Real.mul_self_sqrt (mul_nonneg ha hc)]

/-- **The geometric mean of a kernel and its translate can lose the ratio entirely.** `[[a, b], [b, c]]` and its translate `[[c, b], [b, a]]`
have the ratio `e`; their pointwise geometric mean `[[√(ac), b], [b, √(ac)]]` does not have the ratio `r`. -/
theorem geomMean_ratio {e r : ℝ} (he : 0 < e) (he1 : e < 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ HasRatio (two a b c) e ∧ HasRatio (two c b a) e ∧
      ¬ HasRatio (two (Real.sqrt (a * c)) (Real.sqrt (b * b)) (Real.sqrt (c * a))) r := by
  have hr' : 0 < 1 - r := by linarith
  -- a point `p` so large that `√(ac) ≥ √e p²` beats `b (1 + r)/(1 - r)`, `b ≤ p`
  set p : ℝ := 1 + 2 / ((1 - r) * e) with hp
  have hd : 0 < (1 - r) * e := by positivity
  have hp1 : 1 < p := by rw [hp]; linarith [div_pos two_pos hd]
  have hp0 : 0 < p := by linarith
  have hpe : 2 < (1 - r) * (e * p) := by
    have : (1 - r) * (e * p) = (1 - r) * e + 2 := by rw [hp]; field_simp
    rw [this]; linarith
  have hb : 0 < p * (1 - e) := mul_pos hp0 (by linarith)
  have h1 := two_hasRatio (p := p) (q := 1) (e := e) hp0 he.le
  have h2 := two_hasRatio (p := 1) (q := p) (e := e) one_pos he.le
  simp only [one_pow, mul_one, one_mul] at h1 h2
  refine ⟨p ^ 2 + e, p * (1 - e), 1 + e * p ^ 2, by positivity, hb, by positivity, h1, h2, fun h => ?_⟩
  rw [Real.sqrt_mul_self hb.le, mul_comm (1 + e * p ^ 2)] at h
  set D := Real.sqrt ((p ^ 2 + e) * (1 + e * p ^ 2)) with hD
  have hDge : e * p ^ 2 ≤ D := by
    refine Real.le_sqrt_of_sq_le ?_
    have a1 : (e * p ^ 2) ^ 2 = (e * p ^ 2) * (e * p ^ 2) := by ring
    rw [a1]
    refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
    nlinarith [sq_nonneg p]
  have hBD : p * (1 - e) < (1 - r) * D / 2 := by
    calc p * (1 - e) < p * 1 := mul_lt_mul_of_pos_left (by linarith) hp0
      _ ≤ p * ((1 - r) * (e * p) / 2) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
      _ = (1 - r) * (e * p ^ 2) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDge hr'.le) two_pos.le
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have h3 := two_ratio_ge hb.le (by nlinarith) h
  rw [abs_of_nonneg hr0] at h3
  nlinarith

end RH.WeakCoupling

#print axioms RH.WeakCoupling.two_hasRatio
#print axioms RH.WeakCoupling.two_ratio_ge
#print axioms RH.WeakCoupling.geomMean_ratio
