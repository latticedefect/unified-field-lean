import Vendor.Nov01.DualCertificate
import Vendor.Whole.Dec24.MetricCodes.Part10

/-!
# The Delsarte code certificate: the tree's counting step under OpenAI's spherical-code bounds

What the Lean states.

1. The two finite counting steps. The tree's `RH.Thesis.PackingMine.card_le_of_dualCertificate_vendored`
   (a kernel `K` on a finite set `C` with `a₀ |C|² ≤ Σ_{u,v ∈ C} K u v`, `K ≤ 0` off the diagonal and `K ≤ d` on it
   gives `|C| ≤ d / a₀`) and MetricCodes' `SpherePacking.finite_linear_programming_bound` are the same statement up
   to the order of one product. Each is derived from the other
   (`finite_linear_programming_bound_of_dualCertificate`, `dualCertificate_of_finite_linear_programming_bound`).
2. The Gegenbauer kernel is positive definite on the sphere, in MetricCodes' sense. For `n ≥ 3` and every degree
   `r`, `(x, y) ↦ Gegenbauer.normalized n r (⟪x, y⟫)` is a `SpherePacking.PositiveDefiniteKernel` on
   `SpherePacking.unitSphere n` (`gegenbauer_positiveDefiniteKernel`). The proof uses MetricCodes' Fischer inner
   product and its solid harmonic `solidHarmonicAxisLift n 0 x r 1` (called `zonal n r x` here): its Fischer
   inner product with the one of axis `y` is a positive constant times `Gegenbauer.normalized n r (⟪x, y⟫)`
   (`polynomialInner_zonal`), so a weighted double sum of the Gegenbauer kernel is a Fischer square norm.
3. The spherical-code bound runs on the tree's step. For `C : SpherePacking.SphericalCode n s` and `f` with
   `f(⟪x, y⟫) − a₀` positive definite on the sphere, `f ≤ 0` on `[−1, s]` and `0 ≤ f 1`, the tree's step gives
   `|C| ≤ f 1 / a₀` (`sphericalCode_card_le_of_positiveDefinite`). For `f = Σ_{k ≤ N} a_k P_k` on `[−1, 1]` with
   every `a_k ≥ 0` and `a₀ > 0`, item 2 supplies the positivity (`sphericalCode_card_le_of_gegenbauer`).
   MetricCodes' own finite Gram-certificate code bound, `SpherePacking.finiteGramCertificate_sphericalCode_bound`,
   is proved again with the tree's step in place of `finite_linear_programming_bound`
   (`finiteGramCertificate_sphericalCode_bound_of_dualCertificate`, the same statement).
4. The kissing number of dimension 8 from above. `f(t) = (t + 1)(t + 1/2)² t² (t − 1/2)` has the Gegenbauer
   expansion in dimension 8 with coefficients `3/320, 3/40, 15/64, 39/80, 399/640, 9/16, 33/128`
   (`e8Certificate_eq_gegenbauer`), is `≤ 0` on `[−1, 1/2]` (`e8Certificate_nonpos`) and has
   `f 1 / a₀ = 240` (`e8Certificate_ratio`). So every spherical code of `ℝ⁸` with inner products `≤ 1/2` has at
   most 240 points, and `SpherePacking.kissingNumber 8 ≤ 240` (`kissingNumber_eight_le`), with the same bound for
   MetricCodes' `MetricCodes.sphericalCodeNumber 8 (1/2)` (`sphericalCodeNumber_eight_half_le`).

What it joins, and why it is on the path. The tree's abstract dual-certificate step
(`Vendor.Nov01.DualCertificate`) is the engine of OpenAI's code bounds (`Vendor.Whole.Dec24.MetricCodes`): their
finite linear-programming step is the tree's step, their Gram-certificate code bound is proved here through the
tree's step, and the Delsarte polynomial bound for spherical codes, with OpenAI's harmonic-polynomial machinery
giving the positivity, is an instance of it. In dimension 8 it gives E8's kissing number from above; the lower
bound `240 ≤ kissingNumber 8` from the E8 roots is the separate module `PackingJoins.E8Kissing`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open SpherePacking

namespace RH.PackingJoins

universe u

/-! ## 1. The two finite counting steps -/

/-- MetricCodes' finite linear-programming step (`SpherePacking.finite_linear_programming_bound`, same hypotheses
and conclusion), derived from the tree's `card_le_of_dualCertificate_vendored`. -/
theorem finite_linear_programming_bound_of_dualCertificate {α : Type u}
    (C : Finset α) (f : α → α → ℝ) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdiag : ∀ x ∈ C, f x x ≤ B)
    (hoff : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → f x y ≤ 0)
    (hpositive : (C.card : ℝ) ^ 2 * c ≤ ∑ x ∈ C, ∑ y ∈ C, f x y) :
    (C.card : ℝ) ≤ B / c :=
  RH.Thesis.PackingMine.card_le_of_dualCertificate_vendored C f c B hc hB hdiag hoff
    (by rw [mul_comm]; exact hpositive)

/-- The tree's counting step (`card_le_of_dualCertificate_vendored`, same hypotheses and conclusion), derived from
MetricCodes' `SpherePacking.finite_linear_programming_bound`. -/
theorem dualCertificate_of_finite_linear_programming_bound {α : Type u}
    (C : Finset α) (K : α → α → ℝ) (a0 d : ℝ)
    (ha : 0 < a0) (hd : 0 ≤ d)
    (hdiag : ∀ u ∈ C, K u u ≤ d)
    (hoff : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → K u v ≤ 0)
    (hpd : a0 * (C.card : ℝ) ^ 2 ≤ ∑ u ∈ C, ∑ v ∈ C, K u v) :
    (C.card : ℝ) ≤ d / a0 :=
  SpherePacking.finite_linear_programming_bound C K ha hd hdiag hoff
    (by rw [mul_comm]; exact hpd)

/-! ## 2. Zonal harmonics and the Gegenbauer kernel -/

/-- The degree `r` zonal harmonic with axis `x`. -/
abbrev zonal (n r : ℕ) (x : Euclidean n) : MvPolynomial (Fin n) ℝ :=
  solidHarmonicAxisLift n 0 x r 1

/-- `∏_{j < r} (2j + n − 2)`, the coefficient of `⟨x, ·⟩^r` in `zonal n r x`. -/
def zonalLead (n r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, (2 * (j : ℝ) + (n : ℝ) - 2)

/-- `∏_{j < r} (j + n − 2)`, the value of `zonal n r x` at `x` for a unit vector `x`. -/
def zonalValueScale (n r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, ((j : ℝ) + (n : ℝ) - 2)

/-- `zonal n r x` is `zonalLead n r · ⟨x, ·⟩^r` plus `|·|²` times a polynomial. -/
theorem zonal_axis_decomposition (n : ℕ) (x : Euclidean n) (r : ℕ) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      zonal n r x =
        MvPolynomial.C (zonalLead n r) * axisPolynomial n x ^ r +
          radialPolynomial n * Q := by
  induction r using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [zonalLead]⟩
  | one =>
      refine ⟨0, ?_⟩
      simp [zonalLead, harmonicAxisParameter]
  | more r ih0 ih1 =>
      obtain ⟨Q0, h0⟩ := ih0
      obtain ⟨Q1, h1⟩ := ih1
      refine ⟨MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 2) *
          axisPolynomial n x * Q1 -
        MvPolynomial.C (((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 3)) * zonal n r x, ?_⟩
      have hstep := solidHarmonicAxisLift_succ_succ_apply n 0 r x 1
      change zonal n (r + 2) x =
        (MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 2) *
          axisPolynomial n x) * zonal n (r + 1) x -
        (MvPolynomial.C (((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 3)) * radialPolynomial n) *
          zonal n r x at hstep
      rw [hstep, h1]
      have hlead : zonalLead n (r + 2) =
          (2 * ((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 2) * zonalLead n (r + 1) := by
        rw [zonalLead, Finset.prod_range_succ, ← zonalLead]
        unfold harmonicAxisParameter
        push_cast
        ring
      rw [hlead]
      simp only [MvPolynomial.C_mul]
      ring

/-- The linear form `⟨x, ·⟩` (MetricCodes' `axisPolynomial n x`) evaluated at `y` is `⟪x, y⟫`. -/
theorem eval_axisPolynomial_point {n : ℕ} (x y : Euclidean n) :
    MvPolynomial.eval (fun i => y i) (axisPolynomial n x) = ⟪x, y⟫_ℝ := by
  classical
  simp [axisPolynomial, PiLp.inner_apply, mul_comm]

/-- The polynomial `Σ Xᵢ²` (MetricCodes' `radialPolynomial n`) evaluated at `y` is `‖y‖²`. -/
theorem eval_radialPolynomial_point {n : ℕ} (y : Euclidean n) :
    MvPolynomial.eval (fun i => y i) (radialPolynomial n) = ‖y‖ ^ 2 := by
  simp [radialPolynomial, EuclideanSpace.real_norm_sq_eq]

/-- The Fischer weight of the zero multi-index is `1`. -/
theorem multiFactorial_zero (n : ℕ) :
    Fischer.multiFactorial (0 : Fischer.MultiIndex n) = 1 := by
  simp [Fischer.multiFactorial]

/-- Reproducing property of the Fischer inner product: for `P` homogeneous of degree `r`,
`⟨⟨y, ·⟩^r, P⟩_Fischer = r! · P(y)`. -/
theorem polynomialInner_axis_pow {n : ℕ} (y : Euclidean n) :
    ∀ (r : ℕ) {P : MvPolynomial (Fin n) ℝ}, P.IsHomogeneous r →
      Fischer.polynomialInner n (axisPolynomial n y ^ r) P =
        (r.factorial : ℝ) * MvPolynomial.eval (fun i => y i) P := by
  intro r
  induction r with
  | zero =>
      intro P hP
      have hdeg : P.totalDegree = 0 := by
        have := hP.totalDegree_le
        omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.C_apply,
        Fischer.polynomialInner_monomial, multiFactorial_zero]
      conv_rhs => rw [hC]
      simp
  | succ r ih =>
      intro P hP
      rw [pow_succ', Fischer.polynomialInner_axis_directional]
      have hD : (directionalDerivative n y P).IsHomogeneous r := by
        simpa using directionalDerivative_isHomogeneous y hP
      rw [ih hD]
      have heuler := congrArg (MvPolynomial.eval (fun i => y i)) hP.sum_X_mul_pderiv
      simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
      rw [directionalDerivative_apply]
      simp only [map_sum, MvPolynomial.smul_eval]
      rw [heuler, Nat.factorial_succ]
      push_cast
      ring

/-- The three-term recursion of `zonal n r x`, MetricCodes' `solidHarmonicAxisLift_succ_succ_apply` at `k = 0`,
`p = 1`. -/
theorem zonal_succ_succ (n r : ℕ) (x : Euclidean n) :
    zonal n (r + 2) x =
      (MvPolynomial.C (2 * ((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 2) *
        axisPolynomial n x) * zonal n (r + 1) x -
      (MvPolynomial.C (((r + 1 : ℕ) : ℝ) *
        (((r + 1 : ℕ) : ℝ) + harmonicAxisParameter n 0 - 3)) * radialPolynomial n) *
        zonal n r x :=
  solidHarmonicAxisLift_succ_succ_apply n 0 r x 1

/-- For `n ≥ 2` and a unit vector `y`, `zonal n r x` evaluated at `y` is
`zonalValueScale n r · Gegenbauer.normalized n r (⟪x, y⟫)`. -/
theorem eval_zonal {n : ℕ} (hn : 2 ≤ n) (x y : Euclidean n) (hy : ‖y‖ = 1) (r : ℕ) :
    MvPolynomial.eval (fun i => y i) (zonal n r x) =
      zonalValueScale n r * (Gegenbauer.normalized n r).eval ⟪x, y⟫_ℝ := by
  induction r using Nat.twoStepInduction with
  | zero => simp [zonalValueScale]
  | one =>
      simp [zonalValueScale, harmonicAxisParameter, eval_axisPolynomial_point]
  | more r ih0 ih1 =>
      rw [zonal_succ_succ]
      simp only [map_sub, map_mul, MvPolynomial.eval_C, eval_axisPolynomial_point,
        eval_radialPolynomial_point, hy, ih0, ih1]
      rw [Gegenbauer.normalized_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hscale1 : zonalValueScale n (r + 1) = zonalValueScale n r * ((r : ℝ) + n - 2) := by
        rw [zonalValueScale, Finset.prod_range_succ, ← zonalValueScale]
      have hscale2 : zonalValueScale n (r + 2) =
          zonalValueScale n (r + 1) * (((r + 1 : ℕ) : ℝ) + n - 2) := by
        rw [zonalValueScale, Finset.prod_range_succ, ← zonalValueScale]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hd : ((r + 1 : ℕ) : ℝ) + n - 2 ≠ 0 := by
        push_cast
        have : (0 : ℝ) ≤ r := r.cast_nonneg
        linarith
      unfold Gegenbauer.forwardCoefficient Gegenbauer.backwardCoefficient
        Gegenbauer.recurrenceDenominator
      rw [hscale2, hscale1]
      unfold harmonicAxisParameter
      field_simp
      push_cast
      ring

/-- The constant `1` is a harmonic polynomial of degree `0` killed by the derivative along `x`. -/
theorem one_mem_tangentHarmonicSubmodule (n : ℕ) (x : Euclidean n) :
    (1 : MvPolynomial (Fin n) ℝ) ∈ tangentHarmonicSubmodule n 0 x := by
  rw [mem_tangentHarmonicSubmodule]
  refine ⟨MvPolynomial.isHomogeneous_one _ _, ?_, ?_⟩
  · simp [polynomialLaplacian_apply]
  · simp [directionalDerivative_apply]

/-- For a unit vector `x`, `zonal n r x` is a harmonic homogeneous polynomial of degree `r`. -/
theorem zonal_mem_harmonic {n : ℕ} (x : Euclidean n) (hx : ‖x‖ = 1) (r : ℕ) :
    zonal n r x ∈ harmonicHomogeneousSubmodule n (0 + r) :=
  solidHarmonicAxisLift_mem_harmonic x hx (one_mem_tangentHarmonicSubmodule n x) r

/-- `zonal n r x` is homogeneous of degree `r`. -/
theorem zonal_isHomogeneous {n : ℕ} (x : Euclidean n) (r : ℕ) :
    (zonal n r x).IsHomogeneous r := by
  simpa using solidHarmonicAxisLift_isHomogeneous x
    (MvPolynomial.isHomogeneous_one (Fin n) ℝ) r

/-- The addition formula in Fischer form: for `n ≥ 2` and unit vectors `x`, `y`,
`⟨zonal n r x, zonal n r y⟩_Fischer = zonalLead n r · r! · zonalValueScale n r · Gegenbauer.normalized n r (⟪x, y⟫)`. -/
theorem polynomialInner_zonal {n : ℕ} (hn : 2 ≤ n) (x y : Euclidean n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℕ) :
    Fischer.polynomialInner n (zonal n r x) (zonal n r y) =
      zonalLead n r * r.factorial * zonalValueScale n r *
        (Gegenbauer.normalized n r).eval ⟪x, y⟫_ℝ := by
  obtain ⟨Q, hQ⟩ := zonal_axis_decomposition n y r
  have h0 : Fischer.polynomialInner n (radialPolynomial n * Q) (zonal n r x) = 0 :=
    fischer_polynomialInner_radial_harmonic Q ⟨zonal n r x, zonal_mem_harmonic x hx r⟩
  rw [hQ, Fischer.polynomialInner_add_right, fischer_polynomialInner_constant_mul_right,
    Fischer.polynomialInner_comm n (zonal n r x) (radialPolynomial n * Q), h0,
    Fischer.polynomialInner_comm n (zonal n r x),
    polynomialInner_axis_pow y r (zonal_isHomogeneous x r), eval_zonal hn x y hy r,
    real_inner_comm]
  ring

/-- For `n ≥ 3` the constant `zonalLead n r · r! · zonalValueScale n r` is positive. -/
theorem zonalKernelScale_pos {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    0 < zonalLead n r * r.factorial * zonalValueScale n r := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < zonalLead n r := Finset.prod_pos fun j _ => by
    have := j.cast_nonneg (α := ℝ)
    linarith
  have h2 : 0 < zonalValueScale n r := Finset.prod_pos fun j _ => by
    have := j.cast_nonneg (α := ℝ)
    linarith
  have h3 : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  positivity

/-- For `n ≥ 3`, unit vectors `v a` (`a ∈ C`) and real weights `w`,
`0 ≤ Σ_{a,b ∈ C} w a · w b · Gegenbauer.normalized n r (⟪v a, v b⟫)`. -/
theorem gegenbauer_sum_nonneg {α : Type u} {n : ℕ} (hn : 3 ≤ n) (r : ℕ)
    (C : Finset α) (v : α → Euclidean n) (hv : ∀ a ∈ C, ‖v a‖ = 1) (w : α → ℝ) :
    0 ≤ ∑ a ∈ C, ∑ b ∈ C,
      w a * w b * (Gegenbauer.normalized n r).eval ⟪v a, v b⟫_ℝ := by
  have hpos := zonalKernelScale_pos hn r
  have hsq : (zonalLead n r * r.factorial * zonalValueScale n r) *
      (∑ a ∈ C, ∑ b ∈ C, w a * w b * (Gegenbauer.normalized n r).eval ⟪v a, v b⟫_ℝ) =
      Fischer.polynomialInner n (∑ a ∈ C, w a • zonal n r (v a))
        (∑ b ∈ C, w b • zonal n r (v b)) := by
    rw [Fischer.polynomialInner_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Fischer.polynomialInner_smul_left, Fischer.polynomialInner_sum_right, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Fischer.polynomialInner_smul_right,
      polynomialInner_zonal (by omega) (v a) (v b) (hv a ha) (hv b hb)]
    ring
  have hself := Fischer.polynomialInner_self_nonneg n (∑ a ∈ C, w a • zonal n r (v a))
  rw [← hsq] at hself
  exact (mul_nonneg_iff_of_pos_left hpos).mp hself

/-- For `n ≥ 3` and every `r`, the Gegenbauer kernel `Gegenbauer.normalized n r (⟪x, y⟫)` is a
`PositiveDefiniteKernel` on `unitSphere n`, in MetricCodes' sense. -/
theorem gegenbauer_positiveDefiniteKernel {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    PositiveDefiniteKernel (fun x y : unitSphere n =>
      (Gegenbauer.normalized n r).eval ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ) := by
  intro C w
  exact gegenbauer_sum_nonneg hn r C (fun x => (x : Euclidean n)) (fun x _ => x.2) w

/-- For `n ≥ 3` and `a (k + 1) ≥ 0`, the kernel `Σ_{k < N} a (k + 1) · Gegenbauer.normalized n (k + 1) (⟪x, y⟫)`
is a `PositiveDefiniteKernel` on `unitSphere n`. -/
theorem gegenbauerSeries_positiveDefiniteKernel {n : ℕ} (hn : 3 ≤ n) (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ Finset.range N, 0 ≤ a (k + 1)) :
    PositiveDefiniteKernel (fun x y : unitSphere n =>
      ∑ k ∈ Finset.range N, a (k + 1) *
        (Gegenbauer.normalized n (k + 1)).eval ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ) := by
  apply positiveDefiniteKernel_finset_sum
  intro k hk C w
  have hP := gegenbauer_positiveDefiniteKernel hn (k + 1) C w
  calc (0 : ℝ) ≤ a (k + 1) * ∑ x ∈ C, ∑ y ∈ C, w x * w y *
        (Gegenbauer.normalized n (k + 1)).eval ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ :=
        mul_nonneg (ha k hk) hP
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

/-- The inner product of two unit vectors lies in `[−1, 1]`. -/
theorem inner_mem_Icc_of_norm_eq_one {n : ℕ} {x y : Euclidean n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x, y⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact ⟨neg_le_of_abs_le h, le_of_abs_le h⟩

/-! ## 3. The spherical-code bound through the tree's counting step -/

/-- The Delsarte bound in MetricCodes' terms, proved through the tree's `card_le_of_dualCertificate_vendored`:
for a spherical code `C : SphericalCode n s` and `f : ℝ → ℝ` with `f(⟪x, y⟫) − a₀` positive definite on
`unitSphere n`, `a₀ > 0`, `f ≤ 0` on `[−1, s]` and `0 ≤ f 1`, `|C| ≤ f 1 / a₀`. -/
theorem sphericalCode_card_le_of_positiveDefinite {n : ℕ} {s : ℝ} (C : SphericalCode n s)
    (f : ℝ → ℝ) (a0 : ℝ) (ha0 : 0 < a0)
    (hpd : PositiveDefiniteKernel (fun x y : unitSphere n =>
      f ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ - a0))
    (hneg : ∀ t, -1 ≤ t → t ≤ s → f t ≤ 0) (h1 : 0 ≤ f 1) :
    (C.points.card : ℝ) ≤ f 1 / a0 := by
  classical
  apply RH.Thesis.PackingMine.card_le_of_dualCertificate_vendored C.points
    (fun x y => f ⟪x, y⟫_ℝ) a0 (f 1) ha0 h1
  · intro u hu
    simp only [real_inner_self_eq_norm_sq, C.unit_norm u hu, one_pow, le_refl]
  · intro u hu v hv huv
    exact hneg _ (inner_mem_Icc_of_norm_eq_one (C.unit_norm u hu) (C.unit_norm v hv)).1
      (C.inner_le u hu v hv huv)
  · have hmem : ∀ x ∈ C.points, x ∈ unitSphere n := fun x hx => C.unit_norm x hx
    have hD : (C.points.subtype (· ∈ unitSphere n)).map (Function.Embedding.subtype _) =
        C.points :=
      Finset.subtype_map_of_mem hmem
    have hsum := hpd (C.points.subtype (· ∈ unitSphere n)) (fun _ => 1)
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [← hD, Finset.card_map]
    simp only [Finset.sum_map, Function.Embedding.coe_subtype]
    nlinarith [hsum]

/-- At `t = 1` the Gegenbauer series `Σ_{k ≤ N} a_k P_k(t)` is `Σ_{k ≤ N} a_k`. -/
theorem gegenbauerSeries_eval_one {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), a k * (Gegenbauer.normalized n k).eval 1 =
      ∑ k ∈ Finset.range (N + 1), a k := by
  simp [Gegenbauer.normalized_eval_one hn]

/-- The Delsarte polynomial bound: for `n ≥ 3`, a spherical code `C : SphericalCode n s` and
`f = Σ_{k ≤ N} a_k · Gegenbauer.normalized n k` on `[−1, 1]` with every `a_k ≥ 0`, `a₀ > 0` and `f ≤ 0` on
`[−1, s]`, `|C| ≤ f 1 / a₀`. -/
theorem sphericalCode_card_le_of_gegenbauer {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (C : SphericalCode n s) (f : ℝ → ℝ) (N : ℕ) (a : ℕ → ℝ)
    (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      f t = ∑ k ∈ Finset.range (N + 1), a k * (Gegenbauer.normalized n k).eval t)
    (ha : ∀ k ∈ Finset.range (N + 1), 0 ≤ a k) (ha0 : 0 < a 0)
    (hneg : ∀ t, -1 ≤ t → t ≤ s → f t ≤ 0) :
    (C.points.card : ℝ) ≤ f 1 / a 0 := by
  have hf1 : f 1 = ∑ k ∈ Finset.range (N + 1), a k := by
    rw [hf 1 ⟨by norm_num, le_rfl⟩, gegenbauerSeries_eval_one (by omega)]
  have hser := gegenbauerSeries_positiveDefiniteKernel hn N a
    (fun k hk => ha (k + 1) (by simp only [Finset.mem_range] at hk ⊢; omega))
  have heq : (fun x y : unitSphere n => f ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ - a 0) =
      (fun x y : unitSphere n => ∑ k ∈ Finset.range N, a (k + 1) *
        (Gegenbauer.normalized n (k + 1)).eval ⟪(x : Euclidean n), (y : Euclidean n)⟫_ℝ) := by
    funext x y
    rw [hf _ (inner_mem_Icc_of_norm_eq_one x.2 y.2), Finset.sum_range_succ']
    simp
  refine sphericalCode_card_le_of_positiveDefinite C f (a 0) ha0 ?_ hneg ?_
  · rw [heq]
    exact hser
  · rw [hf1]
    exact Finset.sum_nonneg ha

/-- MetricCodes' finite Gram-certificate code bound (`SpherePacking.finiteGramCertificate_sphericalCode_bound`,
the same statement), proved with the tree's `card_le_of_dualCertificate_vendored` as its counting step:
`|C| ≤ ((1 − s)/(λ − s)) · (D / d)` with `λ` the top Jacobi eigenvalue, `D` the truncated harmonic dimension and
`d` the fibre dimension. -/
theorem finiteGramCertificate_sphericalCode_bound_of_dualCertificate
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k ≤ L)
    (certificate : FiniteGramCertificate n k L)
    {s : ℝ} (hs : s ≤ 1)
    (hgap : s < Jacobi.topEigenvalue n k L)
    (C : SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) / (Jacobi.topEigenvalue n k L - s)) *
        ((truncatedHarmonicDimension n k L : ℝ) /
          (Gegenbauer.fibreDimension n k : ℝ)) := by
  have hd : 0 < (Gegenbauer.fibreDimension n k : ℝ) := by
    exact_mod_cast Gegenbauer.fibreDimension_pos hn k
  have hDnat : 0 < truncatedHarmonicDimension n k L :=
    lt_of_lt_of_le
      (Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) k)
      (harmonicDimension_le_truncated n k L hkl)
  have hD : 0 < (truncatedHarmonicDimension n k L : ℝ) := by
    exact_mod_cast hDnat
  have hgap' : 0 < Jacobi.topEigenvalue n k L - s :=
    sub_pos.mpr hgap
  have htrace :=
    isometricPackingKernel_trace_cauchy certificate.fibre C.points
  have hnormalized :
      (C.points.card : ℝ) ^ 2 *
          (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
          (truncatedHarmonicDimension n k L : ℝ) ≤
        ∑ x ∈ C.points, ∑ y ∈ C.points,
          isometricPackingKernel certificate.fibre x y := by
    apply (div_le_iff₀ hD).2
    nlinarith [htrace]
  have hpositive :
      ((Jacobi.topEigenvalue n k L - s) *
          (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
          (truncatedHarmonicDimension n k L : ℝ)) * (C.points.card : ℝ) ^ 2 ≤
        ∑ x ∈ C.points, ∑ y ∈ C.points,
          auxiliaryFiniteGramKernel certificate s x y := by
    calc
      ((Jacobi.topEigenvalue n k L - s) *
          (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
          (truncatedHarmonicDimension n k L : ℝ)) * (C.points.card : ℝ) ^ 2 =
        (Jacobi.topEigenvalue n k L - s) *
          ((C.points.card : ℝ) ^ 2 *
            (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
            (truncatedHarmonicDimension n k L : ℝ)) := by
          ring
      _ ≤ (Jacobi.topEigenvalue n k L - s) *
          (∑ x ∈ C.points, ∑ y ∈ C.points,
            isometricPackingKernel certificate.fibre x y) :=
          mul_le_mul_of_nonneg_left hnormalized hgap'.le
      _ ≤ ∑ x ∈ C.points, ∑ y ∈ C.points,
          auxiliaryFiniteGramKernel certificate s x y :=
        finiteGramCertificate_auxiliary_sum_lower certificate C
  have hc :
      0 < (Jacobi.topEigenvalue n k L - s) *
        (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
        (truncatedHarmonicDimension n k L : ℝ) :=
    div_pos (mul_pos hgap' (sq_pos_of_pos hd)) hD
  have hB :
      0 ≤ (1 - s) * (Gegenbauer.fibreDimension n k : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hs) hd.le
  have hdiag : ∀ x ∈ C.points,
      auxiliaryFiniteGramKernel certificate s x x ≤
        (1 - s) * (Gegenbauer.fibreDimension n k : ℝ) := by
    intro x hx
    simp [auxiliaryFiniteGramKernel, C.unit_norm x hx,
      isometricPackingKernel_diag]
  have hoff : ∀ x ∈ C.points, ∀ y ∈ C.points, x ≠ y →
      auxiliaryFiniteGramKernel certificate s x y ≤ 0 := by
    intro x hx y hy hxy
    unfold auxiliaryFiniteGramKernel
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (C.inner_le x hx y hy hxy))
      (isometricPackingKernel_nonneg certificate.fibre x y)
  have hbound := RH.Thesis.PackingMine.card_le_of_dualCertificate_vendored C.points
    (auxiliaryFiniteGramKernel certificate s) _ _ hc hB hdiag hoff hpositive
  calc
    (C.points.card : ℝ) ≤
        ((1 - s) * (Gegenbauer.fibreDimension n k : ℝ)) /
          ((Jacobi.topEigenvalue n k L - s) *
            (Gegenbauer.fibreDimension n k : ℝ) ^ 2 /
            (truncatedHarmonicDimension n k L : ℝ)) := hbound
    _ = ((1 - s) / (Jacobi.topEigenvalue n k L - s)) *
        ((truncatedHarmonicDimension n k L : ℝ) /
          (Gegenbauer.fibreDimension n k : ℝ)) := by
      field_simp [hd.ne', hD.ne', hgap'.ne']

/-! ## 4. The kissing number of dimension 8 -/

/-- The Odlyzko–Sloane / Levenshtein polynomial `f(t) = (t + 1)(t + 1/2)² t² (t − 1/2)`. -/
def e8Certificate (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2)

/-- The coefficients of `e8Certificate` in MetricCodes' normalized Gegenbauer polynomials of dimension 8. -/
def e8CertificateCoeff : ℕ → ℝ
  | 0 => 3 / 320
  | 1 => 3 / 40
  | 2 => 15 / 64
  | 3 => 39 / 80
  | 4 => 399 / 640
  | 5 => 9 / 16
  | 6 => 33 / 128
  | _ => 0

/-- The recursion of `Gegenbauer.normalized 8`:
`P_{i+2}(t) = ((2i + 8)/(i + 7)) t P_{i+1}(t) − ((i + 1)/(i + 7)) P_i(t)`. -/
theorem gegenbauer_eight_succ_succ (i : ℕ) (t : ℝ) :
    (Gegenbauer.normalized 8 (i + 2)).eval t =
      (2 * (i : ℝ) + 8) / ((i : ℝ) + 7) * t * (Gegenbauer.normalized 8 (i + 1)).eval t -
        ((i : ℝ) + 1) / ((i : ℝ) + 7) * (Gegenbauer.normalized 8 i).eval t := by
  rw [Gegenbauer.normalized_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Gegenbauer.forwardCoefficient, Gegenbauer.backwardCoefficient,
    Gegenbauer.recurrenceDenominator]
  push_cast
  ring

/-- `P_2(t) = (8t² − 1)/7` in dimension 8. -/
theorem gegenbauer_eight_two (t : ℝ) :
    (Gegenbauer.normalized 8 2).eval t = (8 * t ^ 2 - 1) / 7 := by
  have h := gegenbauer_eight_succ_succ 0 t
  simp only [Nat.reduceAdd, Nat.cast_zero,
    Gegenbauer.normalized_one, Gegenbauer.normalized_zero, Polynomial.eval_X,
    Polynomial.eval_one] at h
  rw [h]
  ring

/-- `P_3(t) = (10t³ − 3t)/7` in dimension 8. -/
theorem gegenbauer_eight_three (t : ℝ) :
    (Gegenbauer.normalized 8 3).eval t = (10 * t ^ 3 - 3 * t) / 7 := by
  have h := gegenbauer_eight_succ_succ 1 t
  simp only [Nat.reduceAdd, Nat.cast_one,
    Gegenbauer.normalized_one, Polynomial.eval_X] at h
  rw [h, gegenbauer_eight_two]
  ring

/-- `P_4(t) = (40t⁴ − 20t² + 1)/21` in dimension 8. -/
theorem gegenbauer_eight_four (t : ℝ) :
    (Gegenbauer.normalized 8 4).eval t = (40 * t ^ 4 - 20 * t ^ 2 + 1) / 21 := by
  have h := gegenbauer_eight_succ_succ 2 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_eight_three, gegenbauer_eight_two]
  ring

/-- `P_5(t) = (56t⁵ − 40t³ + 5t)/21` in dimension 8. -/
theorem gegenbauer_eight_five (t : ℝ) :
    (Gegenbauer.normalized 8 5).eval t = (56 * t ^ 5 - 40 * t ^ 3 + 5 * t) / 21 := by
  have h := gegenbauer_eight_succ_succ 3 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_eight_four, gegenbauer_eight_three]
  ring

/-- `P_6(t) = (896t⁶ − 840t⁴ + 180t² − 5)/231` in dimension 8. -/
theorem gegenbauer_eight_six (t : ℝ) :
    (Gegenbauer.normalized 8 6).eval t =
      (896 * t ^ 6 - 840 * t ^ 4 + 180 * t ^ 2 - 5) / 231 := by
  have h := gegenbauer_eight_succ_succ 4 t
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [h, gegenbauer_eight_five, gegenbauer_eight_four]
  ring

/-- `f(t) = Σ_{k ≤ 6} a_k P_k(t)` in dimension 8, with
`a = (3/320, 3/40, 15/64, 39/80, 399/640, 9/16, 33/128)`. -/
theorem e8Certificate_eq_gegenbauer (t : ℝ) :
    e8Certificate t = ∑ k ∈ Finset.range (6 + 1),
      e8CertificateCoeff k * (Gegenbauer.normalized 8 k).eval t := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [Gegenbauer.normalized_zero, Gegenbauer.normalized_one, gegenbauer_eight_two,
    gegenbauer_eight_three, gegenbauer_eight_four, gegenbauer_eight_five,
    gegenbauer_eight_six]
  simp only [e8CertificateCoeff, Polynomial.eval_one, Polynomial.eval_X, e8Certificate]
  ring

/-- The seven Gegenbauer coefficients of `e8Certificate` are nonnegative. -/
theorem e8CertificateCoeff_nonneg : ∀ k ∈ Finset.range (6 + 1), 0 ≤ e8CertificateCoeff k := by
  intro k hk
  simp only [Finset.mem_range] at hk
  interval_cases k <;> norm_num [e8CertificateCoeff]

/-- The constant coefficient `a₀ = 3/320` is positive. -/
theorem e8CertificateCoeff_zero_pos : 0 < e8CertificateCoeff 0 := by
  norm_num [e8CertificateCoeff]

/-- `f(t) ≤ 0` for `−1 ≤ t ≤ 1/2`. -/
theorem e8Certificate_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1 / 2) :
    e8Certificate t ≤ 0 := by
  unfold e8Certificate
  have ha : 0 ≤ (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos ha (by linarith)

/-- `f(1) / a₀ = (9/4) / (3/320) = 240`. -/
theorem e8Certificate_ratio : e8Certificate 1 / e8CertificateCoeff 0 = 240 := by
  norm_num [e8Certificate, e8CertificateCoeff]

/-- Every spherical code of `ℝ⁸` with inner products `≤ 1/2` has at most 240 points. -/
theorem sphericalCode_eight_card_le (C : SphericalCode 8 ((1 : ℝ) / 2)) :
    (C.points.card : ℝ) ≤ 240 := by
  have h := sphericalCode_card_le_of_gegenbauer (by norm_num) C e8Certificate 6
    e8CertificateCoeff (fun t _ => e8Certificate_eq_gegenbauer t) e8CertificateCoeff_nonneg
    e8CertificateCoeff_zero_pos (fun t h1 h2 => e8Certificate_nonpos h1 h2)
  rwa [e8Certificate_ratio] at h

/-- The kissing number of dimension 8 is at most 240: `SpherePacking.kissingNumber 8 ≤ 240`. -/
theorem kissingNumber_eight_le : SpherePacking.kissingNumber 8 ≤ 240 := by
  unfold SpherePacking.kissingNumber SpherePacking.sphericalCodeNumber
  apply iSup_le
  intro C
  have h := sphericalCode_eight_card_le C
  have hnat : C.points.card ≤ 240 := by exact_mod_cast h
  exact_mod_cast hnat

/-- The same bound for MetricCodes' own code number: `MetricCodes.sphericalCodeNumber 8 (1/2) ≤ 240`. -/
theorem sphericalCodeNumber_eight_half_le :
    MetricCodes.sphericalCodeNumber 8 ((1 : ℝ) / 2) ≤ 240 := by
  rw [← SpherePacking.sphericalCodeNumber_eq_codes]
  exact kissingNumber_eight_le

end RH.PackingJoins
