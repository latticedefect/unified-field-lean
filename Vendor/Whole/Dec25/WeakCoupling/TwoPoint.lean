import Mathlib

/-!
# First order at one end and convexity of the top do not bound the ratio there

The kernels `K t = [[D e^{ts}, b], [b, D e^{-ts}]]`, `0 < b < D`, on two points: symmetric, positive entries, positive definite. Read `t = 1 - u`: `t = 0` is
the uniform end of the path and `t = 1` the bond-moved end.

* `mulVec_top`, `mulVec_sec`: the eigenvalues are `D cosh(ts) ± √(D² sinh²(ts) + b²)`.
* `first_order_top`, `first_order_sec`: at `t = 0` the derivative of the kernel has form `0` in both eigenvectors, as `moveE ω m 1` has in the vacuum and in
  a state on a simple level (`FirstOrder.lean`).
* `convexOn_log_top`: `log` of the top eigenvalue is convex in `t`.
* **`first_order_and_convexity_do_not_suffice`**: for every `ε` there is such a path whose ratio is below `ε` at `t = 1` and above `1 - ε` at `t = 0`.

So a gap at the bond-moved end, a vanishing first order at the uniform end and convexity of the top do not together give a gap at the uniform end. This is a
statement about two-point kernels, not about the lattice theory.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling.TwoPoint

open Matrix

variable (D b s : ℝ)

/-- The two-point kernel. -/
def K (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![D * Real.exp (t * s), b; b, D * Real.exp (-(t * s))]

/-- Its derivative at `t = 0`. -/
def K' : Matrix (Fin 2) (Fin 2) ℝ := !![D * s, 0; 0, -(D * s)]

/-- The root. -/
def R (t : ℝ) : ℝ := Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2)

/-- The top eigenvalue. -/
def top (t : ℝ) : ℝ := D * Real.cosh (t * s) + R D b s t

/-- The second eigenvalue. -/
def sec (t : ℝ) : ℝ := D * Real.cosh (t * s) - R D b s t

theorem R_sq (t : ℝ) : R D b s t ^ 2 = (D * Real.sinh (t * s)) ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

theorem K_eq (t : ℝ) : K D b s t = !![D * Real.cosh (t * s) + D * Real.sinh (t * s), b; b, D * Real.cosh (t * s) - D * Real.sinh (t * s)] := by
  unfold K
  rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh, mul_add, mul_sub]

variable {D b s}

theorem R_pos (hb : 0 < b) (t : ℝ) : 0 < R D b s t := Real.sqrt_pos.2 (by positivity)

/-- The eigenvector of the top. -/
theorem mulVec_top (t : ℝ) : K D b s t *ᵥ ![D * Real.sinh (t * s) + R D b s t, b] = top D b s t • ![D * Real.sinh (t * s) + R D b s t, b] := by
  have h := R_sq D b s t
  rw [K_eq]; unfold top
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -h
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The eigenvector of the second. -/
theorem mulVec_sec (t : ℝ) : K D b s t *ᵥ ![D * Real.sinh (t * s) - R D b s t, b] = sec D b s t • ![D * Real.sinh (t * s) - R D b s t, b] := by
  have h := R_sq D b s t
  rw [K_eq]; unfold sec
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -h
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The product of the eigenvalues does not move. -/
theorem top_mul_sec (t : ℝ) : top D b s t * sec D b s t = D ^ 2 - b ^ 2 := by
  have h := R_sq D b s t
  have h2 := Real.cosh_sq (t * s)
  unfold top sec
  linear_combination -h + D ^ 2 * h2

theorem top_pos (hD : 0 < D) (hb : 0 < b) (t : ℝ) : 0 < top D b s t := add_pos (mul_pos hD (Real.cosh_pos _)) (R_pos hb t)

theorem sec_pos (hD : 0 < D) (hb : 0 < b) (hbD : b < D) (t : ℝ) : 0 < sec D b s t := by
  have h1 : 0 < top D b s t * sec D b s t := by rw [top_mul_sec]; nlinarith
  exact pos_of_mul_pos_right h1 (top_pos hD hb t).le

theorem K_hasDeriv (i j : Fin 2) : HasDerivAt (fun t => K D b s t i j) (K' D s i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * s) s 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
  have h2 := (h1.exp).const_mul D
  have h3 := (h1.neg.exp).const_mul D
  fin_cases i <;> fin_cases j
  · simpa [K, K'] using h2
  · simpa [K, K'] using hasDerivAt_const (0 : ℝ) b
  · simpa [K, K'] using hasDerivAt_const (0 : ℝ) b
  · simpa [K, K'] using h3

/-- **At `t = 0` the first order vanishes in the top vector `(1, 1)`** -/
theorem first_order_top : K D b s 0 *ᵥ ![1, 1] = (D + b) • ![1, 1] ∧ ![1, 1] ⬝ᵥ (K' D s *ᵥ ![1, 1]) = 0 := by
  refine ⟨?_, by simp [K', Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  ext i; fin_cases i <;> simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **and in the second vector `(1, -1)`.** -/
theorem first_order_sec : K D b s 0 *ᵥ ![1, -1] = (D - b) • ![1, -1] ∧ ![1, -1] ⬝ᵥ (K' D s *ᵥ ![1, -1]) = 0 := by
  refine ⟨?_, by simp [K', Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  ext i; fin_cases i <;> simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `y / √(y² + b²)` grows with `y`. -/
theorem mono_ratio (hb : 0 < b) : Monotone fun y : ℝ => y / Real.sqrt (y ^ 2 + b ^ 2) := by
  have e : ∀ y : ℝ, y / Real.sqrt (y ^ 2 + b ^ 2) = Real.sin (Real.arctan (y / b)) := fun y => by
    have h1 : Real.sqrt (y ^ 2 + b ^ 2) = b * Real.sqrt (1 + (y / b) ^ 2) := by
      rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]; congr 1; field_simp; ring
    rw [Real.sin_arctan, h1]
    have : Real.sqrt (1 + (y / b) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  intro x y hxy
  show x / _ ≤ y / _
  rw [e, e]
  exact Real.strictMonoOn_sin.monotoneOn ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩ (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hxy hb.le))

theorem hasDerivAt_log_top (hD : 0 < D) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun t => Real.log (top D b s t)) (s * (D * Real.sinh (t * s) / Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * s) s t := by simpa using (hasDerivAt_id t).mul_const s
  have hc := (h1.cosh).const_mul D
  have hsh := (h1.sinh).const_mul D
  have hq : HasDerivAt (fun t : ℝ => (D * Real.sinh (t * s)) ^ 2 + b ^ 2) (2 * (D * Real.sinh (t * s)) * (D * (Real.cosh (t * s) * s))) t :=
    ((hsh.pow 2).add_const (b ^ 2)).congr_deriv (by push_cast; ring)
  have hR : HasDerivAt (fun t : ℝ => Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2)) _ t := hq.sqrt (by positivity)
  have hRp : 0 < Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2) := R_pos (D := D) (s := s) hb t
  have hT : 0 < D * Real.cosh (t * s) + Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2) := top_pos hD hb t
  have h2 : HasDerivAt (fun t => Real.log (top D b s t)) _ t := (hc.add hR).log hT.ne'
  refine h2.congr_deriv ?_
  show (D * (Real.sinh (t * s) * s) + 2 * (D * Real.sinh (t * s)) * (D * (Real.cosh (t * s) * s)) /
      (2 * Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2))) / (D * Real.cosh (t * s) + Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2)) = _
  set Q := Real.sqrt ((D * Real.sinh (t * s)) ^ 2 + b ^ 2)
  have hQ := hRp.ne'
  have hT' := hT.ne'
  rw [div_eq_iff hT']
  field_simp
  ring

/-- **The logarithm of the top eigenvalue is convex along the path.** -/
theorem convexOn_log_top (hD : 0 < D) (hb : 0 < b) (hs : 0 < s) : ConvexOn ℝ Set.univ fun t => Real.log (top D b s t) := by
  have hd := fun t => hasDerivAt_log_top (s := s) hD hb t
  refine Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) ?_
  rw [show deriv (fun t => Real.log (top D b s t)) = _ from funext fun t => (hd t).deriv]
  intro x y hxy
  refine mul_le_mul_of_nonneg_left (mono_ratio hb ?_) hs.le
  exact mul_le_mul_of_nonneg_left (Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_right hxy hs.le)) hD.le

/-- **First order at one end and convexity do not suffice.** For every `0 < ε < 1` there are `0 < b < D` and `s > 0` such that along `K t` the kernels are
symmetric with positive entries and positive eigenvalues `top > sec`, the first order vanishes at `t = 0` in both eigenvectors, `log top` is convex, the
ratio at `t = 1` is below `ε`, and the ratio at `t = 0` is above `1 - ε`. -/
theorem first_order_and_convexity_do_not_suffice {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ D b s : ℝ, 0 < b ∧ b < D ∧ 0 < s ∧
      (∀ t, (K D b s t).IsSymm ∧ (∀ i j, 0 < K D b s t i j) ∧ 0 < sec D b s t ∧ sec D b s t < top D b s t) ∧
      ![1, 1] ⬝ᵥ (K' D s *ᵥ ![1, 1]) = 0 ∧ ![1, -1] ⬝ᵥ (K' D s *ᵥ ![1, -1]) = 0 ∧
      ConvexOn ℝ Set.univ (fun t => Real.log (top D b s t)) ∧
      sec D b s 1 / top D b s 1 < ε ∧ 1 - ε < sec D b s 0 / top D b s 0 := by
  have hb : 0 < ε / 4 := by positivity
  have hs : 0 < 2 / ε := by positivity
  refine ⟨1, ε / 4, 2 / ε, hb, by linarith, hs, fun t => ⟨?_, ?_, sec_pos one_pos hb (by linarith) t, ?_⟩, first_order_top (b := 0).2, first_order_sec (b := 0).2,
    convexOn_log_top one_pos hb hs, ?_, ?_⟩
  · unfold K; ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; unfold K
    fin_cases i <;> fin_cases j <;> simp <;> first | positivity | linarith
  · have := R_pos (D := 1) (s := 2 / ε) hb t
    unfold sec top; linarith
  · have hT := top_pos (D := 1) (s := 2 / ε) one_pos hb 1
    have hprod := top_mul_sec (D := 1) (b := ε / 4) (s := 2 / ε) 1
    have hcosh : 1 / ε < Real.cosh (2 / ε) := by
      have h1 := Real.add_one_le_exp (2 / ε)
      have h2 := Real.exp_pos (-(2 / ε))
      rw [Real.cosh_eq]
      have : 2 / ε = 2 * (1 / ε) := by ring
      linarith
    have hTlow : 1 / ε < top 1 (ε / 4) (2 / ε) 1 := by
      have := R_pos (D := 1) (s := 2 / ε) hb 1
      unfold top; rw [one_mul, one_mul]; linarith
    have hinv : 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
    rw [div_lt_iff₀ hT]
    have h3 : 1 < ε * top 1 (ε / 4) (2 / ε) 1 := by rw [div_lt_iff₀ hε] at hTlow; linarith
    have h4 : sec 1 (ε / 4) (2 / ε) 1 < 1 := by
      have h5 : 1 < top 1 (ε / 4) (2 / ε) 1 := hinv.trans hTlow
      by_contra hcon; push Not at hcon
      nlinarith [sq_nonneg (ε / 4)]
    linarith
  · have hR0 : R 1 (ε / 4) (2 / ε) 0 = ε / 4 := by unfold R; simp [Real.sqrt_sq hb.le]
    have h1 : top 1 (ε / 4) (2 / ε) 0 = 1 + ε / 4 := by unfold top; rw [hR0]; simp
    have h2 : sec 1 (ε / 4) (2 / ε) 0 = 1 - ε / 4 := by unfold sec; rw [hR0]; simp
    rw [h1, h2, lt_div_iff₀ (by linarith)]
    nlinarith

end RH.WeakCoupling.TwoPoint

#print axioms RH.WeakCoupling.TwoPoint.convexOn_log_top
#print axioms RH.WeakCoupling.TwoPoint.first_order_and_convexity_do_not_suffice
