import Vendor.Whole.Dec24.GravityLaw.KerrWave.Join
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The static waves of the Kerr metric for `l = 0, 1, 2, …`

`legendre l` is the `l`-th derivative of `(X² − 1)^l`, which solves Legendre's equation (`legendre_ode`). The function
`staticWave M a l = legendre l ((r − M)/√(M² − a²)) · legendre l (cos θ)` solves the wave equation of the Kerr metric on the whole
Boyer–Lindquist domain and its Casimir eigenvalue is `l(l + 1) = −lap 2 (l + 1)` (`staticWave_solves`).

On the proof path: the separation constants `l(l + 1)` occur, for the full equation and not its near region, so the relation with
`s(1 − s)` is not about an empty set of waves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter RH.KerrComplexTime
open scoped Topology
open RH.SelbergHalf (lap)
open Polynomial (X derivative)

/-- The `l`-th derivative of `(X² − 1)^l`. -/
def legendre (l : ℕ) : Polynomial ℝ := derivative^[l] ((X ^ 2 - 1) ^ l)

theorem iterate_mul (f : Polynomial ℝ) (n : ℕ) : derivative^[n + 1] ((X ^ 2 - 1) * derivative f) =
    (X ^ 2 - 1) * derivative^[n + 2] f + 2 * ((n : Polynomial ℝ) + 1) * X * derivative^[n + 1] f +
      ((n : Polynomial ℝ) + 1) * (n : Polynomial ℝ) * derivative^[n] f := by
  have hC : (Polynomial.C (2 : ℝ)) = 2 := map_ofNat Polynomial.C 2
  induction n with
  | zero => simp [Polynomial.derivative_mul]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.iterate_succ_apply', Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_natCast,
      Polynomial.derivative_ofNat]
    push_cast
    simp [hC]
    ring

theorem iterate_X_mul (f : Polynomial ℝ) (n : ℕ) :
    derivative^[n + 1] (X * f) = X * derivative^[n + 1] f + ((n : Polynomial ℝ) + 1) * derivative^[n] f := by
  induction n with
  | zero => simp [Polynomial.derivative_mul]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.iterate_succ_apply', Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_natCast]
    push_cast
    ring

/-- **Legendre's equation**: `((X² − 1) P')' = l(l + 1) P`. -/
theorem legendre_ode (l : ℕ) :
    derivative ((X ^ 2 - 1) * derivative (legendre l)) = (l : Polynomial ℝ) * ((l : Polynomial ℝ) + 1) * legendre l := by
  have h0 : (X ^ 2 - 1) * derivative ((X ^ 2 - 1 : Polynomial ℝ) ^ l) = Polynomial.C (2 * (l : ℝ)) * (X * (X ^ 2 - 1) ^ l) := by
    cases l with
    | zero => simp
    | succ k =>
      rw [Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one]
      simp
      ring
  have h1 := congrArg (derivative^[l + 1]) h0
  rw [iterate_mul, Polynomial.iterate_derivative_C_mul, iterate_X_mul] at h1
  have e1 : derivative (legendre l) = derivative^[l + 1] ((X ^ 2 - 1 : Polynomial ℝ) ^ l) := by
    rw [legendre, Function.iterate_succ_apply']
  have e2 : derivative (derivative^[l + 1] ((X ^ 2 - 1 : Polynomial ℝ) ^ l)) = derivative^[l + 2] ((X ^ 2 - 1 : Polynomial ℝ) ^ l) :=
    (Function.iterate_succ_apply' _ _ _).symm
  have hd : derivative (X ^ 2 - 1 : Polynomial ℝ) = 2 * X := by
    simp
    norm_num
  rw [e1, Polynomial.derivative_mul, e2, hd, legendre]
  simp only [Polynomial.C_mul, Polynomial.C_ofNat, map_natCast] at h1
  linear_combination h1

theorem legendre_ne_zero (l : ℕ) : legendre l ≠ 0 := by
  have hm : ((X ^ 2 - 1 : Polynomial ℝ) ^ l).Monic := by
    refine Polynomial.Monic.pow ?_ l
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℝ) (two_ne_zero)
  have hd : ((X ^ 2 - 1 : Polynomial ℝ) ^ l).natDegree = l + l := by
    rw [Polynomial.natDegree_pow]
    have : (X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (1 : ℝ))
    rw [this]; ring
  intro h0
  have h1 := congrArg (fun q => Polynomial.coeff q l) h0
  simp only [legendre, Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero] at h1
  rw [← hd, hm.coeff_natDegree, hd] at h1
  simp at h1

/-- A Legendre polynomial is nonzero at some point of any infinite set. -/
theorem legendre_exists_ne {A : Set ℝ} (hA : A.Infinite) (l : ℕ) : ∃ x ∈ A, (legendre l).eval x ≠ 0 := by
  by_contra hc
  push Not at hc
  exact legendre_ne_zero l (Polynomial.eq_zero_of_infinite_isRoot _ (hA.mono fun x hx => hc x hx))

theorem contDiff_legendre (l : ℕ) : ContDiff ℝ 2 fun x : ℝ => (legendre l).eval x := by
  simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (legendre l) 2

variable {M a : ℝ}

/-- The radial factor `P_l((r − M)/√(M² − a²))`. -/
def staticR (M a : ℝ) (l : ℕ) (r : ℝ) : ℂ := (((legendre l).eval ((r - M) / D M a) : ℝ) : ℂ)

/-- The angular factor `P_l(cos θ)`. -/
def staticS (l : ℕ) (θ : ℝ) : ℂ := (((legendre l).eval (Real.cos θ) : ℝ) : ℂ)

/-- `P_l((r − M)/√(M² − a²)) P_l(cos θ)` as a function of `(t, r, θ, φ)`. -/
def staticWave (M a : ℝ) (l : ℕ) : Coord 4 → ℂ := mode 0 0 (staticR M a l) (staticS l)

theorem contDiff_staticR (M a : ℝ) (l : ℕ) : ContDiff ℝ 2 (staticR M a l) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_legendre l).comp (by fun_prop))

theorem contDiff_staticS (l : ℕ) : ContDiff ℝ 2 (staticS l) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_legendre l).comp Real.contDiff_cos)

theorem ode_eval (l : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => (y ^ 2 - 1) * (derivative (legendre l)).eval y)
    (l * (l + 1) * (legendre l).eval x) x := by
  have h := ((X ^ 2 - 1) * derivative (legendre l)).hasDerivAt x
  rw [legendre_ode] at h
  simpa using h

/-- The radial equation with `K = l(l + 1)`. -/
theorem radialOp_staticR (h : SubExtremal M a) (l : ℕ) (r : ℝ) :
    radialOp M a 0 0 (staticR M a l) r = l * (l + 1) * staticR M a l r := by
  have hD := h.D_pos.ne'
  have hx : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r - M) / D M a) (1 / D M a) r := fun r =>
    ((hasDerivAt_id r).sub_const M).div_const _
  have d1 : deriv (staticR M a l) = fun r => (((derivative (legendre l)).eval ((r - M) / D M a) * (1 / D M a) : ℝ) : ℂ) := by
    funext r
    exact (((legendre l).hasDerivAt _).comp r (hx r)).ofReal_comp.deriv
  have e : (fun x : ℝ => (Del M a x : ℂ) * deriv (staticR M a l) x) = fun r : ℝ =>
      ((D M a * ((((r - M) / D M a) ^ 2 - 1) * (derivative (legendre l)).eval ((r - M) / D M a)) : ℝ) : ℂ) := by
    funext r
    rw [d1]
    have : Del M a r = D M a ^ 2 * (((r - M) / D M a) ^ 2 - 1) := by
      field_simp; unfold Del; linear_combination h.D_sq
    rw [this, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have d2 := (((ode_eval l ((r - M) / D M a)).comp r (hx r)).const_mul (D M a)).ofReal_comp
  rw [radialOp, e]
  have d3 := d2.deriv
  simp only [Function.comp_def] at d3
  rw [d3, staticR]
  have hD' : (D M a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  push_cast
  field_simp
  ring

/-- The angular equation with `K = l(l + 1)`. -/
theorem angularOp_staticS (a : ℝ) (l : ℕ) {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    angularOp a 0 0 (staticS l) θ = -(l * (l + 1)) * staticS l θ := by
  have d1 : deriv (staticS l) = fun θ => (((derivative (legendre l)).eval (Real.cos θ) * -Real.sin θ : ℝ) : ℂ) := by
    funext θ
    exact (((legendre l).hasDerivAt _).comp θ (Real.hasDerivAt_cos θ)).ofReal_comp.deriv
  have e : (fun x : ℝ => (Real.sin x : ℂ) * deriv (staticS l) x) = fun θ : ℝ =>
      (((Real.cos θ ^ 2 - 1) * (derivative (legendre l)).eval (Real.cos θ) : ℝ) : ℂ) := by
    funext θ
    rw [d1, ← Complex.ofReal_mul]
    congr 1
    linear_combination (-(derivative (legendre l)).eval (Real.cos θ)) * Real.sin_sq_add_cos_sq θ
  have d3 := ((ode_eval l (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).ofReal_comp.deriv
  simp only [Function.comp_def] at d3
  rw [angularOp, e, d3, staticS]
  have hs' : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  push_cast at *
  field_simp
  ring

/-- **For every `l` the Kerr metric has a static wave with Casimir eigenvalue `l(l + 1) = −lap 2 (l + 1)`**: `staticWave M a l` solves
`□Φ = 0` on the Boyer–Lindquist domain, its slice at each `θ` is an eigenfunction of the Casimir outside the outer horizon, and it is
not zero there. -/
theorem staticWave_solves (h : SubExtremal M a) (l : ℕ) :
    (∀ p ∈ kerrDomain M a, waveOpC (kerrBL M a) (staticWave M a l) p = 0) ∧
      (∀ θ : ℝ, ∀ u ∈ outside M a, cas (cms1 M a) (cms0 M a) (cmsm M a) (fun v => staticWave M a l (slice θ v)) u =
        -lap 2 (l + 1) * staticWave M a l (slice θ u)) ∧
      ∃ p ∈ kerrExterior M a, staticWave M a l p ≠ 0 := by
  have hR := contDiff_staticR M a l
  have hS := contDiff_staticS l
  refine ⟨fun p hp => ?_, fun θ u hu => ?_, ?_⟩
  · rw [staticWave, waveOpC_mode_eq_zero_iff hp hR.contDiffAt hS.contDiffAt, radialOp_staticR h, angularOp_staticS a l hp.2.2]
    ring
  · have e : (fun v => staticWave M a l (slice θ v)) = mode3 0 0 fun r => staticR M a l r * staticS l θ := by
      funext v; simp [staticWave, mode, mode3, slice]
    have hR' : ContDiff ℝ 2 fun r => staticR M a l r * staticS l θ := hR.mul contDiff_const
    have e' := congrFun e u
    have dc : ∀ x, deriv (fun r => staticR M a l r * staticS l θ) x = deriv (staticR M a l) x * staticS l θ := fun x =>
      deriv_mul_const (hR.differentiable (by norm_num) x) _
    have hrad : radialOp M a 0 0 (fun r => staticR M a l r * staticS l θ) (u 1) =
        radialOp M a 0 0 (staticR M a l) (u 1) * staticS l θ := by
      have hd : DifferentiableAt ℝ (fun x : ℝ => (Del M a x : ℂ) * deriv (staticR M a l) x) (u 1) :=
        (hasDerivAt_Del M a (u 1)).ofReal_comp.differentiableAt.fun_mul (differentiableAt_deriv hR.contDiffAt)
      simp only [radialOp, dc]
      simp only [← mul_assoc]
      rw [deriv_mul_const hd]
      ring
    rw [e, e', cas_cms_eq_nearOp h hu (contDiffAt_mode3 hR'.contDiffAt), nearOp_mode3 hR'.contDiffAt, mode3, mode3,
      ← radialOp_static h 0 _ hu, hrad, radialOp_staticR h, ← (casimir_eq_neg_lap_iff (l : ℂ) (l + 1)).2 (Or.inl rfl)]
    ring
  · obtain ⟨x, hx, hx0⟩ := legendre_exists_ne (Set.Ioi_infinite (1 : ℝ)) l
    obtain ⟨y, hy, hy0⟩ := legendre_exists_ne (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)) l
    have hD := h.D_pos
    have hx1 : (1 : ℝ) < x := hx
    refine ⟨![0, M + D M a * x, Real.arccos y, 0], ⟨?_, ?_⟩, ?_⟩
    · show rp M a < M + D M a * x
      unfold rp; nlinarith
    · show Real.sin (Real.arccos y) ≠ 0
      rw [Real.sin_arccos]
      exact (Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])).ne'
    · have e1 : D M a * x / D M a = x := mul_div_cancel_left₀ x hD.ne'
      simp [staticWave, mode, staticR, staticS, e1, Real.cos_arccos hy.1.le hy.2.le, hx0, hy0]

end RH.GravityLaw.KerrWave
