import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Metric
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The coframe is the left-invariant coframe of `SU(2)`

`euler x` is the element `e^(iφσ₃/2) e^(iθσ₁/2) e^(iψσ₃/2)` of `SU(2)` with Euler angles `(θ, φ, ψ) = (x₁, x₂, x₃)`.

* `euler_mem`: it is in `SU(2)`.
* `euler_maurerCartan`: `U⁻¹ dU = (i/2)(σ¹ τ₁ − σ² τ₂ + σ³ τ₃)`, `τ` the Pauli matrices, `σⁱ` the rows of `coframe`.
* `euler_left`: the same for `g U` with `g` constant: the forms are left-invariant.

On the proof path: the metric `bianchiNine` is the homogeneous metric on `ℝ × SU(2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw RH.GravityLaw.Calculus
open Complex (I)
open scoped BigOperators Topology Matrix

/-- The element of `SU(2)` with the Euler angles `(θ, φ, ψ) = (x₁, x₂, x₃)`. -/
def euler (x : Coord 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (x 1 / 2) * Complex.exp (I * ((x 2 + x 3) / 2)), I * Complex.sin (x 1 / 2) * Complex.exp (I * ((x 2 - x 3) / 2));
    I * Complex.sin (x 1 / 2) * Complex.exp (-(I * ((x 2 - x 3) / 2))), Complex.cos (x 1 / 2) * Complex.exp (-(I * ((x 2 + x 3) / 2)))]

/-- The form `(i/2)(σ¹ τ₁ − σ² τ₂ + σ³ τ₃)` along the `k`-th coordinate. -/
def eulerForm (x : Coord 4) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I / 2) • !![(coframe x 3 k : ℂ), coframe x 1 k + I * coframe x 2 k; coframe x 1 k - I * coframe x 2 k, -(coframe x 3 k : ℂ)]

theorem euler_det (x : Coord 4) : (euler x).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [euler, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 := h1 (I * ((x 2 + x 3) / 2))
  have h3 := h1 (I * ((x 2 - x 3) / 2))
  have h4 := Complex.sin_sq_add_cos_sq (x 1 / 2)
  linear_combination Complex.cos (x 1 / 2) ^ 2 * h2 - I ^ 2 * Complex.sin (x 1 / 2) ^ 2 * h3 + h4 -
    Complex.sin (x 1 / 2) ^ 2 * Complex.I_sq

theorem euler_mem (x : Coord 4) : euler x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, euler_det x⟩
  have two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have hs : (starRingEnd ℂ) (Complex.sin (x 1 / 2)) = Complex.sin (x 1 / 2) := by rw [← Complex.sin_conj]; simp [two]
  have hc : (starRingEnd ℂ) (Complex.cos (x 1 / 2)) = Complex.cos (x 1 / 2) := by rw [← Complex.cos_conj]; simp [two]
  have he : ∀ r : ℂ, (starRingEnd ℂ) r = r → (starRingEnd ℂ) (Complex.exp (I * r)) = Complex.exp (-(I * r)) := fun r hr => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, hr, neg_mul]
  have he' : ∀ r : ℂ, (starRingEnd ℂ) r = r → (starRingEnd ℂ) (Complex.exp (-(I * r))) = Complex.exp (I * r) := fun r hr => by
    rw [← he r hr, Complex.conj_conj]
  have hp : (starRingEnd ℂ) (((x 2 : ℂ) + x 3) / 2) = (x 2 + x 3) / 2 := by simp [two]
  have hm : (starRingEnd ℂ) (((x 2 : ℂ) - x 3) / 2) = (x 2 - x 3) / 2 := by simp [two]
  have h1 : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 := h1 (I * ((x 2 + x 3) / 2))
  have h3 := h1 (I * ((x 2 - x 3) / 2))
  have h4 := Complex.sin_sq_add_cos_sq (x 1 / 2)
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (euler x) =
      !![Complex.cos (x 1 / 2) * Complex.exp (-(I * ((x 2 + x 3) / 2))),
          -I * Complex.sin (x 1 / 2) * Complex.exp (I * ((x 2 - x 3) / 2));
        -I * Complex.sin (x 1 / 2) * Complex.exp (-(I * ((x 2 - x 3) / 2))),
          Complex.cos (x 1 / 2) * Complex.exp (I * ((x 2 + x 3) / 2))] := by
    ext i j
    rw [Matrix.star_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [euler, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, RCLike.star_def, map_mul, hs, hc, he _ hp, he _ hm, he' _ hp, he' _ hm, Complex.conj_I]
  rw [hstar, euler, Matrix.mul_fin_two, Matrix.one_fin_two]
  generalize Complex.exp (I * ((x 2 + x 3) / 2)) = p at *
  generalize Complex.exp (-(I * ((x 2 + x 3) / 2))) = p' at *
  generalize Complex.exp (I * ((x 2 - x 3) / 2)) = q at *
  generalize Complex.exp (-(I * ((x 2 - x 3) / 2))) = q' at *
  generalize Complex.cos (x 1 / 2) = c at *
  generalize Complex.sin (x 1 / 2) = s at *
  have hI := Complex.I_sq
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one]
  · linear_combination c ^ 2 * h2 - I ^ 2 * s ^ 2 * h3 + h4 - s ^ 2 * hI
  · ring
  · ring
  · linear_combination c ^ 2 * h2 - I ^ 2 * s ^ 2 * h3 + h4 - s ^ 2 * hI

/-- The partial derivative along a coordinate is the derivative of the function of that coordinate. -/
theorem coordPartial_of_hasDerivAt {F : Coord 4 → ℂ} {x : Coord 4} {k : Fin 4} {f : ℝ → ℂ} {f' : ℂ}
    (hF : DifferentiableAt ℝ F x) (hf : ∀ t, F (Function.update x k t) = f t) (h : HasDerivAt f f' (x k)) :
    coordPartial k F x = f' := by
  rw [coordPartial_eq_deriv_update hF, show (fun t => F (Function.update x k t)) = f from funext hf, h.deriv]

/-- The entries of `U`: `f(θ/2) e^(±i(φ ± ψ)/2)`. -/
theorem coordPartial_entry {g g' : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (g' z) z) (c₂ c₃ : ℂ) (x : Coord 4) (k : Fin 4) :
    coordPartial k (fun x : Coord 4 => g (x 1 / 2) * Complex.exp (c₂ * x 2 + c₃ * x 3)) x =
      ![0, g' (x 1 / 2) / 2 * Complex.exp (c₂ * x 2 + c₃ * x 3), g (x 1 / 2) * (c₂ * Complex.exp (c₂ * x 2 + c₃ * x 3)),
        g (x 1 / 2) * (c₃ * Complex.exp (c₂ * x 2 + c₃ * x 3))] k := by
  have hcoord : ∀ j : Fin 4, DifferentiableAt ℝ (fun x : Coord 4 => (x j : ℂ)) x := fun j =>
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_apply j x)
  have hF : DifferentiableAt ℝ (fun x : Coord 4 => g (x 1 / 2) * Complex.exp (c₂ * x 2 + c₃ * x 3)) x := by
    have h0 : DifferentiableAt ℝ (fun x : Coord 4 => ((x 1 : ℂ) / 2)) x := by
      simpa only [div_eq_mul_inv] using (hcoord 1).mul_const (2⁻¹ : ℂ)
    have h1 : DifferentiableAt ℝ (fun x : Coord 4 => g ((x 1 : ℂ) / 2)) x :=
      ((hg ((x 1 : ℂ) / 2)).differentiableAt.restrictScalars ℝ).comp x h0
    exact h1.mul (((hcoord 2).const_mul c₂).add ((hcoord 3).const_mul c₃)).cexp
  have hof : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => Complex.ofRealCLM.hasDerivAt
  fin_cases k
  · refine coordPartial_of_hasDerivAt (f := fun _ => g (x 1 / 2) * Complex.exp (c₂ * x 2 + c₃ * x 3)) hF (fun t => ?_)
      (hasDerivAt_const _ _)
    simp
  · refine coordPartial_of_hasDerivAt (f := fun t => g (t / 2) * Complex.exp (c₂ * x 2 + c₃ * x 3)) hF (fun t => ?_) ?_
    · simp
    · have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ) / 2)) (1 / 2) (x 1) := (hof _).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => g ((t : ℂ) / 2)) (g' (x 1 / 2) * (1 / 2)) (x 1) := (hg _).comp (x 1) h1
      refine (h2.mul_const _).congr_deriv ?_
      show _ = g' (x 1 / 2) / 2 * Complex.exp (c₂ * x 2 + c₃ * x 3)
      ring
  · refine coordPartial_of_hasDerivAt (f := fun t => g (x 1 / 2) * Complex.exp (c₂ * t + c₃ * x 3)) hF (fun t => ?_) ?_
    · simp
    · refine (((((hof (x 2)).const_mul c₂).add_const (c₃ * x 3)).cexp).const_mul _).congr_deriv ?_
      show _ = g (x 1 / 2) * (c₂ * Complex.exp (c₂ * x 2 + c₃ * x 3))
      ring
  · refine coordPartial_of_hasDerivAt (f := fun t => g (x 1 / 2) * Complex.exp (c₂ * x 2 + c₃ * t)) hF (fun t => ?_) ?_
    · simp
    · refine (((((hof (x 3)).const_mul c₃).const_add (c₂ * x 2)).cexp).const_mul _).congr_deriv ?_
      show _ = g (x 1 / 2) * (c₃ * Complex.exp (c₂ * x 2 + c₃ * x 3))
      ring

/-- **The coframe is the Maurer–Cartan form of `SU(2)`**: `∂_k U = U · (i/2)(σ¹ τ₁ − σ² τ₂ + σ³ τ₃)_k`. -/
theorem euler_maurerCartan (x : Coord 4) (k : Fin 4) (i j : Fin 2) :
    coordPartial k (fun q => euler q i j) x = (euler x * eulerForm x k) i j := by
  have hcos : ∀ z : ℂ, HasDerivAt Complex.cos (-Complex.sin z) z := Complex.hasDerivAt_cos
  have hsin : ∀ z : ℂ, HasDerivAt (fun z => I * Complex.sin z) (I * Complex.cos z) z := fun z =>
    (Complex.hasDerivAt_sin z).const_mul I
  have e00 : (fun q => euler q 0 0) = fun q : Coord 4 => Complex.cos (q 1 / 2) * Complex.exp (I / 2 * q 2 + I / 2 * q 3) := by
    funext q; show Complex.cos (q 1 / 2) * Complex.exp _ = _; congr 2; ring
  have e01 : (fun q => euler q 0 1) =
      fun q : Coord 4 => (fun z => I * Complex.sin z) (q 1 / 2) * Complex.exp (I / 2 * q 2 + -(I / 2) * q 3) := by
    funext q; show I * Complex.sin (q 1 / 2) * Complex.exp _ = _; congr 2; ring
  have e10 : (fun q => euler q 1 0) =
      fun q : Coord 4 => (fun z => I * Complex.sin z) (q 1 / 2) * Complex.exp (-(I / 2) * q 2 + I / 2 * q 3) := by
    funext q; show I * Complex.sin (q 1 / 2) * Complex.exp _ = _; congr 2; ring
  have e11 : (fun q => euler q 1 1) =
      fun q : Coord 4 => Complex.cos (q 1 / 2) * Complex.exp (-(I / 2) * q 2 + -(I / 2) * q 3) := by
    funext q; show Complex.cos (q 1 / 2) * Complex.exp _ = _; congr 2; ring
  -- `U` at the point, in `P = e^(iφ/2)`, `Q = e^(iψ/2)`
  have hP : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have q1 := hP (I / 2 * x 2)
  have q2 := hP (I / 2 * x 3)
  have hcq : (Real.cos (x 3) : ℂ) + I * Real.sin (x 3) = Complex.exp (I / 2 * x 3) ^ 2 := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm I, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  have hcq' : (Real.cos (x 3) : ℂ) - I * Real.sin (x 3) = Complex.exp (-(I / 2 * x 3)) ^ 2 := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm I, Complex.cos_sub_sin_I]
    congr 1; push_cast; ring
  have hc1 : (Real.cos (x 1) : ℂ) = Complex.cos (x 1 / 2) ^ 2 - Complex.sin (x 1 / 2) ^ 2 := by
    rw [Complex.ofReal_cos, ← Complex.cos_two_mul']; congr 1; ring
  have hs1 : (Real.sin (x 1) : ℂ) = 2 * Complex.sin (x 1 / 2) * Complex.cos (x 1 / 2) := by
    rw [Complex.ofReal_sin, ← Complex.sin_two_mul]; congr 1; ring
  have hsc := Complex.sin_sq_add_cos_sq (x 1 / 2)
  have hI := Complex.I_sq
  have v00 : euler x 0 0 = _ := congrFun e00 x
  have v01 : euler x 0 1 = _ := congrFun e01 x
  have v10 : euler x 1 0 = _ := congrFun e10 x
  have v11 : euler x 1 1 = _ := congrFun e11 x
  beta_reduce at v00 v01 v10 v11
  -- the form in `s = sin (θ/2)`, `c = cos (θ/2)` and `q = e^(iψ/2)`
  have m00 : ∀ k, eulerForm x k 0 0 = I / 2 * ![0, 0, Complex.cos (x 1 / 2) ^ 2 - Complex.sin (x 1 / 2) ^ 2, 1] k := by
    intro k; fin_cases k <;> simp [eulerForm, coframe, ← hc1]
  have m11 : ∀ k, eulerForm x k 1 1 = I / 2 * -![0, 0, Complex.cos (x 1 / 2) ^ 2 - Complex.sin (x 1 / 2) ^ 2, 1] k := by
    intro k; fin_cases k <;> simp [eulerForm, coframe, ← hc1]
  have m01 : ∀ k, eulerForm x k 0 1 = I / 2 * ![0, Complex.exp (-(I / 2 * x 3)) ^ 2,
      I * (2 * Complex.sin (x 1 / 2) * Complex.cos (x 1 / 2)) * Complex.exp (-(I / 2 * x 3)) ^ 2, 0] k := by
    intro k
    rw [← hcq', ← hs1]
    show I / 2 * ((coframe x 1 k : ℂ) + I * coframe x 2 k) = _
    fin_cases k
    · simp [coframe]
    · show I / 2 * ((Real.cos (x 3) : ℂ) + I * ((-Real.sin (x 3) : ℝ) : ℂ)) = I / 2 * (Real.cos (x 3) - I * Real.sin (x 3))
      push_cast; ring
    · show I / 2 * (((Real.sin (x 3) * Real.sin (x 1) : ℝ) : ℂ) + I * ((Real.cos (x 3) * Real.sin (x 1) : ℝ) : ℂ)) =
        I / 2 * (I * Real.sin (x 1) * (Real.cos (x 3) - I * Real.sin (x 3)))
      push_cast
      linear_combination (I / 2 * Complex.sin (x 1) * Complex.sin (x 3)) * hI
    · simp [coframe]
  have m10 : ∀ k, eulerForm x k 1 0 = I / 2 * ![0, Complex.exp (I / 2 * x 3) ^ 2,
      -I * (2 * Complex.sin (x 1 / 2) * Complex.cos (x 1 / 2)) * Complex.exp (I / 2 * x 3) ^ 2, 0] k := by
    intro k
    rw [← hcq, ← hs1]
    show I / 2 * ((coframe x 1 k : ℂ) - I * coframe x 2 k) = _
    fin_cases k
    · simp [coframe]
    · show I / 2 * ((Real.cos (x 3) : ℂ) - I * ((-Real.sin (x 3) : ℝ) : ℂ)) = I / 2 * (Real.cos (x 3) + I * Real.sin (x 3))
      push_cast; ring
    · show I / 2 * (((Real.sin (x 3) * Real.sin (x 1) : ℝ) : ℂ) - I * ((Real.cos (x 3) * Real.sin (x 1) : ℝ) : ℂ)) =
        I / 2 * (-I * Real.sin (x 1) * (Real.cos (x 3) + I * Real.sin (x 3)))
      push_cast
      linear_combination (I / 2 * Complex.sin (x 1) * Complex.sin (x 3)) * hI
    · simp [coframe]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have n2 : Complex.exp (-(I / 2) * x 2) = Complex.exp (-(I / 2 * x 2)) := by rw [neg_mul]
  have n3 : Complex.exp (-(I / 2) * x 3) = Complex.exp (-(I / 2 * x 3)) := by rw [neg_mul]
  have dI : ∀ a : ℂ, HasDerivAt (fun z => I * Complex.sin z) (I * Complex.cos a) a := hsin
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [e00, coordPartial_entry hcos, v00, v01, m00, m10, Complex.exp_add, Complex.exp_add, n3]
    generalize Complex.exp (I / 2 * x 2) = p at *
    generalize Complex.exp (I / 2 * x 3) = q at *
    generalize Complex.exp (-(I / 2 * x 3)) = q' at *
    generalize Complex.cos (x 1 / 2) = c at *
    generalize Complex.sin (x 1 / 2) = s at *
    fin_cases k
    · simp
    · show -s / 2 * (p * q) = c * (p * q) * (I / 2 * 0) + I * s * (p * q') * (I / 2 * q ^ 2)
      linear_combination -(I ^ 2 / 2) * s * p * q * q2 - 1 / 2 * s * p * q * hI
    · show c * (I / 2 * (p * q)) = c * (p * q) * (I / 2 * (c ^ 2 - s ^ 2)) + I * s * (p * q') * (I / 2 * (-I * (2 * s * c) * q ^ 2))
      linear_combination I / 2 * c * p * q * (2 * I ^ 2 * s ^ 2) * q2 + I / 2 * c * p * q * (2 * s ^ 2) * hI -
        I / 2 * c * p * q * hsc
    · show c * (I / 2 * (p * q)) = c * (p * q) * (I / 2 * 1) + I * s * (p * q') * (I / 2 * 0)
      ring
  · rw [e01, coordPartial_entry dI, v00, v01, m01, m11, Complex.exp_add, Complex.exp_add, n3]
    generalize Complex.exp (I / 2 * x 2) = p at *
    generalize Complex.exp (I / 2 * x 3) = q at *
    generalize Complex.exp (-(I / 2 * x 3)) = q' at *
    generalize Complex.cos (x 1 / 2) = c at *
    generalize Complex.sin (x 1 / 2) = s at *
    fin_cases k
    · simp
    · show I * c / 2 * (p * q') = c * (p * q) * (I / 2 * q' ^ 2) + I * s * (p * q') * (I / 2 * -0)
      linear_combination -(I / 2) * c * p * q' * q2
    · show I * s * (I / 2 * (p * q')) = c * (p * q) * (I / 2 * (I * (2 * s * c) * q' ^ 2)) +
        I * s * (p * q') * (I / 2 * -(c ^ 2 - s ^ 2))
      linear_combination -(2 * c ^ 2) * (I / 2 * I * s * p * q') * q2 - I / 2 * I * s * p * q' * hsc
    · show I * s * (-(I / 2) * (p * q')) = c * (p * q) * (I / 2 * 0) + I * s * (p * q') * (I / 2 * -1)
      ring
  · rw [e10, coordPartial_entry dI, v10, v11, m00, m10, Complex.exp_add, Complex.exp_add, n2, n3]
    generalize Complex.exp (-(I / 2 * x 2)) = p' at *
    generalize Complex.exp (I / 2 * x 3) = q at *
    generalize Complex.exp (-(I / 2 * x 3)) = q' at *
    generalize Complex.cos (x 1 / 2) = c at *
    generalize Complex.sin (x 1 / 2) = s at *
    fin_cases k
    · simp
    · show I * c / 2 * (p' * q) = I * s * (p' * q) * (I / 2 * 0) + c * (p' * q') * (I / 2 * q ^ 2)
      linear_combination -(I / 2) * c * p' * q * q2
    · show I * s * (-(I / 2) * (p' * q)) = I * s * (p' * q) * (I / 2 * (c ^ 2 - s ^ 2)) +
        c * (p' * q') * (I / 2 * (-I * (2 * s * c) * q ^ 2))
      linear_combination 2 * c ^ 2 * (I / 2 * I * s * p' * q) * q2 + I / 2 * I * s * p' * q * hsc
    · show I * s * (I / 2 * (p' * q)) = I * s * (p' * q) * (I / 2 * 1) + c * (p' * q') * (I / 2 * 0)
      ring
  · rw [e11, coordPartial_entry hcos, v10, v11, m01, m11, Complex.exp_add, Complex.exp_add, n2, n3]
    generalize Complex.exp (-(I / 2 * x 2)) = p' at *
    generalize Complex.exp (I / 2 * x 3) = q at *
    generalize Complex.exp (-(I / 2 * x 3)) = q' at *
    generalize Complex.cos (x 1 / 2) = c at *
    generalize Complex.sin (x 1 / 2) = s at *
    fin_cases k
    · simp
    · show -s / 2 * (p' * q') = I * s * (p' * q) * (I / 2 * q' ^ 2) + c * (p' * q') * (I / 2 * -0)
      linear_combination -(I ^ 2 / 2) * s * p' * q' * q2 - 1 / 2 * s * p' * q' * hI
    · show c * (-(I / 2) * (p' * q')) = I * s * (p' * q) * (I / 2 * (I * (2 * s * c) * q' ^ 2)) +
        c * (p' * q') * (I / 2 * -(c ^ 2 - s ^ 2))
      linear_combination -(2 * I ^ 2 * s ^ 2) * (I / 2 * c * p' * q') * q2 - 2 * s ^ 2 * (I / 2 * c * p' * q') * hI +
        I / 2 * c * p' * q' * hsc
    · show c * (-(I / 2) * (p' * q')) = I * s * (p' * q) * (I / 2 * 0) + c * (p' * q') * (I / 2 * -1)
      ring

/-- **The forms are left-invariant**: `g U`, `g` a constant matrix, has the same Maurer–Cartan form. -/
theorem euler_left (g : Matrix (Fin 2) (Fin 2) ℂ) (x : Coord 4) (k : Fin 4) (i j : Fin 2) :
    coordPartial k (fun q => (g * euler q) i j) x = (g * euler x * eulerForm x k) i j := by
  have hd : ∀ a b, DifferentiableAt ℝ (fun q => euler q a b) x := by
    intro a b
    have hcoord : ∀ j : Fin 4, DifferentiableAt ℝ (fun x : Coord 4 => (x j : ℂ)) x := fun j =>
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_apply j x)
    have h1 := hcoord 1
    have h2 := hcoord 2
    have h3 := hcoord 3
    have half : ∀ {f : Coord 4 → ℂ}, DifferentiableAt ℝ f x → DifferentiableAt ℝ (fun x => f x / 2) x := fun hf => by
      simpa only [div_eq_mul_inv] using hf.mul_const (2⁻¹ : ℂ)
    have hs : DifferentiableAt ℝ (fun x : Coord 4 => Complex.sin ((x 1 : ℂ) / 2)) x :=
      ((Complex.differentiable_sin _).restrictScalars ℝ).comp x (half h1)
    have hc : DifferentiableAt ℝ (fun x : Coord 4 => Complex.cos ((x 1 : ℂ) / 2)) x :=
      ((Complex.differentiable_cos _).restrictScalars ℝ).comp x (half h1)
    have hp : DifferentiableAt ℝ (fun x : Coord 4 => I * (((x 2 : ℂ) + x 3) / 2)) x :=
      (half (h2.fun_add h3)).const_mul I
    have hm : DifferentiableAt ℝ (fun x : Coord 4 => I * (((x 2 : ℂ) - x 3) / 2)) x :=
      (half (h2.fun_sub h3)).const_mul I
    fin_cases a <;> fin_cases b
    · exact hc.mul hp.cexp
    · exact (hs.const_mul I).mul hm.cexp
    · exact (hs.const_mul I).mul hm.neg.cexp
    · exact hc.mul hp.neg.cexp
  have e : (fun q => (g * euler q) i j) = fun q => ∑ a, g i a • euler q a j := by
    funext q; simp only [Matrix.mul_apply, smul_eq_mul]
  rw [e, coordPartial_sum (F := fun a q => g i a • euler q a j) _ fun a _ => (hd a j).fun_const_smul (g i a), mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← euler_maurerCartan]
  have h1 := (hd a j).hasFDerivAt.fun_const_smul (g i a)
  show fderiv ℝ (fun q => g i a • euler q a j) x _ = _
  rw [h1.fderiv]
  rfl

end RH.GravityLaw.BianchiNine
