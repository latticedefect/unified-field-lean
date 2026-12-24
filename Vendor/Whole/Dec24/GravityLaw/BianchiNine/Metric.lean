import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Frame
import Vendor.Whole.Dec24.GravityLaw.Kasner.Bianchi

/-!
# The Bianchi IX metric and its Ricci tensor

`bianchiNine N b` is `−N(t)² dt² + ∑ e^(2 bᵢ(t)) (σⁱ)²` on `ℝ⁴`, coordinates `(t, θ, φ, ψ) = (x₀, x₁, x₂, x₃)`, with the forms
`σ¹ = cos ψ dθ + sin ψ sin θ dφ`, `σ² = −sin ψ dθ + cos ψ sin θ dφ`, `σ³ = dψ + cos θ dφ` of `SU(2)` in Euler angles.

* `maurerCartan`: `dσ¹ = −σ² ∧ σ³` and its cyclic images.
* `ricci_bianchiNine`: the Ricci tensor is `∑ R̂_{ab} σᵃ σᵇ` with `R̂` diagonal (`ricFrame`).

On the proof path: the spatial curvature of `SU(2)` gives the terms `e^(4 bᵢ)`, the walls of the billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Kasner (differentiableAt_deriv)
open Real (sin cos exp)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The forms and the metric -/

/-- The coframe `(dt, σ¹, σ², σ³)` in the coordinates `(t, θ, φ, ψ)`: row `a` is the `a`-th form. -/
def coframe (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, cos (x 3), sin (x 3) * sin (x 1), 0;
    0, -sin (x 3), cos (x 3) * sin (x 1), 0;
    0, 0, cos (x 1), 1]

/-- The dual frame: column `a` is the `a`-th vector field. -/
def frameVec (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, cos (x 3), -sin (x 3), 0;
    0, sin (x 3) / sin (x 1), cos (x 3) / sin (x 1), 0;
    0, -(sin (x 3) * cos (x 1)) / sin (x 1), -(cos (x 3) * cos (x 1)) / sin (x 1), 1]

/-- The components in the frame: `diag(−N², e^(2 b₀), e^(2 b₁), e^(2 b₂))`. -/
def frameMetric (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-N (x 0) ^ 2, 0, 0, 0;
    0, exp (2 * b 0 (x 0)), 0, 0;
    0, 0, exp (2 * b 1 (x 0)), 0;
    0, 0, 0, exp (2 * b 2 (x 0))]

/-- **The diagonal Bianchi IX metric** `−N² dt² + ∑ e^(2 bᵢ) (σⁱ)²`. -/
def bianchiNine (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : MetricField 4 :=
  fun x => (coframe x)ᵀ * frameMetric N b x * coframe x

/-- The quadratic form of the metric is `−N² dt² + ∑ e^(2 bᵢ) (σⁱ)²`. -/
theorem quad_bianchiNine (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x v : Coord 4) :
    quad (bianchiNine N b) x v = -N (x 0) ^ 2 * v 0 ^ 2 +
      exp (2 * b 0 (x 0)) * (cos (x 3) * v 1 + sin (x 3) * sin (x 1) * v 2) ^ 2 +
      exp (2 * b 1 (x 0)) * (-sin (x 3) * v 1 + cos (x 3) * sin (x 1) * v 2) ^ 2 +
      exp (2 * b 2 (x 0)) * (v 3 + cos (x 1) * v 2) ^ 2 := by
  simp only [quad, bianchiNine, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [coframe, frameMetric, dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_four]
  ring

theorem coframe_mul_frameVec {x : Coord 4} (h : sin (x 1) ≠ 0) : coframe x * frameVec x = 1 := by
  have hs := Real.sin_sq_add_cos_sq (x 3)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coframe, frameVec, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;>
    first | linear_combination hs | ring1

theorem det_coframe (x : Coord 4) : (coframe x).det = sin (x 1) := by
  have hs := Real.sin_sq_add_cos_sq (x 3)
  simp [coframe, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination sin (x 1) * hs

/-- The metric is Lorentzian where `N ≠ 0` and `sin θ ≠ 0`. -/
theorem bianchiNine_isLorentzianAt {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4} (hN : N (x 0) ≠ 0)
    (h : sin (x 1) ≠ 0) : IsLorentzianAt (bianchiNine N b) x := by
  have e : ∀ a : ℝ, exp (2 * a) = exp a ^ 2 := fun a => by rw [← Real.exp_nat_mul]; norm_num
  have h0 := Real.exp_ne_zero (b 0 (x 0))
  have h1 := Real.exp_ne_zero (b 1 (x 0))
  have h2 := Real.exp_ne_zero (b 2 (x 0))
  set Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal
    ![(N (x 0))⁻¹, (exp (b 0 (x 0)))⁻¹, (exp (b 1 (x 0)))⁻¹, (exp (b 2 (x 0)))⁻¹] with hQ
  have hE := coframe_mul_frameVec h
  refine ⟨?_, frameVec x * Q, 0, ?_, ?_⟩
  · have hD : (frameMetric N b x)ᵀ = frameMetric N b x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [frameMetric]
    show ((coframe x)ᵀ * frameMetric N b x * coframe x)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD, bianchiNine, mul_assoc]
  · rw [Matrix.det_mul]
    refine (Matrix.isUnit_det_of_left_inverse hE).mul ?_
    rw [isUnit_iff_ne_zero, hQ, Matrix.det_diagonal]
    simp [Fin.prod_univ_four, hN]
  · have hE' : (frameVec x)ᵀ * (coframe x)ᵀ = 1 := by rw [← Matrix.transpose_mul, hE, Matrix.transpose_one]
    calc (frameVec x * Q)ᵀ * bianchiNine N b x * (frameVec x * Q)
        = Qᵀ * ((frameVec x)ᵀ * (coframe x)ᵀ) * frameMetric N b x * (coframe x * frameVec x) * Q := by
          rw [Matrix.transpose_mul, bianchiNine]; noncomm_ring
      _ = Qᵀ * frameMetric N b x * Q := by rw [hE, hE']; noncomm_ring
      _ = _ := by
          rw [hQ]
          simp only [frameMetric, e]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Matrix.diagonal] <;> field_simp

/-! ## 2. The structure equations -/

theorem contDiff_coframe (a c : Fin 4) : ContDiff ℝ ⊤ fun q => coframe q a c := by
  fin_cases a <;> fin_cases c <;> simp [coframe] <;> fun_prop

theorem mdiff_frameVec {x : Coord 4} (h : sin (x 1) ≠ 0) : MDiff frameVec x := by
  intro a c
  fin_cases a <;> fin_cases c <;> simp [frameVec] <;> fun_prop (disch := exact h)

/-- The derivative of the coframe in each coordinate. -/
def coframeD (x : Coord 4) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, sin (x 3) * cos (x 1), 0; 0, 0, cos (x 3) * cos (x 1), 0; 0, 0, -sin (x 1), 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, -sin (x 3), cos (x 3) * sin (x 1), 0; 0, -cos (x 3), -sin (x 3) * sin (x 1), 0; 0, 0, 0, 0]]

theorem mpartial_coframe (x : Coord 4) (i : Fin 4) : mpartial i coframe x = coframeD x i := by
  have d1 : ∀ k, DifferentiableAt ℝ (fun q : Coord 4 => q k) x := fun k => differentiableAt_apply k x
  have hs : ∀ k, coordPartial i (fun q : Coord 4 => sin (q k)) x = if i = k then cos (x k) else 0 := fun k => by
    rw [coordPartial_coord_fun, Real.deriv_sin]
  have hc : ∀ k, coordPartial i (fun q : Coord 4 => cos (q k)) x = if i = k then -sin (x k) else 0 := fun k => by
    rw [coordPartial_coord_fun, Real.deriv_cos]
  have hss : coordPartial i (fun q : Coord 4 => sin (q 3) * sin (q 1)) x =
      (if i = 3 then cos (x 3) else 0) * sin (x 1) + sin (x 3) * (if i = 1 then cos (x 1) else 0) := by
    rw [coordPartial_mul (d1 3).sin (d1 1).sin, hs, hs]
  have hcs : coordPartial i (fun q : Coord 4 => cos (q 3) * sin (q 1)) x =
      (if i = 3 then -sin (x 3) else 0) * sin (x 1) + cos (x 3) * (if i = 1 then cos (x 1) else 0) := by
    rw [coordPartial_mul (d1 3).cos (d1 1).sin, hc, hs]
  have hns : coordPartial i (fun q : Coord 4 => -sin (q 3)) x = -if i = 3 then cos (x 3) else 0 := by
    rw [coordPartial_neg, hs]
  ext a c
  rw [mpartial_apply]
  fin_cases a <;> fin_cases c <;> simp [coframe, hss, hcs, hns, hc] <;> fin_cases i <;> simp [coframeD]

/-- The structure constants of `(dt, σ¹, σ², σ³)`: `dσᵃ = ½ C^a_{cd} σᶜ ∧ σᵈ`, `C^1_{23} = −1` and its cyclic images. -/
def su2 : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0], !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]]

/-- **The Maurer–Cartan equations** `dσ¹ = −σ² ∧ σ³`, `dσ² = −σ³ ∧ σ¹`, `dσ³ = −σ¹ ∧ σ²`. -/
theorem maurerCartan (x : Coord 4) (a i j : Fin 4) :
    mpartial i coframe x a j - mpartial j coframe x a i =
      ∑ c, ∑ d, su2 a c d * coframe x c i * coframe x d j := by
  have hs := Real.sin_sq_add_cos_sq (x 3)
  simp only [mpartial_coframe, Fin.sum_univ_four]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [coframeD, su2, coframe] <;>
    first | ring1 | linear_combination (sin (x 1)) * hs | linear_combination (-sin (x 1)) * hs

/-! ## 3. The connection -/

/-- The connection matrices of the metric in the frame, as functions of time. -/
def conn (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![deriv N t / N t, 0, 0, 0; 0, deriv (b 0) t, 0, 0; 0, 0, deriv (b 1) t, 0; 0, 0, 0, deriv (b 2) t],
    !![0, exp (2 * b 0 t) * deriv (b 0) t / N t ^ 2, 0, 0; deriv (b 0) t, 0, 0, 0;
      0, 0, 0, (exp (2 * b 0 t) - exp (2 * b 1 t) - exp (2 * b 2 t)) / (2 * exp (2 * b 1 t));
      0, 0, -(exp (2 * b 0 t) - exp (2 * b 1 t) - exp (2 * b 2 t)) / (2 * exp (2 * b 2 t)), 0],
    !![0, 0, exp (2 * b 1 t) * deriv (b 1) t / N t ^ 2, 0;
      0, 0, 0, -(exp (2 * b 1 t) - exp (2 * b 2 t) - exp (2 * b 0 t)) / (2 * exp (2 * b 0 t));
      deriv (b 1) t, 0, 0, 0;
      0, (exp (2 * b 1 t) - exp (2 * b 2 t) - exp (2 * b 0 t)) / (2 * exp (2 * b 2 t)), 0, 0],
    !![0, 0, 0, exp (2 * b 2 t) * deriv (b 2) t / N t ^ 2;
      0, 0, (exp (2 * b 2 t) - exp (2 * b 0 t) - exp (2 * b 1 t)) / (2 * exp (2 * b 0 t)), 0;
      0, -(exp (2 * b 2 t) - exp (2 * b 0 t) - exp (2 * b 1 t)) / (2 * exp (2 * b 1 t)), 0, 0;
      deriv (b 2) t, 0, 0, 0]]

section

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4}

theorem differentiableAt_conn {t : ℝ} (hNc : ContDiffAt ℝ 2 N t) (hN : N t ≠ 0) (hb : ∀ i, ContDiffAt ℝ 2 (b i) t)
    (c a d : Fin 4) : DifferentiableAt ℝ (fun t => conn N b t c a d) t := by
  have dN := hNc.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have dN' := differentiableAt_deriv hNc
  have db := fun i => (hb i).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have db' := fun i => differentiableAt_deriv (hb i)
  have b0 := db 0
  have b1 := db 1
  have b2 := db 2
  have b0' := db' 0
  have b1' := db' 1
  have b2' := db' 2
  have hN2 : N t ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have he : ∀ i, 2 * exp (2 * b i t) ≠ 0 := fun i => by positivity
  fin_cases c <;> fin_cases a <;> fin_cases d <;> simp [conn] <;>
    first
    | assumption
    | fun_prop (disch := first | assumption | exact he _)

/-- The derivative of the connection along the frame vectors: only `∂_t` gives one. -/
def connD (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) (c d : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a e => if c = 0 then deriv (fun t => conn N b t d a e) t else 0

theorem mpartial_conn (i d : Fin 4) :
    mpartial i (fun q => conn N b (q 0) d) x = ∑ c, coframe x c i • connD N b (x 0) c d := by
  ext a e
  rw [mpartial_apply, coordPartial_coord_fun (fun t => conn N b t d a e)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, connD, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases i <;> simp [coframe]

theorem keeps_frameMetric (hN : N (x 0) ≠ 0) (dN : DifferentiableAt ℝ N (x 0))
    (db : ∀ i, DifferentiableAt ℝ (b i) (x 0)) (i : Fin 4) :
    mpartial i (frameMetric N b) x = (omega coframe (fun c q => conn N b (q 0) c) i x)ᵀ * frameMetric N b x +
      frameMetric N b x * omega coframe (fun c q => conn N b (q 0) c) i x := by
  have hE : ∀ k, coordPartial i (fun q : Coord 4 => exp (2 * b k (q 0))) x =
      if i = 0 then 2 * deriv (b k) (x 0) * exp (2 * b k (x 0)) else 0 := fun k => by
    rw [coordPartial_coord_fun (fun t => exp (2 * b k t)), (((db k).hasDerivAt.const_mul 2).exp).deriv]
    simp only [mul_comm]
  have hNN : coordPartial i (fun q : Coord 4 => -N (q 0) ^ 2) x =
      if i = 0 then -(2 * N (x 0) * deriv N (x 0)) else 0 := by
    have h : HasDerivAt (fun s => -N s ^ 2) (-(2 * N (x 0) * deriv N (x 0))) (x 0) := by
      simpa using (dN.hasDerivAt.fun_pow 2).fun_neg
    rw [coordPartial_coord_fun (fun t => -N t ^ 2), h.deriv]
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  -- the frame statement: `∂_c D = W_cᵀ D + D W_c`
  have key : ∀ c, (conn N b (x 0) c)ᵀ * frameMetric N b x + frameMetric N b x * conn N b (x 0) c =
      if c = 0 then !![-(2 * N (x 0) * deriv N (x 0)), 0, 0, 0; 0, 2 * deriv (b 0) (x 0) * exp (2 * b 0 (x 0)), 0, 0;
        0, 0, 2 * deriv (b 1) (x 0) * exp (2 * b 1 (x 0)), 0; 0, 0, 0, 2 * deriv (b 2) (x 0) * exp (2 * b 2 (x 0))]
      else 0 := by
    intro c
    ext a d
    fin_cases c <;> fin_cases a <;> fin_cases d <;>
      simp [conn, frameMetric, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
  have hR : (omega coframe (fun c q => conn N b (q 0) c) i x)ᵀ * frameMetric N b x +
      frameMetric N b x * omega coframe (fun c q => conn N b (q 0) c) i x =
      ∑ c, coframe x c i • ((conn N b (x 0) c)ᵀ * frameMetric N b x + frameMetric N b x * conn N b (x 0) c) := by
    simp only [omega, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
  rw [hR]
  simp only [key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ext a d
  rw [mpartial_apply]
  fin_cases a <;> fin_cases d <;> simp [frameMetric, hE, hNN] <;> fin_cases i <;> simp [coframe]

theorem isFrame_bianchiNine (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0) (dN : DifferentiableAt ℝ N (x 0))
    (db : ∀ i, DifferentiableAt ℝ (b i) (x 0)) :
    IsFrame coframe frameVec (frameMetric N b) (fun c q => conn N b (q 0) c) su2 x where
  inv := coframe_mul_frameVec hs
  smooth a c := ((contDiff_coframe a c).of_le le_top).contDiffAt
  smoothInv := mdiff_frameVec hs
  diffD a c := by
    have d0 : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f (x 0) → DifferentiableAt ℝ (fun q : Coord 4 => f (q 0)) x :=
      fun h => DifferentiableAt.comp (f := fun q : Coord 4 => q 0) x h (differentiableAt_apply 0 x)
    have e : ∀ k, DifferentiableAt ℝ (fun q : Coord 4 => exp (2 * b k (q 0))) x := fun k =>
      d0 (f := fun t => exp (2 * b k t)) ((db k).const_mul 2).exp
    have e' : DifferentiableAt ℝ (fun q : Coord 4 => -N (q 0) ^ 2) x := d0 (f := fun t => -N t ^ 2) (dN.pow 2).neg
    fin_cases a <;> fin_cases c <;> simp [frameMetric] <;> first | exact e _ | simpa using e'
  symmD := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [frameMetric]
  detD := by
    rw [isUnit_iff_ne_zero]
    simp [frameMetric, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hN]
  structure_eq := maurerCartan x
  torsion a c d := by
    have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
    have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
    have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
    fin_cases a <;> fin_cases c <;> fin_cases d <;> simp [su2, conn] <;> field_simp <;> ring
  keeps := keeps_frameMetric hN dN db

end

end RH.GravityLaw.BianchiNine
