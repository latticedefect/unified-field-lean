import Vendor.Whole.Dec25.HalphenFlow.ImaginaryTime

/-!
# A Ricci-flat four-dimensional space from every Ricci flow of a closed universe

Tom, 2026-12-25: "push it and keep chasing this".

`ImaginaryTime.lean` shows that the squared sides of a closed universe moving by the Ricci flow satisfy Einstein's equations with the sign of
time changed. Here is the space itself.

* `euclidNine N b`: the metric `+N² dt² + Σ e^{2bᵢ} (σⁱ)²`, the tree's `bianchiNine` with the other sign of `N²`. `quad_euclidNine`,
  `euclidNine_posDef`: it is positive definite: a space with four directions alike, and no time.
* `ricci_euclidNine`: its Ricci tensor, by the tree's frame method (`ricci_frame`), with the same coframe and the same `wallForce`.
* **`flow_ricci_flat`**: if `cᵢ' = wallForce c i` on an open set of times, the metric with `b = 2c` and `N = 2e^{Σb}` is **Ricci-flat**. The Ricci
  flow of a three-dimensional universe is a four-dimensional vacuum: the time of the flow is its fourth direction.
* **`modular_ricci_flat`**: with the universe made of `E₂` and the theta functions it is a Ricci-flat four-dimensional space made of modular
  forms.

**Triviality check.** `ricci_euclidNine` is the tree's computation for `bianchiNine` with one sign changed in the connection, checked again by the
kernel. That these spaces are self-dual instantons is known (arXiv:0906.4558, and the literature after Atiyah and Hitchin); self-duality is
not proved here.

What is not here: that the space is complete, or what happens at its ends; the chart leaves out `sin θ = 0`. No claim about quantum gravity:
instantons are used there, and this is one written down.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine
open RH.GravityLaw.Kasner (differentiableAt_deriv)
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (sin cos exp)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The metric -/

/-- The components in the frame: `diag(N², e^{2b₀}, e^{2b₁}, e^{2b₂})`. -/
def frameMetricE (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![N (x 0) ^ 2, 0, 0, 0;
    0, exp (2 * b 0 (x 0)), 0, 0;
    0, 0, exp (2 * b 1 (x 0)), 0;
    0, 0, 0, exp (2 * b 2 (x 0))]

/-- **The closed universe in imaginary time**: `+N² dt² + Σ e^{2bᵢ} (σⁱ)²`. -/
def euclidNine (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : MetricField 4 :=
  fun x => (coframe x)ᵀ * frameMetricE N b x * coframe x

theorem quad_euclidNine (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x v : Coord 4) :
    v ⬝ᵥ (euclidNine N b x *ᵥ v) = N (x 0) ^ 2 * v 0 ^ 2 +
      exp (2 * b 0 (x 0)) * (cos (x 3) * v 1 + sin (x 3) * sin (x 1) * v 2) ^ 2 +
      exp (2 * b 1 (x 0)) * (-sin (x 3) * v 1 + cos (x 3) * sin (x 1) * v 2) ^ 2 +
      exp (2 * b 2 (x 0)) * (v 3 + cos (x 1) * v 2) ^ 2 := by
  simp only [euclidNine, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [coframe, frameMetricE, dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_four]
  ring

/-- **It is positive definite** where `N ≠ 0` and `sin θ ≠ 0`: no direction is a time. -/
theorem euclidNine_posDef {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x v : Coord 4} (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (euclidNine N b x *ᵥ v) := by
  rw [quad_euclidNine]
  have hsc := Real.sin_sq_add_cos_sq (x 3)
  have e0 := Real.exp_pos (2 * b 0 (x 0))
  have e1 := Real.exp_pos (2 * b 1 (x 0))
  have e2 := Real.exp_pos (2 * b 2 (x 0))
  have hN2 : 0 < N (x 0) ^ 2 := by positivity
  refine lt_of_le_of_ne (by positivity) fun h => hv ?_
  have t0 : 0 ≤ N (x 0) ^ 2 * v 0 ^ 2 := by positivity
  have t1 : 0 ≤ exp (2 * b 0 (x 0)) * (cos (x 3) * v 1 + sin (x 3) * sin (x 1) * v 2) ^ 2 := by positivity
  have t2 : 0 ≤ exp (2 * b 1 (x 0)) * (-sin (x 3) * v 1 + cos (x 3) * sin (x 1) * v 2) ^ 2 := by positivity
  have t3 : 0 ≤ exp (2 * b 2 (x 0)) * (v 3 + cos (x 1) * v 2) ^ 2 := by positivity
  have z : ∀ {a y : ℝ}, 0 < a → a * y ^ 2 = 0 → y = 0 := fun ha h => pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left ha.ne')
  have v0 : v 0 = 0 := z hN2 (by linarith)
  have w1 : cos (x 3) * v 1 + sin (x 3) * sin (x 1) * v 2 = 0 := z e0 (by linarith)
  have w2 : -sin (x 3) * v 1 + cos (x 3) * sin (x 1) * v 2 = 0 := z e1 (by linarith)
  have w3 : v 3 + cos (x 1) * v 2 = 0 := z e2 (by linarith)
  have v1 : v 1 = 0 := by linear_combination cos (x 3) * w1 - sin (x 3) * w2 - v 1 * hsc
  have v2 : v 2 = 0 := by
    have : sin (x 1) * v 2 = 0 := by linear_combination sin (x 3) * w1 + cos (x 3) * w2 - sin (x 1) * v 2 * hsc
    exact (mul_eq_zero.1 this).resolve_left hs
  have v3 : v 3 = 0 := by rw [v2, mul_zero, add_zero] at w3; exact w3
  funext i
  fin_cases i <;> assumption

/-! ## 2. The connection and the Ricci tensor -/

/-- The connection matrices in the frame: the tree's `conn` with the sign of `N²` changed. -/
def connE (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![deriv N t / N t, 0, 0, 0; 0, deriv (b 0) t, 0, 0; 0, 0, deriv (b 1) t, 0; 0, 0, 0, deriv (b 2) t],
    !![0, -(exp (2 * b 0 t) * deriv (b 0) t / N t ^ 2), 0, 0; deriv (b 0) t, 0, 0, 0;
      0, 0, 0, (exp (2 * b 0 t) - exp (2 * b 1 t) - exp (2 * b 2 t)) / (2 * exp (2 * b 1 t));
      0, 0, -(exp (2 * b 0 t) - exp (2 * b 1 t) - exp (2 * b 2 t)) / (2 * exp (2 * b 2 t)), 0],
    !![0, 0, -(exp (2 * b 1 t) * deriv (b 1) t / N t ^ 2), 0;
      0, 0, 0, -(exp (2 * b 1 t) - exp (2 * b 2 t) - exp (2 * b 0 t)) / (2 * exp (2 * b 0 t));
      deriv (b 1) t, 0, 0, 0;
      0, (exp (2 * b 1 t) - exp (2 * b 2 t) - exp (2 * b 0 t)) / (2 * exp (2 * b 2 t)), 0, 0],
    !![0, 0, 0, -(exp (2 * b 2 t) * deriv (b 2) t / N t ^ 2);
      0, 0, (exp (2 * b 2 t) - exp (2 * b 0 t) - exp (2 * b 1 t)) / (2 * exp (2 * b 0 t)), 0;
      0, -(exp (2 * b 2 t) - exp (2 * b 0 t) - exp (2 * b 1 t)) / (2 * exp (2 * b 1 t)), 0, 0;
      deriv (b 2) t, 0, 0, 0]]

section

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4}

theorem differentiableAt_connE {t : ℝ} (hNc : ContDiffAt ℝ 2 N t) (hN : N t ≠ 0) (hb : ∀ i, ContDiffAt ℝ 2 (b i) t)
    (c a d : Fin 4) : DifferentiableAt ℝ (fun t => connE N b t c a d) t := by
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
  fin_cases c <;> fin_cases a <;> fin_cases d <;> simp [connE] <;>
    first
    | assumption
    | fun_prop (disch := first | assumption | exact he _)

def connDE (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) (c d : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a e => if c = 0 then deriv (fun t => connE N b t d a e) t else 0

theorem mpartial_connE (i d : Fin 4) :
    mpartial i (fun q => connE N b (q 0) d) x = ∑ c, coframe x c i • connDE N b (x 0) c d := by
  ext a e
  rw [mpartial_apply, coordPartial_coord_fun (fun t => connE N b t d a e)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, connDE, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases i <;> simp [coframe]

theorem keeps_frameMetricE (hN : N (x 0) ≠ 0) (dN : DifferentiableAt ℝ N (x 0))
    (db : ∀ i, DifferentiableAt ℝ (b i) (x 0)) (i : Fin 4) :
    mpartial i (frameMetricE N b) x = (omega coframe (fun c q => connE N b (q 0) c) i x)ᵀ * frameMetricE N b x +
      frameMetricE N b x * omega coframe (fun c q => connE N b (q 0) c) i x := by
  have hE : ∀ k, coordPartial i (fun q : Coord 4 => exp (2 * b k (q 0))) x =
      if i = 0 then 2 * deriv (b k) (x 0) * exp (2 * b k (x 0)) else 0 := fun k => by
    rw [coordPartial_coord_fun (fun t => exp (2 * b k t)), (((db k).hasDerivAt.const_mul 2).exp).deriv]
    simp only [mul_comm]
  have hNN : coordPartial i (fun q : Coord 4 => N (q 0) ^ 2) x =
      if i = 0 then 2 * N (x 0) * deriv N (x 0) else 0 := by
    have h : HasDerivAt (fun s => N s ^ 2) (2 * N (x 0) * deriv N (x 0)) (x 0) := by
      simpa using dN.hasDerivAt.fun_pow 2
    rw [coordPartial_coord_fun (fun t => N t ^ 2), h.deriv]
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  have key : ∀ c, (connE N b (x 0) c)ᵀ * frameMetricE N b x + frameMetricE N b x * connE N b (x 0) c =
      if c = 0 then !![2 * N (x 0) * deriv N (x 0), 0, 0, 0; 0, 2 * deriv (b 0) (x 0) * exp (2 * b 0 (x 0)), 0, 0;
        0, 0, 2 * deriv (b 1) (x 0) * exp (2 * b 1 (x 0)), 0; 0, 0, 0, 2 * deriv (b 2) (x 0) * exp (2 * b 2 (x 0))]
      else 0 := by
    intro c
    ext a d
    fin_cases c <;> fin_cases a <;> fin_cases d <;>
      simp [connE, frameMetricE, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
  have hR : (omega coframe (fun c q => connE N b (q 0) c) i x)ᵀ * frameMetricE N b x +
      frameMetricE N b x * omega coframe (fun c q => connE N b (q 0) c) i x =
      ∑ c, coframe x c i • ((connE N b (x 0) c)ᵀ * frameMetricE N b x + frameMetricE N b x * connE N b (x 0) c) := by
    simp only [omega, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
  rw [hR]
  simp only [key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ext a d
  rw [mpartial_apply]
  fin_cases a <;> fin_cases d <;> simp [frameMetricE, hE, hNN] <;> fin_cases i <;> simp [coframe]

theorem isFrame_euclidNine (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0) (dN : DifferentiableAt ℝ N (x 0))
    (db : ∀ i, DifferentiableAt ℝ (b i) (x 0)) :
    IsFrame coframe frameVec (frameMetricE N b) (fun c q => connE N b (q 0) c) su2 x where
  inv := coframe_mul_frameVec hs
  smooth a c := ((contDiff_coframe a c).of_le le_top).contDiffAt
  smoothInv := mdiff_frameVec hs
  diffD a c := by
    have d0 : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f (x 0) → DifferentiableAt ℝ (fun q : Coord 4 => f (q 0)) x :=
      fun h => DifferentiableAt.comp (f := fun q : Coord 4 => q 0) x h (differentiableAt_apply 0 x)
    have e : ∀ k, DifferentiableAt ℝ (fun q : Coord 4 => exp (2 * b k (q 0))) x := fun k =>
      d0 (f := fun t => exp (2 * b k t)) ((db k).const_mul 2).exp
    have e' : DifferentiableAt ℝ (fun q : Coord 4 => N (q 0) ^ 2) x := d0 (f := fun t => N t ^ 2) (dN.pow 2)
    fin_cases a <;> fin_cases c <;> simp [frameMetricE] <;> first | exact e _ | simpa using e'
  symmD := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [frameMetricE]
  detD := by
    rw [isUnit_iff_ne_zero]
    simp [frameMetricE, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hN]
  structure_eq := maurerCartan x
  torsion a c d := by
    have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
    have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
    have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
    fin_cases a <;> fin_cases c <;> fin_cases d <;> simp [su2, connE] <;> field_simp <;> ring
  keeps := keeps_frameMetricE hN dN db

/-- The space components of the Ricci tensor in the frame. -/
def ricSpaceE (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  -(exp (2 * b i t) / N t ^ 2 * (deriv (deriv (b i)) t + deriv (b i) t * (∑ k, deriv (b k) t - deriv N t / N t) +
    N t ^ 2 / exp (2 * ∑ k, b k t) * wallForce (fun k => b k t) i))

/-- The diagonal of the Ricci tensor in the frame. -/
def ricFrameE (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Fin.cons (∑ i, (deriv N t / N t * deriv (b i) t - deriv (b i) t ^ 2 - deriv (deriv (b i)) t)) (ricSpaceE N b t)

theorem frameRicci_euclidNine (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) (a d : Fin 4) :
    frameRicci (fun c => connE N b (x 0) c) (connDE N b (x 0)) su2 a d = if a = d then ricFrameE N b (x 0) a else 0 := by
  have m0 := deriv_mixed hNc hN hb 0
  have m1 := deriv_mixed hNc hN hb 1
  have m2 := deriv_mixed hNc hN hb 2
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  have hs := exp_two_sum fun k => b k (x 0)
  have r1 : ricFrameE N b (x 0) 1 = ricSpaceE N b (x 0) 0 := rfl
  have r2 : ricFrameE N b (x 0) 2 = ricSpaceE N b (x 0) 1 := rfl
  have r3 : ricFrameE N b (x 0) 3 = ricSpaceE N b (x 0) 2 := rfl
  have r0 : ricFrameE N b (x 0) 0 =
    ∑ i, (deriv N (x 0) / N (x 0) * deriv (b i) (x 0) - deriv (b i) (x 0) ^ 2 - deriv (deriv (b i)) (x 0)) := rfl
  simp only [frameRicci, frameCurv, Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, connDE, Matrix.of_apply, smul_eq_mul]
  fin_cases a <;> fin_cases d <;>
    simp [connE, su2, m0, m1, m2, r0, r1, r2, r3, ricSpaceE, Fin.sum_univ_three, wallForce_zero, wallForce_one, wallForce_two] <;>
    simp only [Fin.sum_univ_three] at hs <;> (try rw [hs]) <;> field_simp <;> ring1

/-- **The Ricci tensor of the closed universe in imaginary time.** -/
theorem ricci_euclidNine (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) (k j : Fin 4) :
    ricci (euclidNine N b) k j x = ∑ a, coframe x a k * coframe x a j * ricFrameE N b (x 0) a := by
  have hc0 : Tendsto (fun q : Coord 4 => q 0) (𝓝 x) (𝓝 (x 0)) := (continuous_apply 0).tendsto x
  have hc1 : ContinuousAt (fun q : Coord 4 => sin (q 1)) x := (Real.continuous_sin.comp (continuous_apply 1)).continuousAt
  have e : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f (x 0) → ∀ᶠ t in 𝓝 (x 0), DifferentiableAt ℝ f t := fun h =>
    (h.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num)
  have hF : ∀ᶠ q in 𝓝 x, IsFrame coframe frameVec (frameMetricE N b) (fun c q => connE N b (q 0) c) su2 q := by
    filter_upwards [hc0.eventually (hNc.continuousAt.eventually_ne hN), hc1.eventually_ne hs, hc0.eventually (e hNc),
      hc0.eventually (e (hb 0)), hc0.eventually (e (hb 1)), hc0.eventually (e (hb 2))] with q h1 h2 h3 h4 h5 h6
    exact isFrame_euclidNine h1 h2 h3 fun i => by fin_cases i <;> assumption
  have hW : ∀ c, MDiff (fun q => connE N b (q 0) c) x := fun c a d =>
    DifferentiableAt.comp (f := fun q : Coord 4 => q 0) x (differentiableAt_connE hNc hN hb c a d)
      (differentiableAt_apply 0 x)
  have h := ricci_frame hF hW (W' := connDE N b (x 0)) (fun i d => mpartial_connE i d) k j
  simp only [frameRicci_euclidNine hNc hN hb, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

end

/-! ## 3. The Ricci flow is a vacuum with one more direction -/

/-- A solution of the flow has two continuous derivatives. -/
theorem flow_contDiffOn {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (i : Fin 3) : ContDiffOn ℝ 2 (fun s => c s i) I := by
  have dF : ∀ i, DifferentiableOn ℝ (fun s => wallForce (c s) i) I := fun i t ht => by
    have := (force_rate (h t ht) i).const_mul (1 / 2)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).differentiableAt.differentiableWithinAt
    simp only; ring
  have e : ∀ i, ∀ t ∈ I, deriv (fun s => c s i) t = wallForce (c t) i := fun i t ht => (h t ht i).deriv
  have c1 : ∀ i, ContDiffOn ℝ 1 (fun s => c s i) I := fun i => by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun t ht => (h t ht i).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.2 (dF i).continuousOn).congr (e i)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht => (h t ht i).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (e i)
  have hx : ∀ i, ContDiffOn ℝ 1 (fun s => exp (2 * c s i)) I := fun i => (contDiffOn_const.mul (c1 i)).exp
  fin_cases i
  · exact (contDiffOn_const.mul ((((hx 1).sub (hx 2)).pow 2).sub ((hx 0).pow 2))).congr fun t _ => wallForce_zero (c t)
  · exact (contDiffOn_const.mul ((((hx 2).sub (hx 0)).pow 2).sub ((hx 1).pow 2))).congr fun t _ => wallForce_one (c t)
  · exact (contDiffOn_const.mul ((((hx 0).sub (hx 1)).pow 2).sub ((hx 2).pow 2))).congr fun t _ => wallForce_two (c t)

/-- The four-dimensional space of a flow: the squared sides, with `N = 2e^{Σb}`. -/
def instanton (c : ℝ → Fin 3 → ℝ) : MetricField 4 :=
  euclidNine (fun t => 2 * exp (∑ k, 2 * c t k)) fun i t => 2 * c t i

/-- **The Ricci flow of a closed universe is a Ricci-flat four-dimensional space**, with the time of the flow as the fourth direction. -/
theorem flow_ricci_flat {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) : IsVacuum (instanton c) (eulerSlab I) := by
  intro x hx k j
  have hn := hI.mem_nhds hx.1
  have hc : ∀ i, ContDiffAt ℝ 2 (fun t => 2 * c t i) (x 0) := fun i => contDiffAt_const.mul ((flow_contDiffOn hI h i).contDiffAt hn)
  have hS : ContDiffAt ℝ 2 (fun t => ∑ k, 2 * c t k) (x 0) := ContDiffAt.sum fun i _ => hc i
  have hN : (2 * exp (∑ k, 2 * c (x 0) k)) ≠ 0 := by positivity
  rw [instanton, ricci_euclidNine (contDiffAt_const.mul hS.exp) hN hx.2 hc]
  obtain ⟨m1, m2⟩ := flow_mixmasterAt hI h (x 0) hx.1
  have dN : deriv (fun t => 2 * exp (∑ k, 2 * c t k)) (x 0) / (2 * exp (∑ k, 2 * c (x 0) k)) =
      ∑ k, deriv (fun t => 2 * c t k) (x 0) := by
    have h2 : HasDerivAt (fun t => ∑ k, 2 * c t k) (∑ k, deriv (fun t => 2 * c t k) (x 0)) (x 0) :=
      HasDerivAt.fun_sum fun i _ => ((hc i).differentiableAt (by norm_num)).hasDerivAt
    rw [(h2.exp.const_mul 2).deriv]
    field_simp
  have hq : (2 * exp (∑ k, 2 * c (x 0) k)) ^ 2 / exp (2 * ∑ k, 2 * c (x 0) k) = 4 := by
    have h3 : exp (2 * ∑ k, 2 * c (x 0) k) = exp (∑ k, 2 * c (x 0) k) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1
    rw [h3, mul_pow, mul_div_assoc, div_self (pow_ne_zero 2 (Real.exp_ne_zero _))]
    norm_num
  have hsp : ∀ i, ricSpaceE (fun t => 2 * exp (∑ k, 2 * c t k)) (fun i t => 2 * c t i) (x 0) i = 0 := fun i => by
    unfold ricSpaceE
    rw [dN, hq, m2 i, sub_self, mul_zero, add_zero]
    ring
  have hz : ricFrameE (fun t => 2 * exp (∑ k, 2 * c t k)) (fun i t => 2 * c t i) (x 0) 0 = 0 := by
    show ∑ i : Fin 3, (deriv (fun t => 2 * exp (∑ k, 2 * c t k)) (x 0) / (2 * exp (∑ k, 2 * c (x 0) k)) *
      deriv (fun t => 2 * c t i) (x 0) - deriv (fun t => 2 * c t i) (x 0) ^ 2 - deriv (deriv fun t => 2 * c t i) (x 0)) = 0
    simp only [dN, m2]
    rw [dewitt_eq, wallPot_eq] at m1
    simp only [Fin.sum_univ_three, wallForce_zero, wallForce_one, wallForce_two]
    linear_combination -m1
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha : ricFrameE (fun t => 2 * exp (∑ k, 2 * c t k)) (fun i t => 2 * c t i) (x 0) a = 0 := by
    refine Fin.cases hz (fun i => ?_) a
    exact hsp i
  rw [ha, mul_zero]

/-- **A Ricci-flat four-dimensional space made of modular forms**: the space of the universe of `E₂` and the theta functions, for all large
times. -/
theorem modular_ricci_flat {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) :
    ∃ T₀ : ℝ, IsVacuum (instanton (uni u₀ m)) (eulerSlab (Set.Ioi T₀)) := by
  obtain ⟨c0, c1, c2⟩ := theta_halphen hu
  have h : ∀ᶠ T in atTop, 0 < uniFace th0 u₀ m T ∧ 0 < uniFace th1 u₀ m T ∧ 0 < uniFace th2 u₀ m T ∧ 0 < T := by
    filter_upwards [uniFace_pos (m := m) c0.continuousAt, uniFace_pos (m := m) c1.continuousAt, uniFace_pos (m := m) c2.continuousAt,
      eventually_gt_atTop 0] with T h0 h1 h2 hT
    exact ⟨h0, h1, h2, hT⟩
  obtain ⟨T₀, h0⟩ := eventually_atTop.1 h
  refine ⟨T₀, flow_ricci_flat isOpen_Ioi fun T hT i => ?_⟩
  obtain ⟨p0, p1, p2, hT0⟩ := h0 T (le_of_lt hT)
  exact force_of_halphen p0 p1 p2 (uni_halphen hu hm hT0) i

end RH.HalphenFlow

#print axioms RH.HalphenFlow.euclidNine_posDef
#print axioms RH.HalphenFlow.ricci_euclidNine
#print axioms RH.HalphenFlow.flow_ricci_flat
#print axioms RH.HalphenFlow.modular_ricci_flat
