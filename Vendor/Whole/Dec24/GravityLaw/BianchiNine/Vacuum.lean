import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Metric

/-!
# Vacuum Bianchi IX is the mixmaster system

* `ricci_bianchiNine`: `R_{kj} = ∑ R̂_a E^a_k E^a_j` with `R̂₀ = ∑ ((N'/N) bᵢ' − bᵢ'² − bᵢ'')` and
  `R̂ᵢ = (e^(2 bᵢ)/N²)(bᵢ'' + bᵢ'(∑ b' − N'/N) − (N²/e^(2 ∑ b)) wallForce i)`.
* `wallPot b = ½ ∑ e^(4 bᵢ) − ∑_{i<j} e^(2 (bᵢ + bⱼ))`; `wallForce_eq`: the force is `−½ ∑ⱼ G^{ij} ∂ⱼ wallPot`, `G` the DeWitt metric.
* `bianchiNine_isVacuum_iff`: the vacuum equations for every lapse. `bianchiNine_gauge_isVacuum_iff`: in the gauge
  `N = e^(∑ b)` they are `IsMixmaster`: `bᵢ'' = ½((e^(2 bⱼ) − e^(2 b_k))² − e^(4 bᵢ))` with `dewitt(b') + wallPot b = 0`.

On the proof path: a homogeneous vacuum universe on `SU(2)` is a particle in the DeWitt metric with the potential whose walls
are the sides of the billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Kasner (differentiableAt_deriv)
open RH.GravityLaw.DeWittWave (dewitt dewittMetric dewitt_eq inverse_dewitt)
open Real (sin cos exp)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The potential -/

/-- The curvature potential `½ ∑ e^(4 bᵢ) − ∑_{i<j} e^(2 (bᵢ + bⱼ))`. -/
def wallPot (b : Fin 3 → ℝ) : ℝ :=
  1 / 2 * ∑ i, exp (4 * b i) - (exp (2 * (b 0 + b 1)) + exp (2 * (b 1 + b 2)) + exp (2 * (b 2 + b 0)))

/-- The force on the `i`-th scale factor: `½ ((e^(2 bⱼ) − e^(2 b_k))² − e^(4 bᵢ))`, `{i, j, k} = {0, 1, 2}`. -/
def wallForce (b : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 / 2 * ((exp (2 * b (i + 1)) - exp (2 * b (i + 2))) ^ 2 - exp (4 * b i))

theorem exp_four (a : ℝ) : exp (4 * a) = exp (2 * a) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_two_add (a c : ℝ) : exp (2 * (a + c)) = exp (2 * a) * exp (2 * c) := by rw [← Real.exp_add]; ring_nf

/-- The potential in the squares `eᵢ = e^(2 bᵢ)` of the scale factors. -/
theorem wallPot_eq (b : Fin 3 → ℝ) : wallPot b =
    1 / 2 * (exp (2 * b 0) ^ 2 + exp (2 * b 1) ^ 2 + exp (2 * b 2) ^ 2) -
      (exp (2 * b 0) * exp (2 * b 1) + exp (2 * b 1) * exp (2 * b 2) + exp (2 * b 2) * exp (2 * b 0)) := by
  simp only [wallPot, Fin.sum_univ_three, exp_four, exp_two_add]

theorem wallForce_zero (b : Fin 3 → ℝ) :
    wallForce b 0 = 1 / 2 * ((exp (2 * b 1) - exp (2 * b 2)) ^ 2 - exp (2 * b 0) ^ 2) := by
  rw [wallForce, exp_four]; rfl

theorem wallForce_one (b : Fin 3 → ℝ) :
    wallForce b 1 = 1 / 2 * ((exp (2 * b 2) - exp (2 * b 0)) ^ 2 - exp (2 * b 1) ^ 2) := by
  rw [wallForce, exp_four]; rfl

theorem wallForce_two (b : Fin 3 → ℝ) :
    wallForce b 2 = 1 / 2 * ((exp (2 * b 0) - exp (2 * b 1)) ^ 2 - exp (2 * b 2) ^ 2) := by
  rw [wallForce, exp_four]; rfl

theorem coordPartial_wallPot (b : Coord 3) (j : Fin 3) :
    coordPartial j wallPot b = 2 * exp (4 * b j) -
      2 * (exp (2 * (b j + b (j + 1))) + exp (2 * (b j + b (j + 2)))) := by
  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Coord 3 => q k) b := fun k => differentiableAt_apply k b
  have h4 : ∀ k : Fin 3, coordPartial j (fun q : Coord 3 => exp (4 * q k)) b =
      if j = k then 4 * exp (4 * b k) else 0 := fun k => by
    rw [coordPartial_exp ((hc k).const_mul 4), coordPartial_const_mul, coordPartial_coord]
    split_ifs <;> ring
  have h2 : ∀ k l : Fin 3, coordPartial j (fun q : Coord 3 => exp (2 * (q k + q l))) b =
      exp (2 * (b k + b l)) * (2 * ((if j = k then 1 else 0) + if j = l then 1 else 0)) := fun k l => by
    rw [coordPartial_exp (((hc k).fun_add (hc l)).const_mul 2), coordPartial_const_mul,
      coordPartial_add (hc k) (hc l), coordPartial_coord, coordPartial_coord]
  have d4 : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Coord 3 => exp (4 * q k)) b := fun k => ((hc k).const_mul 4).exp
  have d2 : ∀ k l : Fin 3, DifferentiableAt ℝ (fun q : Coord 3 => exp (2 * (q k + q l))) b := fun k l =>
    (((hc k).fun_add (hc l)).const_mul 2).exp
  unfold wallPot
  simp only [Fin.sum_univ_three]
  rw [coordPartial_sub ((((d4 0).fun_add (d4 1)).fun_add (d4 2)).const_mul _)
      (((d2 0 1).fun_add (d2 1 2)).fun_add (d2 2 0)), coordPartial_const_mul,
    coordPartial_add ((d4 0).fun_add (d4 1)) (d4 2), coordPartial_add (d4 0) (d4 1),
    coordPartial_add ((d2 0 1).fun_add (d2 1 2)) (d2 2 0), coordPartial_add (d2 0 1) (d2 1 2)]
  simp only [h4, h2]
  fin_cases j <;> simp [add_comm] <;> ring_nf

/-- **The force is Newton's law in the DeWitt metric**: `wallForce i = −½ ∑ⱼ G^{ij} ∂ⱼ wallPot`. -/
theorem wallForce_eq (b : Coord 3) (i : Fin 3) :
    wallForce b i = -(1 / 2) * ∑ j, inverseMetric dewittMetric b i j * coordPartial j wallPot b := by
  simp only [coordPartial_wallPot, inverse_dewitt, Fin.sum_univ_three, exp_four, exp_two_add]
  fin_cases i <;> simp [wallForce_zero, wallForce_one, wallForce_two] <;> ring

/-! ## 2. The Ricci tensor -/

/-- The space components `R̂ᵢ` of the Ricci tensor in the frame. -/
def ricSpace (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  exp (2 * b i t) / N t ^ 2 * (deriv (deriv (b i)) t + deriv (b i) t * (∑ k, deriv (b k) t - deriv N t / N t) -
    N t ^ 2 / exp (2 * ∑ k, b k t) * wallForce (fun k => b k t) i)

/-- The diagonal of the Ricci tensor in the frame `(dt, σ¹, σ², σ³)`. -/
def ricFrame (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Fin.cons (∑ i, (deriv N t / N t * deriv (b i) t - deriv (b i) t ^ 2 - deriv (deriv (b i)) t)) (ricSpace N b t)

section

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4}

theorem deriv_mixed {t : ℝ} (hNc : ContDiffAt ℝ 2 N t) (hN : N t ≠ 0) (hb : ∀ i, ContDiffAt ℝ 2 (b i) t) (i : Fin 3) :
    deriv (fun t => exp (2 * b i t) * deriv (b i) t / N t ^ 2) t =
      exp (2 * b i t) / N t ^ 2 * (2 * deriv (b i) t ^ 2 + deriv (deriv (b i)) t -
        2 * deriv (b i) t * (deriv N t / N t)) := by
  have dN := (hNc.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have db := ((hb i).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have db' := (differentiableAt_deriv (hb i)).hasDerivAt
  have h := (((db.const_mul 2).exp.fun_mul db').fun_div (dN.fun_pow 2) (pow_ne_zero 2 hN)).deriv
  rw [h]
  field_simp
  push_cast
  ring

theorem exp_two_sum (c : Fin 3 → ℝ) : exp (2 * ∑ k, c k) = exp (2 * c 0) * exp (2 * c 1) * exp (2 * c 2) := by
  rw [Fin.sum_univ_three, ← Real.exp_add, ← Real.exp_add]; ring_nf

theorem frameRicci_bianchiNine (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) (a d : Fin 4) :
    frameRicci (fun c => conn N b (x 0) c) (connD N b (x 0)) su2 a d = if a = d then ricFrame N b (x 0) a else 0 := by
  have m0 := deriv_mixed hNc hN hb 0
  have m1 := deriv_mixed hNc hN hb 1
  have m2 := deriv_mixed hNc hN hb 2
  have h0 := Real.exp_ne_zero (2 * b 0 (x 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (x 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (x 0))
  have hs := exp_two_sum fun k => b k (x 0)
  have r1 : ricFrame N b (x 0) 1 = ricSpace N b (x 0) 0 := rfl
  have r2 : ricFrame N b (x 0) 2 = ricSpace N b (x 0) 1 := rfl
  have r3 : ricFrame N b (x 0) 3 = ricSpace N b (x 0) 2 := rfl
  have r0 : ricFrame N b (x 0) 0 =
    ∑ i, (deriv N (x 0) / N (x 0) * deriv (b i) (x 0) - deriv (b i) (x 0) ^ 2 - deriv (deriv (b i)) (x 0)) := rfl
  simp only [frameRicci, frameCurv, Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, connD, Matrix.of_apply, smul_eq_mul]
  fin_cases a <;> fin_cases d <;>
    simp [conn, su2, m0, m1, m2, r0, r1, r2, r3, ricSpace, Fin.sum_univ_three, wallForce_zero, wallForce_one, wallForce_two] <;>
    simp only [Fin.sum_univ_three] at hs <;> (try rw [hs]) <;> field_simp <;> ring1

/-- **The Ricci tensor of Bianchi IX**: `R_{kj} = ∑ₐ R̂ₐ σᵃ_k σᵃ_j` with the diagonal `ricFrame`. -/
theorem ricci_bianchiNine (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) (k j : Fin 4) :
    ricci (bianchiNine N b) k j x = ∑ a, coframe x a k * coframe x a j * ricFrame N b (x 0) a := by
  have hc0 : Tendsto (fun q : Coord 4 => q 0) (𝓝 x) (𝓝 (x 0)) := (continuous_apply 0).tendsto x
  have hc1 : ContinuousAt (fun q : Coord 4 => sin (q 1)) x := (Real.continuous_sin.comp (continuous_apply 1)).continuousAt
  have e : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f (x 0) → ∀ᶠ t in 𝓝 (x 0), DifferentiableAt ℝ f t := fun h =>
    (h.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num)
  have hF : ∀ᶠ q in 𝓝 x, IsFrame coframe frameVec (frameMetric N b) (fun c q => conn N b (q 0) c) su2 q := by
    filter_upwards [hc0.eventually (hNc.continuousAt.eventually_ne hN), hc1.eventually_ne hs, hc0.eventually (e hNc),
      hc0.eventually (e (hb 0)), hc0.eventually (e (hb 1)), hc0.eventually (e (hb 2))] with q h1 h2 h3 h4 h5 h6
    exact isFrame_bianchiNine h1 h2 h3 fun i => by fin_cases i <;> assumption
  have hW : ∀ c, MDiff (fun q => conn N b (q 0) c) x := fun c a d =>
    DifferentiableAt.comp (f := fun q : Coord 4 => q 0) x (differentiableAt_conn hNc hN hb c a d)
      (differentiableAt_apply 0 x)
  have h := ricci_frame hF hW (W' := connD N b (x 0)) (fun i d => mpartial_conn i d) k j
  simp only [frameRicci_bianchiNine hNc hN hb, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

/-- At a point, the Ricci tensor vanishes exactly when its frame components do. -/
theorem ricci_bianchiNine_eq_zero_iff (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) (hs : sin (x 1) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    (∀ k j, ricci (bianchiNine N b) k j x = 0) ↔ ∀ a, ricFrame N b (x 0) a = 0 := by
  simp only [ricci_bianchiNine hNc hN hs hb]
  constructor
  · intro h a
    have hE := coframe_mul_frameVec hs
    have h1 : ∀ c, ∑ k, coframe x c k * frameVec x k a = if c = a then 1 else 0 := fun c => by
      rw [← Matrix.mul_apply, hE, Matrix.one_apply]
    have h2 : ∑ k, ∑ j, frameVec x k a * frameVec x j a *
        ∑ c, coframe x c k * coframe x c j * ricFrame N b (x 0) c = 0 := by simp [h]
    have h3 : ∑ k, ∑ j, frameVec x k a * frameVec x j a *
        ∑ c, coframe x c k * coframe x c j * ricFrame N b (x 0) c =
        ∑ c, (∑ k, coframe x c k * frameVec x k a) * (∑ j, coframe x c j * frameVec x j a) *
          ricFrame N b (x 0) c := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h3] at h2
    simpa [h1] using h2
  · intro h k j
    simp [h]

end

/-! ## 3. The vacuum equations -/

/-- The chart of Euler angles over the times `I`: `t ∈ I`, `sin θ ≠ 0`. -/
def eulerSlab (I : Set ℝ) : Set (Coord 4) := {x | x 0 ∈ I ∧ sin (x 1) ≠ 0}

/-- The chart is not empty over any time of `I`. -/
theorem mem_eulerSlab {I : Set ℝ} {t : ℝ} (ht : t ∈ I) : (![t, Real.pi / 2, 0, 0] : Coord 4) ∈ eulerSlab I := by
  simp [eulerSlab, ht]

theorem forall_eulerSlab {I : Set ℝ} {P : ℝ → Prop} : (∀ x ∈ eulerSlab I, P (x 0)) ↔ ∀ t ∈ I, P t :=
  ⟨fun h _ ht => h _ (mem_eulerSlab ht), fun h _ hx => h _ hx.1⟩

/-- **Vacuum Bianchi IX for every lapse**: the evolution equations
`bⱼ'' + bⱼ'(∑ b' − N'/N) = (N²/e^(2 ∑ b)) wallForce j` and the constraint `dewitt(b') + (N²/e^(2 ∑ b)) wallPot b = 0`. -/
theorem bianchiNine_isVacuum_iff {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hNc : ContDiffOn ℝ 2 N I) (hN : ∀ t ∈ I, N t ≠ 0) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiNine N b) (eulerSlab I) ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) + N t ^ 2 / exp (2 * ∑ k, b k t) * wallPot (fun k => b k t) = 0 ∧
        ∀ j, deriv (deriv (b j)) t + deriv (b j) t * (∑ k, deriv (b k) t - deriv N t / N t) =
          N t ^ 2 / exp (2 * ∑ k, b k t) * wallForce (fun k => b k t) j := by
  rw [← forall_eulerSlab]
  refine forall₂_congr fun x hx => ?_
  have hn := hI.mem_nhds hx.1
  rw [ricci_bianchiNine_eq_zero_iff (hNc.contDiffAt hn) (hN _ hx.1) hx.2 fun i => (hb i).contDiffAt hn]
  have hN0 := hN _ hx.1
  have hj : ∀ j : Fin 3, ricFrame N b (x 0) j.succ = 0 ↔
      deriv (deriv (b j)) (x 0) + deriv (b j) (x 0) * (∑ k, deriv (b k) (x 0) - deriv N (x 0) / N (x 0)) =
        N (x 0) ^ 2 / exp (2 * ∑ k, b k (x 0)) * wallForce (fun k => b k (x 0)) j := fun j => by
    rw [ricFrame, Fin.cons_succ, ricSpace, mul_eq_zero, or_iff_right (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hN0)),
      sub_eq_zero]
  rw [Fin.forall_fin_succ]
  simp only [hj]
  refine and_congr_left fun h => ?_
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  rw [ricFrame, Fin.cons_zero, dewitt_eq, wallPot_eq]
  rw [wallForce_zero] at e0
  rw [wallForce_one] at e1
  rw [wallForce_two] at e2
  simp only [Fin.sum_univ_three] at e0 e1 e2 ⊢
  constructor <;> intro h0
  · linear_combination -h0 - e0 - e1 - e2
  · linear_combination -h0 - e0 - e1 - e2

/-- **The mixmaster system** on the times `I`: `bᵢ'' = ½((e^(2 bⱼ) − e^(2 b_k))² − e^(4 bᵢ))` and the constraint
`dewitt(b') + wallPot b = 0`. -/
def IsMixmaster (b : Fin 3 → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) = 0 ∧
    ∀ j, deriv (deriv (b j)) t = wallForce (fun k => b k t) j

/-- The Bianchi IX metric in the gauge `N = e^(∑ b)`. -/
def mixmasterMetric (b : Fin 3 → ℝ → ℝ) : MetricField 4 := bianchiNine (fun t => exp (∑ i, b i t)) b

/-- **In the gauge `N = e^(∑ b)` the vacuum equations of Bianchi IX are the mixmaster system.** -/
theorem bianchiNine_gauge_isVacuum_iff {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) : IsVacuum (mixmasterMetric b) (eulerSlab I) ↔ IsMixmaster b I := by
  have hS : ContDiffOn ℝ 2 (fun t => ∑ i, b i t) I := ContDiffOn.sum fun i _ => hb i
  rw [mixmasterMetric, bianchiNine_isVacuum_iff hI hS.exp (fun _ _ => Real.exp_ne_zero _) hb]
  refine forall₂_congr fun t ht => ?_
  have hd : ∀ i, DifferentiableAt ℝ (b i) t := fun i =>
    ((hb i).contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
  have h1 : deriv (fun t => exp (∑ i, b i t)) t / exp (∑ i, b i t) = ∑ i, deriv (b i) t := by
    have h2 : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) t) t := HasDerivAt.fun_sum fun i _ => (hd i).hasDerivAt
    rw [h2.exp.deriv]
    field_simp
  have h3 : exp (∑ k, b k t) ^ 2 / exp (2 * ∑ k, b k t) = 1 := by
    rw [← Real.exp_nat_mul]; exact div_self (Real.exp_ne_zero _)
  simp only [h1, h3, sub_self, mul_zero, add_zero, one_mul]

end RH.GravityLaw.BianchiNine
