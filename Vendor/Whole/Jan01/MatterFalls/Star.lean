import Vendor.Whole.Dec24.GravityLaw.Friedmann.Equation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A star: its mass is what is inside it, less than the sum of its parts, and it needs pressure to stand

**In plain words.** A round body of any density stands still, with pressure in it. Einstein's equations for it are three. The first says that a number `m(r)` grows outward by what each shell holds, `m′ = 4π r² ρ`; at the surface it is the mass that the outside feels. But a shell of the thickness `dr` is in truth thicker, `dr/√(1 − 2m/r)`. So the parts, weighed one by one, weigh more than the star: the difference is what holds it together. The second says how hard gravity pulls. The third is then the balance of the pull by the slope of the pressure. Without pressure no such body can stand.

* `star ν lam`: the metric `−e^{2ν} dt² + e^{2λ} dr² + r² (dθ² + sin²θ dφ²)`, `ν` and `λ` functions of `r`. `star_ricci`: its Ricci tensor. `rest`: a fluid at rest in it.
* **`star_iff`**: Einstein's equations for the two are three equations in `r`.
* `inside`: `m(r) = r (1 − e^{−2λ})/2`. **`mass_grows`**: `m′ = (κρ + Λ) r²/2`. **`pull_eq`**: `r² e^{−2λ} ν′ = m + (κP − Λ) r³/2`: the pressure pulls too.
* **`balance`**: `P′ = −(ρ + P) ν′`, the equation of Tolman, Oppenheimer and Volkoff.
* **`star_mass`**: `κ = 8π`, `Λ = 0`: if at the surface `R` the metric is the hole's, `e^{−2λ} = 1 − 2M/R`, then `M = ∫₀^R 4π r² ρ`. **`lighter`**: and `M < ∫₀^R 4π r² ρ /√(1 − 2m/r)`, what the parts weigh.
* **`no_dust_star`**: with no pressure and some density nothing round stands still.

**What it is not.** No law between pressure and density is put in, so no star is built, and no largest mass is proved (Chandrasekhar; Tolman, Oppenheimer and Volkoff 1939). That the metric is smooth across the surface is not asked: only its value there is used. The outside is the tree's hole (`RH.DeSitterHole.isEinstein_hole`).

Lead: `ActiveMass` of github.com/emad-ii/physics, pull request 10, for the first of the three equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFalls

open Set Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann
open scoped Real

/-! ## The metric -/

/-- The part of half the logarithm of an entry that depends on `r`. -/
def outw (ν lam : ℝ → ℝ) : Fin 4 → ℝ → ℝ := ![ν, lam, Real.log, Real.log]
/-- The part that depends on `θ`. -/
def side : Fin 4 → ℝ → ℝ := ![fun _ => 0, fun _ => 0, fun _ => 0, fun x => Real.log (Real.sin x)]

/-- **The metric of a round body at rest.** -/
def star (ν lam : ℝ → ℝ) : MetricField 4 := diagExp sgn fun i q => outw ν lam i (q 1) + side i (q 2)

variable {ν lam ρ P : ℝ → ℝ} {p : Coord 4} {J : Set ℝ} {Λ κ : ℝ}

/-- Partial derivatives of a sum of a function of `r` and a function of `θ`. -/
theorem part_sum {u w : ℝ → ℝ} (hu : DifferentiableAt ℝ u (p 1)) (hw : DifferentiableAt ℝ w (p 2)) (a : Fin 4) :
    coordPartial a (fun q : Coord 4 => u (q 1) + w (q 2)) p = (if a = 1 then deriv u (p 1) else 0) + if a = 2 then deriv w (p 2) else 0 := by
  have h1 : DifferentiableAt ℝ (fun q : Coord 4 => u (q 1)) p := DifferentiableAt.comp (g := u) (f := fun q : Coord 4 => q 1) p hu (differentiableAt_apply 1 p)
  have h2 : DifferentiableAt ℝ (fun q : Coord 4 => w (q 2)) p := DifferentiableAt.comp (g := w) (f := fun q : Coord 4 => q 2) p hw (differentiableAt_apply 2 p)
  rw [coordPartial_add h1 h2, coordPartial_coord_fun, coordPartial_coord_fun]

theorem part_two {u w : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u (p 1)) (hw : ContDiffAt ℝ 2 w (p 2)) (a b : Fin 4) :
    coordPartial b (coordPartial a fun q : Coord 4 => u (q 1) + w (q 2)) p = (if a = 1 ∧ b = 1 then deriv (deriv u) (p 1) else 0) + if a = 2 ∧ b = 2 then deriv (deriv w) (p 2) else 0 := by
  have c1 : ContinuousAt (fun q : Coord 4 => q 1) p := (continuous_apply 1).continuousAt
  have c2 : ContinuousAt (fun q : Coord 4 => q 2) p := (continuous_apply 2).continuousAt
  have n1 := c1.eventually ((hu.eventually (by norm_num)).mono fun x hx => hx.differentiableAt (by norm_num))
  have n2 := c2.eventually ((hw.eventually (by norm_num)).mono fun x hx => hx.differentiableAt (by norm_num))
  have e : coordPartial a (fun q : Coord 4 => u (q 1) + w (q 2)) =ᶠ[𝓝 p] fun q => (if a = 1 then deriv u (q 1) else 0) + if a = 2 then deriv w (q 2) else 0 := by
    filter_upwards [n1, n2] with q h1 h2 using part_sum h1 h2 a
  have d1 : DifferentiableAt ℝ (fun q : Coord 4 => if a = 1 then deriv u (q 1) else 0) p := by
    split_ifs
    · exact DifferentiableAt.comp (g := deriv u) (f := fun q : Coord 4 => q 1) p ((contDiffAt_deriv hu).differentiableAt (by norm_num)) (differentiableAt_apply 1 p)
    · exact differentiableAt_const _
  have d2 : DifferentiableAt ℝ (fun q : Coord 4 => if a = 2 then deriv w (q 2) else 0) p := by
    split_ifs
    · exact DifferentiableAt.comp (g := deriv w) (f := fun q : Coord 4 => q 2) p ((contDiffAt_deriv hw).differentiableAt (by norm_num)) (differentiableAt_apply 2 p)
    · exact differentiableAt_const _
  rw [coordPartial_congr e, coordPartial_add d1 d2]
  congr 1
  · by_cases h : a = 1
    · simp only [h, if_true, true_and]; exact coordPartial_coord_fun (deriv u) b 1 p
    · simp [h]
  · by_cases h : a = 2
    · simp only [h, if_true, true_and]; exact coordPartial_coord_fun (deriv w) b 2 p
    · simp [h]

/-- The smoothness of the parts. -/
theorem outw_smooth (hν : ContDiffAt ℝ 2 ν (p 1)) (hl : ContDiffAt ℝ 2 lam (p 1)) (hr : p 1 ≠ 0) (i : Fin 4) : ContDiffAt ℝ 2 (outw ν lam i) (p 1) := by
  fin_cases i
  · exact hν
  · exact hl
  · exact Real.contDiffAt_log.2 hr
  · exact Real.contDiffAt_log.2 hr

theorem side_smooth (hs : Real.sin (p 2) ≠ 0) (i : Fin 4) : ContDiffAt ℝ 2 (side i) (p 2) := by
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact Real.contDiff_sin.contDiffAt.log hs

theorem side_one {x : ℝ} (hs : Real.sin x ≠ 0) : deriv (side 3) x = Real.cos x / Real.sin x := ((Real.hasDerivAt_sin x).log hs).deriv

theorem side_two {x : ℝ} (hs : Real.sin x ≠ 0) : deriv (deriv (side 3)) x = -1 - (Real.cos x / Real.sin x) ^ 2 := by
  have e : deriv (side 3) =ᶠ[𝓝 x] fun x => Real.cos x / Real.sin x := (Real.continuous_sin.continuousAt.eventually_ne hs).mono fun y hy => side_one hy
  rw [e.deriv_eq, ((Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hs).deriv]
  field_simp

theorem log_one {x : ℝ} : deriv Real.log x = 1 / x := by rw [Real.deriv_log, one_div]

theorem log_two {x : ℝ} (_hx : x ≠ 0) : deriv (deriv Real.log) x = -1 / x ^ 2 := by
  rw [show deriv Real.log = fun y => y⁻¹ from Real.deriv_log', deriv_inv]; ring

/-- The entries of the metric. -/
theorem star_apply (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) (k j : Fin 4) :
    star ν lam p k j = if k = j then (![-Real.exp (2 * ν (p 1)), Real.exp (2 * lam (p 1)), p 1 ^ 2, p 1 ^ 2 * Real.sin (p 2) ^ 2] : Fin 4 → ℝ) k else 0 := by
  have e2 : Real.exp (2 * (Real.log (p 1) + 0)) = p 1 ^ 2 := by rw [add_zero, exp_two_log hr.ne']
  have e3 : Real.exp (2 * (Real.log (p 1) + Real.log (Real.sin (p 2)))) = p 1 ^ 2 * Real.sin (p 2) ^ 2 := by rw [mul_add, Real.exp_add, exp_two_log hr.ne', exp_two_log hs]
  rw [star, diagExp_apply]
  by_cases h : k = j
  · rw [if_pos h, if_pos h]
    fin_cases k
    · simp [sgn, outw, side]
    · simp [sgn, outw, side]
    · simpa [sgn, outw, side] using exp_two_log hr.ne'
    · simpa [sgn, outw, side] using e3
  · rw [if_neg h, if_neg h]

/-- **The Ricci tensor of a round body at rest.** -/
theorem star_ricci (hν : ContDiffAt ℝ 2 ν (p 1)) (hl : ContDiffAt ℝ 2 lam (p 1)) (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) (k j : Fin 4) :
    ricci (star ν lam) k j p = if k = j then
      (![Real.exp (2 * ν (p 1)) * (Real.exp (2 * lam (p 1)))⁻¹ * (deriv (deriv ν) (p 1) + deriv ν (p 1) ^ 2 - deriv ν (p 1) * deriv lam (p 1) + 2 * deriv ν (p 1) / p 1),
        -deriv (deriv ν) (p 1) - deriv ν (p 1) ^ 2 + deriv ν (p 1) * deriv lam (p 1) + 2 * deriv lam (p 1) / p 1,
        1 - (Real.exp (2 * lam (p 1)))⁻¹ * (1 + p 1 * (deriv ν (p 1) - deriv lam (p 1))),
        Real.sin (p 2) ^ 2 * (1 - (Real.exp (2 * lam (p 1)))⁻¹ * (1 + p 1 * (deriv ν (p 1) - deriv lam (p 1))))] : Fin 4 → ℝ) k else 0 := by
  have ho := outw_smooth hν hl hr.ne'
  have hd := side_smooth hs
  have h1 : ∀ i a, coordPartial a (fun q : Coord 4 => outw ν lam i (q 1) + side i (q 2)) p = (if a = 1 then deriv (outw ν lam i) (p 1) else 0) + if a = 2 then deriv (side i) (p 2) else 0 :=
    fun i a => part_sum ((ho i).differentiableAt (by norm_num)) ((hd i).differentiableAt (by norm_num)) a
  have h2 : ∀ i a b, coordPartial b (coordPartial a fun q : Coord 4 => outw ν lam i (q 1) + side i (q 2)) p = (if a = 1 ∧ b = 1 then deriv (deriv (outw ν lam i)) (p 1) else 0) + if a = 2 ∧ b = 2 then deriv (deriv (side i)) (p 2) else 0 :=
    fun i a b => part_two (ho i) (hd i) a b
  have smooth : ∀ i, ContDiffAt ℝ 2 (fun q : Coord 4 => outw ν lam i (q 1) + side i (q 2)) p := fun i =>
    ((ho i).comp p (contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffAt).add ((hd i).comp p (contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt)
  have r0 : ∀ i, outw ν lam i (p 1) = (![ν (p 1), lam (p 1), Real.log (p 1), Real.log (p 1)] : Fin 4 → ℝ) i := fun i => by fin_cases i <;> rfl
  have r1 : ∀ i, deriv (outw ν lam i) (p 1) = (![deriv ν (p 1), deriv lam (p 1), 1 / p 1, 1 / p 1] : Fin 4 → ℝ) i := fun i => by
    fin_cases i
    · rfl
    · rfl
    · exact log_one
    · exact log_one
  have r2 : ∀ i, deriv (deriv (outw ν lam i)) (p 1) = (![deriv (deriv ν) (p 1), deriv (deriv lam) (p 1), -1 / p 1 ^ 2, -1 / p 1 ^ 2] : Fin 4 → ℝ) i := fun i => by
    fin_cases i
    · rfl
    · rfl
    · exact log_two hr.ne'
    · exact log_two hr.ne'
  have s0 : ∀ i, side i (p 2) = (![0, 0, 0, Real.log (Real.sin (p 2))] : Fin 4 → ℝ) i := fun i => by fin_cases i <;> rfl
  have s1 : ∀ i, deriv (side i) (p 2) = (![0, 0, 0, Real.cos (p 2) / Real.sin (p 2)] : Fin 4 → ℝ) i := fun i => by
    fin_cases i
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact side_one hs
  have s2 : ∀ i, deriv (deriv (side i)) (p 2) = (![0, 0, 0, -1 - (Real.cos (p 2) / Real.sin (p 2)) ^ 2] : Fin 4 → ℝ) i := fun i => by
    have z : deriv (deriv fun _ : ℝ => (0 : ℝ)) (p 2) = 0 := by simp
    fin_cases i
    · exact z
    · exact z
    · exact z
    · exact side_two hs
  rw [star, ricci_diagExp sgn_or smooth]
  simp only [h1, h2, ratio, r0, r1, r2, s0, s1, s2, Real.exp_sub]
  have x2 : Real.exp (2 * Real.log (p 1)) = p 1 ^ 2 := exp_two_log hr.ne'
  have x3 : Real.exp (2 * (Real.log (p 1) + Real.log (Real.sin (p 2)))) = p 1 ^ 2 * Real.sin (p 2) ^ 2 := by rw [mul_add, Real.exp_add, exp_two_log hr.ne', exp_two_log hs]
  have E0 := (Real.exp_pos (2 * ν (p 1))).ne'
  have E1 := (Real.exp_pos (2 * lam (p 1))).ne'
  have hr' := hr.ne'
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, sgn, x2, x3] <;> field_simp <;> ring

/-! ## The three equations -/

/-- The velocity of what is at rest, index down. -/
def still (ν : ℝ → ℝ) (p : Coord 4) : Coord 4 := fun i => if i = 0 then -Real.exp (ν (p 1)) else 0

/-- **A fluid at rest in the body.** -/
def rest (ν lam ρ P : ℝ → ℝ) : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ := perfectFluid (star ν lam) (fun p => ρ (p 1)) (fun p => P (p 1)) (still ν)

/-- The places with `r` in `J`, off the axis. -/
def shells (J : Set ℝ) : Set (Coord 4) := {p | p 1 ∈ J ∧ Real.sin (p 2) ≠ 0}

/-- **Einstein's equations of a round body at rest**, at one distance: what is inside, how hard it pulls, and the balance sideways. -/
def Three (Λ κ : ℝ) (ν lam ρ P : ℝ → ℝ) (r : ℝ) : Prop :=
  2 * r * deriv lam r * Real.exp (-(2 * lam r)) + 1 - Real.exp (-(2 * lam r)) = r ^ 2 * (κ * ρ r + Λ) ∧
  2 * r * deriv ν r * Real.exp (-(2 * lam r)) - 1 + Real.exp (-(2 * lam r)) = r ^ 2 * (κ * P r - Λ) ∧
  Real.exp (-(2 * lam r)) * (deriv (deriv ν) r + deriv ν r ^ 2 - deriv ν r * deriv lam r + (deriv ν r - deriv lam r) / r) = κ * P r - Λ

theorem star_at_iff (hν : ContDiffAt ℝ 2 ν (p 1)) (hl : ContDiffAt ℝ 2 lam (p 1)) (hr : 0 < p 1) (hs : Real.sin (p 2) ≠ 0) :
    (∀ k j, einsteinTensor (star ν lam) k j p + Λ * star ν lam p k j = κ * rest ν lam ρ P p k j) ↔ Three Λ κ ν lam ρ P (p 1) := by
  have E0 := Real.exp_pos (2 * ν (p 1))
  have E1 := Real.exp_pos (2 * lam (p 1))
  have inv : ∀ i j, inverseMetric (star ν lam) p i j = if i = j then (![-(Real.exp (2 * ν (p 1)))⁻¹, (Real.exp (2 * lam (p 1)))⁻¹, (p 1 ^ 2)⁻¹, (p 1 ^ 2 * Real.sin (p 2) ^ 2)⁻¹] : Fin 4 → ℝ) i else 0 := fun i j => by
    have x2 : Real.exp (2 * Real.log (p 1)) = p 1 ^ 2 := exp_two_log hr.ne'
    have x3 : Real.exp (2 * (Real.log (p 1) + Real.log (Real.sin (p 2)))) = p 1 ^ 2 * Real.sin (p 2) ^ 2 := by rw [mul_add, Real.exp_add, exp_two_log hr.ne', exp_two_log hs]
    rw [star, inverseMetric_diagExp sgn_or]
    by_cases h : i = j
    · rw [if_pos h, if_pos h, Real.exp_neg]
      fin_cases i
      · simp [sgn, outw, side]
      · simp [sgn, outw, side]
      · simp [sgn, outw, side, x2]
      · simp [sgn, outw, side, x3]
    · rw [if_neg h, if_neg h]
  have sq : Real.exp (ν (p 1)) * Real.exp (ν (p 1)) = Real.exp (2 * ν (p 1)) := by rw [← Real.exp_add]; congr 1; ring
  have R : scalarCurvature (star ν lam) p = -2 * (Real.exp (2 * lam (p 1)))⁻¹ * (deriv (deriv ν) (p 1) + deriv ν (p 1) ^ 2 - deriv ν (p 1) * deriv lam (p 1) + 2 * (deriv ν (p 1) - deriv lam (p 1)) / p 1 + 1 / p 1 ^ 2) + 2 / p 1 ^ 2 := by
    simp only [scalarCurvature, inv, star_ricci hν hl hr hs, Fin.sum_univ_four]
    have hr' := hr.ne'
    simp
    field_simp
    ring
  have neg : Real.exp (-(2 * lam (p 1))) = (Real.exp (2 * lam (p 1)))⁻¹ := Real.exp_neg _
  simp only [einsteinTensor, R, star_ricci hν hl hr hs, star_apply hr hs, rest, perfectFluid, Matrix.of_apply, still, Three, neg]
  have hr' := hr.ne'
  have hS : Real.sin (p 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  generalize Real.exp (2 * lam (p 1)) = E at E1 ⊢
  generalize deriv (deriv ν) (p 1) = A2
  generalize deriv ν (p 1) = A1
  generalize deriv lam (p 1) = B
  generalize ρ (p 1) = d
  generalize P (p 1) = q
  have E1' := E1.ne'
  have E0' := E0.ne'
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 1
    have h2 := h 2 2
    simp at h0 h1 h2
    rw [sq] at h0
    refine ⟨?_, ?_, ?_⟩
    · refine mul_left_cancel₀ E0' ?_
      field_simp at h0 ⊢; linear_combination h0
    · field_simp at h1 ⊢; linear_combination h1
    · field_simp at h2 ⊢
      refine mul_left_cancel₀ hr' ?_
      linear_combination h2
  · rintro ⟨h0, h1, h2⟩ k j
    by_cases hkj : k = j
    · subst hkj
      fin_cases k
      · simp; rw [sq]; field_simp at h0 ⊢; linear_combination h0
      · simp; field_simp at h1 ⊢; linear_combination h1
      · simp; field_simp at h2 ⊢; linear_combination p 1 * h2
      · simp; field_simp at h2 ⊢; linear_combination p 1 * h2
    · by_cases hk : k = 0
      · have : j ≠ 0 := fun e => hkj (hk.trans e.symm)
        simp [hkj, this]
      · simp [hkj, hk]

/-- **Einstein's equations of a round body at rest are three equations in the distance.** -/
theorem star_iff (hJ : ∀ r ∈ J, 0 < r) (hν : ∀ r ∈ J, ContDiffAt ℝ 2 ν r) (hl : ∀ r ∈ J, ContDiffAt ℝ 2 lam r) :
    EinsteinEquation (star ν lam) Λ κ (rest ν lam ρ P) (shells J) ↔ ∀ r ∈ J, Three Λ κ ν lam ρ P r := by
  constructor
  · intro h r hr
    have e : Real.sin ((![0, r, π / 2, 0] : Coord 4) 2) ≠ 0 := by simp
    exact (star_at_iff (p := ![0, r, π / 2, 0]) (hν r hr) (hl r hr) (hJ r hr) e).1 (h _ ⟨hr, e⟩)
  · intro h p hp
    exact (star_at_iff (hν _ hp.1) (hl _ hp.1) (hJ _ hp.1) hp.2).2 (h _ hp.1)

/-! ## What is inside, the pull, and the balance -/

/-- **What is inside** the distance `r`. -/
def inside (lam : ℝ → ℝ) (r : ℝ) : ℝ := r * (1 - Real.exp (-(2 * lam r))) / 2

/-- **It grows by what each shell holds.** -/
theorem mass_grows {r : ℝ} (hl : ContDiffAt ℝ 2 lam r) (h : Three Λ κ ν lam ρ P r) : HasDerivAt (inside lam) ((κ * ρ r + Λ) * r ^ 2 / 2) r := by
  have d := (hl.differentiableAt (by norm_num)).hasDerivAt
  refine (((hasDerivAt_id' r).fun_mul (((d.const_mul 2).fun_neg.exp).const_sub 1)).div_const 2).congr_deriv ?_
  have := h.1
  linear_combination this / 2

/-- **How hard it pulls**: what is inside, and the pressure too. -/
theorem pull_eq {r : ℝ} (h : Three Λ κ ν lam ρ P r) : r ^ 2 * Real.exp (-(2 * lam r)) * deriv ν r = inside lam r + (κ * P r - Λ) * r ^ 3 / 2 := by
  have := h.2.1
  rw [inside]; linear_combination r / 2 * this

/-- **The balance** of Tolman, Oppenheimer and Volkoff: the slope of the pressure holds up what weighs. -/
theorem balance (hJ : IsOpen J) (hp : ∀ r ∈ J, 0 < r) (hν : ∀ r ∈ J, ContDiffAt ℝ 2 ν r) (hl : ∀ r ∈ J, ContDiffAt ℝ 2 lam r) (hκ : κ ≠ 0) (h : ∀ r ∈ J, Three Λ κ ν lam ρ P r) {r : ℝ} (hr : r ∈ J) :
    HasDerivAt P (-(ρ r + P r) * deriv ν r) r := by
  have h0 := (hp r hr).ne'
  have d := ((hl r hr).differentiableAt (by norm_num)).hasDerivAt
  have d1 := ((contDiffAt_deriv (hν r hr)).differentiableAt (by norm_num)).hasDerivAt
  have e : P =ᶠ[𝓝 r] fun s => ((2 * s * deriv ν s * Real.exp (-(2 * lam s)) - 1 + Real.exp (-(2 * lam s))) / s ^ 2 + Λ) / κ := by
    filter_upwards [hJ.mem_nhds hr] with s hs
    have s0 := (hp s hs).ne'
    have := (h s hs).2.1
    rw [this]; field_simp; ring
  have E := (d.const_mul 2).fun_neg.exp
  have D := ((((((((hasDerivAt_id' r).const_mul 2).fun_mul d1).fun_mul E).sub_const 1).fun_add E).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h0)).add_const Λ).div_const κ
  refine (D.congr_of_eventuallyEq e).congr_deriv ?_
  obtain ⟨a1, a2, a3⟩ := h r hr
  have b : κ * (ρ r + P r) = 2 * Real.exp (-(2 * lam r)) * (deriv lam r + deriv ν r) / r := by
    field_simp
    refine mul_left_cancel₀ h0 ?_
    linear_combination -a1 - a2
  have g : -(ρ r + P r) * deriv ν r = -(2 * Real.exp (-(2 * lam r)) * (deriv lam r + deriv ν r) / r) * deriv ν r / κ := by
    rw [← b]; field_simp
  rw [g]
  have a4 : Real.exp (-(2 * lam r)) * (deriv (deriv ν) r + deriv ν r ^ 2 - deriv ν r * deriv lam r + (deriv ν r - deriv lam r) / r) * r ^ 2 = 2 * r * deriv ν r * Real.exp (-(2 * lam r)) - 1 + Real.exp (-(2 * lam r)) := by
    rw [a3, a2]; ring
  generalize Real.exp (-(2 * lam r)) = F at a4 ⊢
  push_cast
  field_simp at a4 ⊢
  linear_combination a4

/-- **Nothing round stands still without pressure.** -/
theorem no_dust_star (hJ : IsOpen J) (hp : ∀ r ∈ J, 0 < r) (hν : ∀ r ∈ J, ContDiffAt ℝ 2 ν r) (hl : ∀ r ∈ J, ContDiffAt ℝ 2 lam r) (hκ : κ ≠ 0) (h : ∀ r ∈ J, Three 0 κ ν lam ρ (fun _ => 0) r) (r : ℝ) (hr : r ∈ J) (near : ∀ᶠ s in 𝓝 r, ρ s ≠ 0) : False := by
  have n0 : ∀ᶠ s in 𝓝 r, deriv ν s = 0 := by
    filter_upwards [near, hJ.mem_nhds hr] with s hs hsJ
    have := (balance hJ hp hν hl hκ h hsJ).unique (hasDerivAt_const s (0 : ℝ))
    simp only [add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hs)
  have l0 : ∀ᶠ s in 𝓝 r, lam s = 0 := by
    filter_upwards [n0, hJ.mem_nhds hr] with s hs hsJ
    have := (h s hsJ).2.1
    rw [hs] at this
    have e : Real.exp (-(2 * lam s)) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at e; linarith
  have d0 : deriv lam r = 0 := by rw [(show lam =ᶠ[𝓝 r] fun _ => 0 from l0).deriv_eq]; simp
  have := (h r hr).1
  rw [d0, l0.self_of_nhds] at this
  have hr0 := (hp r hr).ne'
  have k : r ^ 2 * (κ * ρ r + 0) = 0 := by rw [← this]; simp
  have := near.self_of_nhds
  simp [hr0, hκ, this] at k

/-! ## The mass of the star -/

section Mass
variable {R M : ℝ} (hR : 0 < R) (hl2 : ∀ r ∈ Ioo 0 R, ContDiffAt ℝ 2 lam r) (hlc : ContinuousOn lam (Icc 0 R)) (hρ : ContinuousOn ρ (Icc 0 R)) (h : ∀ r ∈ Ioo 0 R, Three 0 (8 * π) ν lam ρ P r)
include hR hl2 hlc hρ h

omit hR in
/-- What is inside is the sum of the shells. -/
theorem inside_eq {r : ℝ} (hr : r ∈ Icc 0 R) : inside lam r = ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s := by
  have sub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc le_rfl hr.2
  have c : ContinuousOn (inside lam) (Icc 0 r) := by
    unfold inside
    exact (continuousOn_id.mul (continuousOn_const.sub (((hlc.mono sub).const_mul 2).neg.rexp))).div_const 2
  have i : ContinuousOn (fun s => 4 * π * s ^ 2 * ρ s) (Icc 0 r) := by
    have := hρ.mono sub
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 c (fun s hs => (mass_grows (hl2 s ⟨hs.1, hs.2.trans_le hr.2⟩) (h s ⟨hs.1, hs.2.trans_le hr.2⟩)).congr_deriv (by ring : _ = 4 * π * s ^ 2 * ρ s)) (by rw [← uIcc_of_le hr.1] at i; exact i.intervalIntegrable)
  rw [e]; simp [inside]

/-- **The mass of the star is what is inside it.** -/
theorem star_mass (surface : Real.exp (-(2 * lam R)) = 1 - 2 * M / R) : M = ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r := by
  rw [← inside_eq hl2 hlc hρ h ⟨hR.le, le_rfl⟩, inside, surface]; field_simp; ring

/-- **And it is less than what its parts weigh**, shell by shell in their true thickness. -/
theorem lighter (pos : ∀ r ∈ Ioc 0 R, 0 < ρ r) (surface : Real.exp (-(2 * lam R)) = 1 - 2 * M / R) :
    M < ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r / √(1 - 2 * inside lam r / r) := by
  have back : ∀ r ∈ Ioc 0 R, 1 - 2 * inside lam r / r = Real.exp (-(2 * lam r)) := fun r hr => by
    have := hr.1.ne'; rw [inside]; field_simp; ring
  have same : ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r / √(1 - 2 * inside lam r / r) = ∫ r in (0 : ℝ)..R, 4 * π * r ^ 2 * ρ r * Real.exp (lam r) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [uIoc_of_le hR.le] at hr
    rw [back r hr, show -(2 * lam r) = -lam r + -lam r by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le, Real.exp_neg, div_inv_eq_mul]
  have up : ∀ r ∈ Ioc 0 R, 0 < lam r := fun r hr => by
    have i : 0 < inside lam r := by
      rw [inside_eq hl2 hlc hρ h ⟨hr.1.le, hr.2⟩]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) hr.1
      · have c : ContinuousOn (fun s => 4 * π * s ^ 2 * ρ s) (uIcc 0 r) := by
          rw [uIcc_of_le hr.1.le]
          have := hρ.mono (Icc_subset_Icc le_rfl hr.2)
          fun_prop
        exact c.intervalIntegrable
      · have := pos s ⟨hs.1, (hs.2.trans_le hr.2).le⟩
        have := hs.1
        positivity
    have b := back r hr
    have : Real.exp (-(2 * lam r)) < 1 := by rw [← b]; have := div_pos (mul_pos two_pos i) hr.1; linarith
    rw [Real.exp_lt_one_iff] at this; linarith
  rw [same, star_mass hR hl2 hlc hρ h surface]
  have c1 : ContinuousOn (fun r => 4 * π * r ^ 2 * ρ r) (Icc 0 R) := by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR c1 (c1.mul hlc.rexp) (fun r hr => ?_) ⟨R, ⟨hR.le, le_rfl⟩, ?_⟩
  · have a := pos r hr
    have b := Real.one_le_exp (up r hr).le
    have : 0 ≤ 4 * π * r ^ 2 * ρ r := by positivity
    nlinarith
  · have a := pos R ⟨hR, le_rfl⟩
    have b := Real.one_lt_exp_iff.2 (up R ⟨hR, le_rfl⟩)
    have : 0 < 4 * π * R ^ 2 * ρ R := by positivity
    nlinarith

end Mass

end RH.MatterFalls
