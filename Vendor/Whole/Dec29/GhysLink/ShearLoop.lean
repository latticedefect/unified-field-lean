import Vendor.Whole.Dec29.GhysLink.Paths

/-!
# The loop of one shear links the trefoil once

Tom, 2026-12-29: "Prove Ghys's step".

* High in the cusp the lattices `τ ∈ [iY, iY + 1]` are a small ring `q = R e^{it}` in the disc of `q = e^{2πiτ}`, where `E₄ = 1 + 240 q + …` and `E₆ = 1 − 504 q − …` (`E4c`, `E6c`). The disc meets the knot at `q = 0` only (`disc_off`).
* `ring_cross`: a ring in the disc that is made larger until it passes over `q = 0` crosses the knot, cleanly: the speed is `155520 r²` (`ring_speed`), with the `240` and `−504` in it.
* **`ring_link`**: before that it can be drawn together to a point, so its number is `0`; after it, by `Crossing.jump`, it is `1`.
* **`F_shear`**: so the integral along the shear `τ ↦ τ + 1` is one turn, `4π`, from every lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink
open scoped UpperHalfPlane

/-! ## 1. The derivative of the drawing at the point `(1, 1)` of the knot -/

/-- The drawing in space of a vector of any length. -/
theorem st_norm4 (v : V4) : st (norm4 v) = ![v 0 / (√(v ⬝ᵥ v) - v 3), v 1 / (√(v ⬝ᵥ v) - v 3), v 2 / (√(v ⬝ᵥ v) - v 3)] := by
  by_cases h : √(v ⬝ᵥ v) = 0
  · have z : v = 0 := by
      by_contra k
      have p := d4_pos k
      have p' : 0 < v ⬝ᵥ v := by rw [unit_iff]; simpa [d4] using p
      exact (Real.sqrt_pos.2 p').ne' h
    rw [z]; funext i; fin_cases i <;> simp [norm4, st]
  · funext i
    have e : ∀ j, norm4 v j = v j / √(v ⬝ᵥ v) := fun j => by rw [norm4, Pi.smul_apply, smul_eq_mul]; ring
    have d : 1 - v 3 / √(v ⬝ᵥ v) = (√(v ⬝ᵥ v) - v 3) / √(v ⬝ᵥ v) := by field_simp
    fin_cases i
    · change norm4 v 0 / (1 - norm4 v 3) = v 0 / (√(v ⬝ᵥ v) - v 3); rw [e, e, d, div_div_div_cancel_right₀ h]
    · change norm4 v 1 / (1 - norm4 v 3) = v 1 / (√(v ⬝ᵥ v) - v 3); rw [e, e, d, div_div_div_cancel_right₀ h]
    · change norm4 v 2 / (1 - norm4 v 3) = v 2 / (√(v ⬝ᵥ v) - v 3); rw [e, e, d, div_div_div_cancel_right₀ h]

/-- The derivative of the drawing in the direction `v'`, at `(1, 0, 1, 0)`. -/
theorem draw_deriv {v : ℝ → V4} {v' : V4} {s : ℝ} (hv : HasDerivAt v v' s) (h : v s = ![1, 0, 1, 0]) :
    HasDerivAt (fun s => st (norm4 (v s))) ![v' 0 / √2 - ((v' 0 + v' 2) / √2 - v' 3) / 2, v' 1 / √2, v' 2 / √2 - ((v' 0 + v' 2) / √2 - v' 3) / 2] s := by
  have c := fun i => hasDerivAt_pi.1 hv i
  have v0 : v s 0 = 1 := by rw [h]; rfl
  have v1 : v s 1 = 0 := by rw [h]; rfl
  have v2 : v s 2 = 1 := by rw [h]; rfl
  have v3 : v s 3 = 0 := by rw [h]; rfl
  have s2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have dt : HasDerivAt (fun s => v s ⬝ᵥ v s) (2 * (v' 0 + v' 2)) s := by
    simp only [unit_iff]
    have := (((c 0).fun_pow 2).fun_add ((c 1).fun_pow 2)).fun_add ((c 2).fun_pow 2) |>.fun_add ((c 3).fun_pow 2)
    refine this.congr_deriv ?_
    rw [v0, v1, v2, v3]; norm_num; ring
  have d2 : v s ⬝ᵥ v s = 2 := by rw [unit_iff, v0, v1, v2, v3]; norm_num
  have dn : HasDerivAt (fun s => √(v s ⬝ᵥ v s) - v s 3) ((v' 0 + v' 2) / √2 - v' 3) s := by
    have := (dt.sqrt (by rw [d2]; norm_num)).fun_sub (c 3)
    refine this.congr_deriv ?_
    rw [d2]; field_simp
  have n : √(v s ⬝ᵥ v s) - v s 3 = √2 := by rw [d2, v3, sub_zero]
  simp only [st_norm4]
  refine hasDerivAt_pi.2 fun i => ?_
  have q : ∀ i, HasDerivAt (fun s => v s i / (√(v s ⬝ᵥ v s) - v s 3)) (v' i / √2 - v s i * ((v' 0 + v' 2) / √2 - v' 3) / 2) s := fun i => by
    have := (c i).fun_div dn (by rw [n]; exact s2.ne')
    refine this.congr_deriv ?_
    rw [n, sq, ss]; field_simp; rw [sq, ss]
  fin_cases i
  · have := q 0; rw [v0, one_mul] at this; exact this
  · have := q 1; rw [v1, zero_mul, zero_div, sub_zero] at this; exact this
  · have := q 2; rw [v2, one_mul] at this; exact this

/-- The derivative of the lift at `z = w = 1`. -/
theorem lift4_deriv {z w : ℝ → ℂ} {a b : ℂ} {s : ℝ} (hz : HasDerivAt z a s) (hw : HasDerivAt w b s) (z1 : z s = 1) (w1 : w s = 1) :
    HasDerivAt (fun s => lift4 (z s) (w s)) ![a.re, a.im, b.re - (3 * a.re + 2 * b.re) / 12, b.im] s ∧ lift4 (z s) (w s) = ![1, 0, 1, 0] := by
  have re : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' s → HasDerivAt (fun s => (f s).re) f'.re s := fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have im : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' s → HasDerivAt (fun s => (f s).im) f'.im s := fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
  have nz : HasDerivAt (fun s => Complex.normSq (z s)) (2 * a.re) s := by
    simp only [Complex.normSq_apply]
    have := ((re hz).fun_mul (re hz)).fun_add ((im hz).fun_mul (im hz))
    refine this.congr_deriv ?_; rw [z1]; simp; ring
  have nw : HasDerivAt (fun s => Complex.normSq (w s)) (2 * b.re) s := by
    simp only [Complex.normSq_apply]
    have := ((re hw).fun_mul (re hw)).fun_add ((im hw).fun_mul (im hw))
    refine this.congr_deriv ?_; rw [w1]; simp; ring
  have n1 : nn (z s) (w s) = 1 := by simp [nn, z1, w1]
  have dn : HasDerivAt (fun s => nn (z s) (w s)) (3 * a.re + 2 * b.re) s := by
    unfold nn
    have := ((nz.fun_pow 3).fun_add (nw.fun_pow 2)).div_const 2
    refine this.congr_deriv ?_; rw [z1, w1]; simp; ring
  have dm : HasDerivAt (fun s => nn (z s) (w s) ^ (-(1 / 12) : ℝ)) (-((3 * a.re + 2 * b.re) / 12)) s := by
    have := dn.rpow_const (p := (-(1 / 12) : ℝ)) (Or.inl (by rw [n1]; exact one_ne_zero))
    refine this.congr_deriv ?_; rw [n1, Real.one_rpow]; ring
  have m1 : nn (z s) (w s) ^ (-(1 / 12) : ℝ) = 1 := by rw [n1, Real.one_rpow]
  constructor
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact re hz
    · exact im hz
    · have := dm.fun_mul (re hw)
      rw [m1, w1] at this
      refine this.congr_deriv ?_; change _ = b.re - (3 * a.re + 2 * b.re) / 12; simp only [Complex.one_re]; ring
    · have := dm.fun_mul (im hw)
      rw [m1, w1] at this
      refine this.congr_deriv ?_; change _ = b.im; simp only [Complex.one_im]; ring
  · rw [z1, w1] at m1
    simp only [lift4, z1, w1, m1]; simp

/-! ## 2. The disc -/

def E4c : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 ModularForm.E₄
def E6c : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 ModularForm.E₆

theorem E4c_diff {q : ℂ} (h : ‖q‖ < 1) : DifferentiableAt ℂ E4c q := ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos (by simp) h
theorem E6c_diff {q : ℂ} (h : ‖q‖ < 1) : DifferentiableAt ℂ E6c q := ModularFormClass.differentiableAt_cuspFunction ModularForm.E₆ one_pos (by simp) h

theorem E4c_q (τ : ℍ) : E4c (Function.Periodic.qParam 1 τ) = ModularForm.E₄ τ := SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ (by simp) one_ne_zero
theorem E6c_q (τ : ℍ) : E6c (Function.Periodic.qParam 1 τ) = ModularForm.E₆ τ := SlashInvariantFormClass.eq_cuspFunction ModularForm.E₆ τ (by simp) one_ne_zero

theorem E4c_zero : E4c 0 = 1 := by
  have h := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide)
  rw [UpperHalfPlane.qExpansion_coeff] at h
  change UpperHalfPlane.cuspFunction 1 ModularForm.E₄ 0 = 1
  simpa using h
theorem E6c_zero : E6c 0 = 1 := by
  have h := EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) (by decide)
  rw [UpperHalfPlane.qExpansion_coeff] at h
  change UpperHalfPlane.cuspFunction 1 ModularForm.E₆ 0 = 1
  simpa using h
theorem E4c_deriv : HasDerivAt E4c 240 0 := by
  have h := ModularForm.E₄_qExpansion_coeff_one
  rw [UpperHalfPlane.qExpansion_coeff] at h
  have k : deriv (UpperHalfPlane.cuspFunction 1 ModularForm.E₄) 0 = 240 := by simpa [iteratedDeriv_one] using h
  rw [← k]; exact (E4c_diff (by simp)).hasDerivAt
theorem E6c_deriv : HasDerivAt E6c (-504) 0 := by
  have h := ModularForm.E₆_qExpansion_coeff_one
  rw [UpperHalfPlane.qExpansion_coeff] at h
  have k : deriv (UpperHalfPlane.cuspFunction 1 ModularForm.E₆) 0 = -504 := by simpa [iteratedDeriv_one] using h
  rw [← k]; exact (E6c_diff (by simp)).hasDerivAt

/-- A point of the punctured disc is a lattice. -/
theorem disc_tau {q : ℂ} (h : ‖q‖ < 1) (h0 : q ≠ 0) : ∃ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) = q :=
  ⟨UpperHalfPlane.mk (Function.Periodic.invQParam 1 q) (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos h h0), Function.Periodic.qParam_right_inv one_ne_zero h0⟩

theorem disc_off {q : ℂ} (h : ‖q‖ < 1) (h0 : q ≠ 0) : E4c q ^ 3 ≠ E6c q ^ 2 := by
  obtain ⟨τ, rfl⟩ := disc_tau h h0
  rw [E4c_q, E6c_q]
  have := e46 τ.2
  rwa [e4, e6, UpperHalfPlane.ofComplex_apply] at this

theorem disc_ne {q : ℂ} (h : ‖q‖ < 1) : E4c q ≠ 0 ∨ E6c q ≠ 0 := by
  by_cases h0 : q = 0
  · rw [h0, E4c_zero]; exact Or.inl one_ne_zero
  · by_contra k
    push Not at k
    exact disc_off h h0 (by rw [k.1, k.2]; ring)

/-- The disc on the three-sphere. -/
def Dq (q : ℂ) : V4 := pt (E4c q) (E6c q)

theorem Dq_unit {q : ℂ} (h : ‖q‖ < 1) : Dq q ⬝ᵥ Dq q = 1 := pt_unit (disc_ne h)

theorem Dq_smooth {q : ℂ} (h : ‖q‖ < 1) : ContDiffAt ℝ 2 Dq q := by
  have o : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  exact pt_smooth (hol_smooth o (fun q hq => (E4c_diff hq).differentiableWithinAt) h 2) (hol_smooth o (fun q hq => (E6c_diff hq).differentiableWithinAt) h 2) (disc_ne h)

/-- **It meets the knot at `q = 0` only.** -/
theorem Dq_off {q : ℂ} (h : ‖q‖ < 1) (h0 : q ≠ 0) (u : ℝ) : Dq q ≠ knot u := pt_off_knot (disc_ne h) (disc_off h h0) u

theorem Dq_zero : Dq 0 = knot 0 := by
  have n : nn 1 1 = 1 := by simp [nn]
  have l : lift4 1 1 = ![1, 0, 1, 0] := by simp only [lift4, n, Real.one_rpow]; simp
  have d : (![1, 0, 1, 0] : V4) ⬝ᵥ ![1, 0, 1, 0] = 2 := by rw [unit_iff]; simp; norm_num
  rw [Dq, E4c_zero, E6c_zero, pt, l, norm4, d]
  funext i; fin_cases i <;> simp [knot]

theorem knot_pole (u : ℝ) : knot u ≠ pole := fun h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have s : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  simp only [knot, pole, cons_val_zero, cons_val_one, div_eq_zero_iff, s, or_false] at h0 h1
  have := Real.sin_sq_add_cos_sq (2 * u)
  rw [h0, h1] at this; norm_num at this

/-! ## 3. Rings in the disc -/

/-- A ring that moves in the disc without meeting `q = 0` keeps its linking number with the knot. -/
theorem disc_const {q : ℝ × ℝ → ℂ} (hq : ContDiff ℝ 2 q) (h1 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t, ‖q (p, t)‖ < 1) (h0 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t, q (p, t) ≠ 0) (cl : ∀ p t, q (p, t + 2 * Real.pi) = q (p, t)) :
    (Loop fun t => Dq (q (0, t))) ∧ (Loop fun t => Dq (q (1, t))) ∧ I (fun t => Dq (q (0, t))) knot = I (fun t => Dq (q (1, t))) knot := by
  have sm : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t, ContDiffAt ℝ 2 (fun z => Dq (q z)) (p, t) := fun p hp t => ContDiffAt.comp (p, t) (g := Dq) (Dq_smooth (h1 p hp t)) hq.contDiffAt
  have L : ∀ p : Icc (0 : ℝ) 1, Loop fun t => Dq (q (p, t)) := fun p =>
    ⟨contDiff_iff_contDiffAt.2 fun t => (ContDiffAt.comp t (g := fun z => Dq (q z)) (sm p p.2 t) (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by norm_num), fun t => by rw [cl], fun t => Dq_unit (h1 p p.2 t)⟩
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨c1, c2⟩ := slice_cont sm
  exact ⟨L ⟨0, by simp⟩, L ⟨1, by simp⟩, I_const (P := Icc (0 : ℝ) 1) (X := fun p t => Dq (q (p, t))) (Y := fun _ => knot) L (fun _ => knot_loop) c1 c2 (knot_loop.smooth.continuous.comp continuous_snd)
    ((knot_loop.smooth.continuous_deriv le_rfl).comp continuous_snd) (fun p t u => Dq_off (h1 p p.2 t) (h0 p p.2 t) u) ⟨0, by simp⟩ ⟨1, by simp⟩⟩

/-- The unit ring. -/
def eu (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
theorem eu_norm (t : ℝ) : ‖eu t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem eu_closed (t : ℝ) : eu (t + 2 * Real.pi) = eu t := by
  rw [eu, eu]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
theorem eu_smooth : ContDiff ℝ 2 eu := (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
theorem eu_deriv (t : ℝ) : HasDerivAt eu (Complex.I * eu t) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h
  exact this.congr_deriv (by rw [eu]; ring)
theorem eu_pi : eu Real.pi = -1 := by rw [eu, Complex.exp_pi_mul_I]

/-- The ring with its centre at `r`, whose radius passes through `r`. -/
def rq (r : ℝ) (p : ℝ × ℝ) : ℂ := (r : ℂ) + ((r * (1 + Real.sin p.1 / 2) : ℝ) : ℂ) * eu p.2

theorem rq_smooth (r : ℝ) : ContDiff ℝ 2 (rq r) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.add ((Real.contDiff_sin.comp contDiff_fst).div_const 2)))).mul (eu_smooth.comp contDiff_snd))

theorem rq_norm {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) : ‖rq r p‖ < 3 * r := by
  have a := abs_le.1 (Real.abs_sin_le_one p.1)
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, eu_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (mul_nonneg hr.le (by linarith [a.1]))]
  nlinarith [a.2]

theorem rq_zero {r : ℝ} (hr : 0 < r) {s t : ℝ} (h : rq r (s, t) = 0) : Real.sin s = 0 ∧ eu t = -1 := by
  have a := abs_le.1 (Real.abs_sin_le_one s)
  have e : ((r * (1 + Real.sin s / 2) : ℝ) : ℂ) * eu t = -(r : ℂ) := by rw [rq] at h; linear_combination h
  have n := congrArg norm e
  rw [norm_mul, eu_norm, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (mul_nonneg hr.le (by linarith [a.1]))] at n
  have s0 : Real.sin s = 0 := by
    have : r * Real.sin s = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  refine ⟨s0, ?_⟩
  rw [s0] at e
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : (r : ℂ) * eu t = (r : ℂ) * (-1) := by push_cast at e; linear_combination e
  exact mul_left_cancel₀ r0 this

/-- The ring in space, and the knot in space. -/
def Γr (r s t : ℝ) : V3 := st (Dq (rq r (s, t)))
def Δr (_ u : ℝ) : V3 := st (knot u)

theorem knot_one {y : ℝ} (hy : |y| ≤ Real.pi) (h : knot y = knot 0) : y = 0 := by
  have s2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have h0 := congrFun h 0; have h2 := congrFun h 2
  simp only [knot, cons_val_zero, cons_val, mul_zero, Real.cos_zero] at h0 h2
  have c2 : Real.cos (2 * y) = 1 := by field_simp at h0; exact h0
  have c3 : Real.cos (3 * y) = 1 := by field_simp at h2; exact h2
  have c1 : Real.cos y = 1 := by
    rw [Real.cos_two_mul] at c2; rw [Real.cos_three_mul] at c3
    have q : Real.cos y ^ 2 = 1 := by linarith
    have : Real.cos y ^ 3 = Real.cos y := by rw [pow_succ, q, one_mul]
    linarith
  have b := abs_le.1 hy
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 c1

/-- **The ring crosses the knot at `s = 0`**, in one point. -/
theorem ring_cross {r : ℝ} (hr : 0 < r) (hr1 : 3 * r ≤ 1) (np : ∀ q : ℂ, ‖q‖ < 3 * r → Dq q ≠ pole) : Crossing (Γr r) Δr 1 Real.pi 0 := by
  have lt1 : ∀ p, ‖rq r p‖ < 1 := fun p => (rq_norm hr p).trans_le hr1
  have x3 : ∀ p, Dq (rq r p) 3 ≠ 1 := fun p => three_ne (Dq_unit (lt1 p)) (np _ (rq_norm hr p))
  have k3 : ∀ u, knot u 3 ≠ 1 := fun u => three_ne (knot_unit u) (knot_pole u)
  have hit : ∀ {s t u : ℝ}, Γr r s t = Δr s u → rq r (s, t) = 0 ∧ knot u = knot 0 := fun {s t u} h => by
    have e : Dq (rq r (s, t)) = knot u := by
      by_contra k
      exact st_ne (Dq_unit (lt1 _)) (knot_unit u) (x3 _) (k3 u) k (sub_eq_zero.2 h)
    have z : rq r (s, t) = 0 := by by_contra k; exact Dq_off (lt1 _) k u e
    exact ⟨z, by rw [← e, z, Dq_zero]⟩
  exact
    { smooth₁ := contDiff_iff_contDiffAt.2 fun p => st_contDiffAt (ContDiffAt.comp p (g := Dq) (Dq_smooth (lt1 p)) (rq_smooth r).contDiffAt) (x3 p)
      smooth₂ := contDiff_iff_contDiffAt.2 fun p => st_contDiffAt (ContDiffAt.comp p (g := knot) (contDiff_pi.2 (fun i => by
        fin_cases i
        · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
        · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
        · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
        · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)).contDiffAt contDiffAt_snd) (k3 p.2)
      closed₁ := fun s t => by simp only [Γr, rq, eu_closed]
      closed₂ := fun s t => by simp only [Δr, knot_loop.closed]
      pos := one_pos
      apart := fun s h1 h0 t u e => by
        have z := (rq_zero hr (hit e).1).1
        have b := abs_le.1 h1
        have := Real.pi_gt_three
        exact h0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 z)
      meet := by
        have : rq r (0, Real.pi) = 0 := by simp [rq, eu_pi]
        rw [Γr, Δr, this, Dq_zero]
      once := fun x y hx hy e => by
        obtain ⟨z, k⟩ := hit e
        have e1 := (rq_zero hr z).2
        have : eu x = 1 := by
          have : eu (Real.pi + x) = eu Real.pi * eu x := by rw [eu, eu, eu, ← Complex.exp_add]; push_cast; ring_nf
          rw [this, eu_pi] at e1; linear_combination -e1
        have c : Real.cos x = 1 := by
          have := congrArg Complex.re this
          rwa [eu, Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
        have b := abs_le.1 hx
        rw [zero_add] at k
        exact ⟨(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 c, knot_one hy k⟩ }

/-- The velocity in space of a path in the disc through `q = 0`. -/
theorem disc_vel {q : ℝ → ℂ} {k : ℂ} {s : ℝ} (hq : HasDerivAt q k s) (h0 : q s = 0) : HasDerivAt (fun s => st (Dq (q s))) ![360 * k.re / √2 - 252 * k.im, 240 * k.im / √2, -(360 * k.re) / √2 - 252 * k.im] s := by
  have up : ∀ {f : ℂ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 → HasDerivAt (fun s => f (q s)) (f' * k) s := fun {f f'} h => by
    rw [← h0] at h
    exact HasDerivAt.comp s h hq
  obtain ⟨d, e⟩ := lift4_deriv (up E4c_deriv) (up E6c_deriv) (by rw [h0, E4c_zero]) (by rw [h0, E6c_zero])
  refine (draw_deriv d e).congr_deriv ?_
  have a1 : ((240 : ℂ) * k).re = 240 * k.re := by simp
  have a2 : ((240 : ℂ) * k).im = 240 * k.im := by simp
  have a3 : ((-504 : ℂ) * k).re = -504 * k.re := by simp
  have a4 : ((-504 : ℂ) * k).im = -504 * k.im := by simp
  funext i; fin_cases i
  · change ((240 : ℂ) * k).re / √2 - ((((240 : ℂ) * k).re + (((-504 : ℂ) * k).re - (3 * ((240 : ℂ) * k).re + 2 * ((-504 : ℂ) * k).re) / 12)) / √2 - ((-504 : ℂ) * k).im) / 2 = 360 * k.re / √2 - 252 * k.im
    rw [a1, a3, a4]; ring
  · change ((240 : ℂ) * k).im / √2 = 240 * k.im / √2
    rw [a2]
  · change (((-504 : ℂ) * k).re - (3 * ((240 : ℂ) * k).re + 2 * ((-504 : ℂ) * k).re) / 12) / √2 - ((((240 : ℂ) * k).re + (((-504 : ℂ) * k).re - (3 * ((240 : ℂ) * k).re + 2 * ((-504 : ℂ) * k).re) / 12)) / √2 - ((-504 : ℂ) * k).im) / 2 = -(360 * k.re) / √2 - 252 * k.im
    rw [a1, a3, a4]; ring

theorem knot_vel : HasDerivAt (fun u => st (knot u)) ![3 / 2, √2, 3 / 2] 0 := by
  have s2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have k : HasDerivAt knot ![0, 2 / √2, 0, 3 / √2] 0 := hasDerivAt_pi.2 fun i => by
    have l : ∀ c : ℝ, HasDerivAt (fun u : ℝ => c * u) c 0 := fun c => by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    fin_cases i
    · exact ((l 2).cos.div_const (√2)).congr_deriv (by simp)
    · exact ((l 2).sin.div_const (√2)).congr_deriv (by simp)
    · exact ((l 3).cos.div_const (√2)).congr_deriv (by simp)
    · exact ((l 3).sin.div_const (√2)).congr_deriv (by simp)
  refine (st_deriv k (by simp [knot])).congr_deriv ?_
  funext i; fin_cases i
  · simp [dst, knot]; field_simp; linarith
  · simp [dst, knot]
  · simp [dst, knot]; field_simp; linarith

/-- **The crossing is clean**: its speed is `155520 r²`. -/
theorem ring_speed (r : ℝ) : speed (Γr r) Δr Real.pi 0 = 155520 * r ^ 2 := by
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have s2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have a : HasDerivAt (fun s => rq r (s, Real.pi)) ((-(r / 2) : ℝ) : ℂ) 0 := by
    have h : HasDerivAt (fun s : ℝ => r * (1 + Real.sin s / 2)) (r / 2) 0 := by
      have := (((Real.hasDerivAt_sin 0).div_const 2).const_add 1).const_mul r
      exact this.congr_deriv (by rw [Real.cos_zero]; ring)
    have := ((h.ofReal_comp).mul_const (eu Real.pi)).const_add (r : ℂ)
    exact this.congr_deriv (by rw [eu_pi]; push_cast; ring)
  have b : HasDerivAt (fun t => rq r (0, t)) (-(r : ℂ) * Complex.I) Real.pi := by
    have := ((eu_deriv Real.pi).const_mul (((r * (1 + Real.sin 0 / 2) : ℝ)) : ℂ)).const_add (r : ℂ)
    exact this.congr_deriv (by rw [eu_pi, Real.sin_zero]; push_cast; ring)
  have z : rq r (0, Real.pi) = 0 := by simp [rq, eu_pi]
  have va := (disc_vel a z).sub_const (st (knot 0))
  have vb := disc_vel b z
  have e1 : (fun s => Γr r s Real.pi - Δr s 0) = fun s => st (Dq (rq r (s, Real.pi))) - st (knot 0) := rfl
  have e2 : Γr r 0 = fun t => st (Dq (rq r (0, t))) := rfl
  have e3 : Δr 0 = fun u => st (knot u) := rfl
  rw [speed, e1, e2, e3, va.deriv, vb.deriv, knot_vel.deriv]
  have r1 : (((-(r / 2) : ℝ)) : ℂ).re = -(r / 2) := Complex.ofReal_re _
  have r2 : (((-(r / 2) : ℝ)) : ℂ).im = 0 := Complex.ofReal_im _
  have r3 : (-(r : ℂ) * Complex.I).re = 0 := by simp
  have r4 : (-(r : ℂ) * Complex.I).im = -r := by simp
  simp only [det3, r1, r2, r3, r4, cons_val_zero, cons_val_one, cons_val]
  field_simp
  ring_nf
  rw [show √2 ^ 2 = 2 by rw [sq, ss]]
  ring

/-- **A small ring round the knot is linked with it once.** -/
theorem ring_link : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ (Loop fun t => Dq ((R : ℂ) * eu t)) ∧ I (fun t => Dq ((R : ℂ) * eu t)) knot = 1 := by
  have c0 : ContinuousAt Dq 0 := (Dq_smooth (by simp)).continuousAt
  have ne := c0.eventually_ne (by rw [Dq_zero]; exact knot_pole 0)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ne
  set r := min ε 1 / 3 with hr
  have r0 : 0 < r := by have := lt_min hε one_pos; positivity
  have r1 : 3 * r ≤ 1 := by rw [hr]; linarith [min_le_right ε 1]
  have np : ∀ q : ℂ, ‖q‖ < 3 * r → Dq q ≠ pole := fun q hq => hb (by rw [dist_zero_right]; refine hq.trans_le ?_; rw [hr]; linarith [min_le_left ε 1])
  have X := ring_cross r0 r1 np
  have J := X.jump (by rw [ring_speed]; positivity) one_pos le_rfl (s' := -1) (by norm_num) le_rfl
  rw [ring_speed, sgn, if_pos (by positivity)] at J
  have s1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have s1' : Real.sin 1 ≤ 1 := Real.sin_le_one 1
  have lt1 : ∀ p, ‖rq r p‖ < 1 := fun p => (rq_norm r0 p).trans_le r1
  have cN : ∀ c : ℝ, 0 ≤ c → ‖(c : ℂ)‖ = c := fun c hc => by rw [Complex.norm_real, Real.norm_of_nonneg hc]
  -- the ring before the crossing can be drawn together
  set ρ := r * (1 + Real.sin (-1) / 2) with hρ
  have ρ0 : 0 < ρ := by rw [hρ, Real.sin_neg]; exact mul_pos r0 (by linarith)
  have ρ1 : ρ < r := by rw [hρ, Real.sin_neg]; nlinarith
  obtain ⟨-, L1, I1⟩ := disc_const (q := fun p => (r : ℂ) + ((p.1 * ρ : ℝ) : ℂ) * eu p.2) (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul (eu_smooth.comp contDiff_snd)))
    (fun p hp t => by
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, eu_norm, cN r r0.le, cN _ (mul_nonneg hp.1 ρ0.le)]
      have := mul_le_of_le_one_left ρ0.le hp.2
      linarith)
    (fun p hp t h => by
      have n := congrArg norm (show ((p * ρ : ℝ) : ℂ) * eu t = -(r : ℂ) by linear_combination h)
      rw [norm_mul, eu_norm, norm_neg, cN r r0.le, cN _ (mul_nonneg hp.1 ρ0.le)] at n
      have := mul_le_of_le_one_left ρ0.le hp.2
      linarith) (fun p t => by simp only [eu_closed])
  have z : (fun t => Dq ((r : ℂ) + (((0 : ℝ) * ρ : ℝ) : ℂ) * eu t)) = fun _ => Dq r := funext fun t => by simp
  simp only at I1 L1
  rw [z, I_still, one_mul] at I1
  rw [one_mul] at L1
  -- the ring after it can be moved to the centre
  set R := r * (1 + Real.sin 1 / 2) with hR
  have R0 : r < R := by rw [hR]; nlinarith
  have R1 : R < 2 * r := by rw [hR]; nlinarith
  obtain ⟨L2, L3, I2⟩ := disc_const (q := fun p => ((p.1 * r : ℝ) : ℂ) + (R : ℂ) * eu p.2) ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).add (contDiff_const.mul (eu_smooth.comp contDiff_snd)))
    (fun p hp t => by
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, eu_norm, cN R (by linarith), cN _ (mul_nonneg hp.1 r0.le)]
      have := mul_le_of_le_one_left r0.le hp.2
      linarith)
    (fun p hp t h => by
      have n := congrArg norm (show (R : ℂ) * eu t = -((p * r : ℝ) : ℂ) by linear_combination h)
      rw [norm_mul, eu_norm, norm_neg, cN R (by linarith), cN _ (mul_nonneg hp.1 r0.le)] at n
      have := mul_le_of_le_one_left r0.le hp.2
      linarith) (fun p t => by simp only [eu_closed])
  have z0 : (fun t => Dq ((((0 : ℝ) * r : ℝ) : ℂ) + (R : ℂ) * eu t)) = fun t => Dq ((R : ℂ) * eu t) := funext fun t => by simp
  simp only at L2 L3 I2
  rw [z0] at L2 I2
  rw [one_mul] at L3 I2
  -- the two rings in space
  have g : ∀ s : ℝ, Loop (fun t => Dq (rq r (s, t))) → gaussLink (Γr r s) (Δr s) = I (fun t => Dq (rq r (s, t))) knot := fun s L => I_gauss L knot_loop (fun t => np _ (rq_norm r0 _)) knot_pole
  have G1 := g 1 L3
  have G2 := g (-1) L1
  have G1' : gaussLink (Γr r 1) (Δr 1) = I (fun t => Dq ((r : ℂ) + (R : ℂ) * eu t)) knot := G1
  have G2' : gaussLink (Γr r (-1)) (Δr (-1)) = I (fun t => Dq ((r : ℂ) + (ρ : ℂ) * eu t)) knot := G2
  rw [G1', G2', ← I1, ← I2, sub_zero] at J
  exact ⟨R, by linarith, by linarith, L2, J⟩

/-! ## 4. The shear -/

/-- **Along one shear the integral is one turn, `4π`.** -/
theorem F_shear {b : ℂ × ℂ} (hb : b ∈ Bas) : F b (sT b) = 4 * Real.pi := by
  have hπ := Real.pi_pos
  obtain ⟨R, R0, R1, -, hI⟩ := ring_link
  set Y := -Real.log R / (2 * Real.pi) with hY
  have Y0 : 0 < Y := div_pos (neg_pos.2 (Real.log_neg R0 R1)) (by positivity)
  let β : ℝ → ℂ × ℂ := fun t => (((t / (2 * Real.pi) : ℝ) : ℂ) + (Y : ℂ) * Complex.I, 0)
  have mem : ∀ t, β t ∈ Bas := fun t => by change 0 < (((t / (2 * Real.pi) : ℝ) : ℂ) + (Y : ℂ) * Complex.I).im; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]; linarith
  have sm : ∀ t, ContDiffAt ℝ 2 β t := fun t => (((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const _)).add contDiff_const).prodMk contDiff_const).contDiffAt
  have sh : ∀ t, β (t + 2 * Real.pi) = sT (β t) := fun t => by
    simp only [β, sT]
    refine Prod.ext ?_ rfl
    simp only; rw [add_div, div_self (by positivity)]; push_cast; ring
  obtain ⟨-, k⟩ := I_path (β := β) (fun t => ⟨sm t, mem t⟩) fun t => by rw [sh, Om_T]
  have e : (fun t => Om (β t)) = fun t => Dq ((R : ℂ) * eu t) := funext fun t => by
    have h := mem t
    have q : Function.Periodic.qParam 1 (β t).1 = (R : ℂ) * eu t := by
      have c : (R : ℂ) = Complex.exp ((Real.log R : ℝ) : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log R0]
      have y : (Real.log R : ℂ) = -(2 * Real.pi * Y : ℂ) := by
        have : Real.log R = -(2 * Real.pi * Y) := by rw [hY]; field_simp
        rw [this]; push_cast; ring
      rw [c, eu, ← Complex.exp_add, Function.Periodic.qParam, y]
      congr 1
      have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      simp only [β]; push_cast; field_simp
      linear_combination (2 * Real.pi * Y * 1 : ℂ) * Complex.I_sq
    have a4 := E4c_q (UpperHalfPlane.mk _ h)
    have a6 := E6c_q (UpperHalfPlane.mk _ h)
    simp only at a4 a6
    rw [Om, Dq, ← q, a4, a6, zz, ww, e4, e6, of_mk h]
    simp [β]
  have e2 := sh 0
  rw [zero_add] at e2
  rw [e, hI, mul_one, e2] at k
  have a := F_add hb (mem 0) (sT_mem (mem 0))
  have c := F_add hb (sT_mem (mem 0)) (sT_mem hb)
  have d := F_T (mem 0) hb
  have n := F_neg hb (mem 0)
  linarith

end RH.GhysLink
