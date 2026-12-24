import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Geometry
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Wheeler–DeWitt operator in polar coordinates

* `wdwOp`: the wave operator of the constant DeWitt metric; `wdwOp_eq`: it is `∑ G^{ab} ∂_a ∂_b`.
* `polar_form`: at `β(s, x, y)` it is `−½ s⁻² ∂_s(s² ∂_s) + ½ s⁻² y²(∂_x² + ∂_y²)`; `polar_form_hypLap`: that is
  `−½ s⁻² (∂_s(s² ∂_s) + hypLap)`, with the record's hyperbolic Laplacian.
* `pullback_dewitt`: the metric itself in these coordinates.

On the proof path: the hyperbolic Laplacian whose Hecke waves the record has is the spatial part of the Wheeler–DeWitt operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.DeWittWave

open RH.GravityLaw Filter Topology
open RH.WallLattice (betaVec)
open RH.Paths.Scattering (hypLap)
open scoped BigOperators Matrix

/-- The Wheeler–DeWitt operator: the wave operator of the DeWitt metric on complex functions. -/
def wdwOp (F : Coord 3 → ℂ) (v : Coord 3) : ℂ := waveOpC dewittMetric F v

/-- The metric is constant, so its Christoffel symbols vanish. -/
theorem christoffel_dewitt (k i j : Fin 3) (p : Coord 3) : christoffel dewittMetric k i j p = 0 := by
  have h : ∀ (a b c : Fin 3), coordPartial a (fun q : Coord 3 => dewittMetric q b c) p = 0 := by
    intro a b c
    have : (fun q : Coord 3 => dewittMetric q b c) = fun _ => dewittMetric p b c := rfl
    rw [this, coordPartial, fderiv_fun_const]
    rfl
  simp [christoffel, h]

/-- **The Wheeler–DeWitt operator is `∑ G^{ab} ∂_a ∂_b`**, with `G^{ab} = δ_{ab} − ½`. -/
theorem wdwOp_eq (F : Coord 3 → ℂ) (v : Coord 3) :
    wdwOp F v = ∑ a, ∑ b, (((if a = b then 1 else 0) - 1 / 2 : ℝ) : ℂ) * coordPartial a (coordPartial b F) v := by
  simp only [wdwOp, waveOpC, christoffel_dewitt, inverse_dewitt, Matrix.of_apply, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, sub_zero]

/-! ## 1. Derivatives along curves -/

/-- The chain rule along a curve, in partial derivatives. -/
theorem hasDerivAt_curve {F : Coord 3 → ℂ} {γ : ℝ → Coord 3} {γ' : Coord 3} {t : ℝ}
    (hF : DifferentiableAt ℝ F (γ t)) (hγ : ∀ a, HasDerivAt (fun u => γ u a) (γ' a) t) :
    HasDerivAt (fun u => F (γ u)) (∑ a, (γ' a : ℂ) * coordPartial a F (γ t)) t := by
  have h := hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 hγ)
  have e : fderiv ℝ F (γ t) γ' = ∑ a, (γ' a : ℂ) * coordPartial a F (γ t) := by
    conv_lhs => rw [← Finset.univ_sum_single γ']
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (Pi.single a (γ' a) : Coord 3) = γ' a • Pi.single a 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, coordPartial, Complex.real_smul]
  rw [← e]
  exact h

variable {F : Coord 3 → ℂ} {U : Set (Coord 3)}

/-- The partial derivatives of a `C²` function are differentiable. -/
theorem partial_differentiableAt (hF : ContDiffOn ℝ 2 F U) (hU : IsOpen U) {p : Coord 3} (hp : p ∈ U) (a : Fin 3) :
    DifferentiableAt ℝ (coordPartial a F) p := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  exact ((h.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)).clm_apply (differentiableAt_const _)

/-- The second partial derivatives of a `C²` function commute. -/
theorem partial_comm (hF : ContDiffOn ℝ 2 F U) (hU : IsOpen U) {p : Coord 3} (hp : p ∈ U) (a b : Fin 3) :
    coordPartial a (coordPartial b F) p = coordPartial b (coordPartial a F) p := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p := (h.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have key : ∀ i j : Fin 3, coordPartial i (coordPartial j F) p =
      fderiv ℝ (fderiv ℝ F) p (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ) : Coord 3) p)).fderiv
    show fderiv ℝ (fun q => fderiv ℝ F q (Pi.single j 1)) p (Pi.single i 1) = _
    rw [this]
    simp
  have hs : IsSymmSndFDerivAt ℝ F p :=
    (hF.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  rw [key, key, hs]

/-- The first and second derivatives of a `C²` function along a twice differentiable curve. -/
theorem second_deriv_curve (hF : ContDiffOn ℝ 2 F U) (hU : IsOpen U) {γ γ' : ℝ → Coord 3} {γ'' : Coord 3} {t : ℝ}
    (hγU : ∀ᶠ u in 𝓝 t, γ u ∈ U) (h1 : ∀ᶠ u in 𝓝 t, ∀ a, HasDerivAt (fun w => γ w a) (γ' u a) u)
    (h2 : ∀ a, HasDerivAt (fun w => γ' w a) (γ'' a) t) :
    HasDerivAt (fun u => deriv (fun w => F (γ w)) u)
      (∑ a, ((γ'' a : ℂ) * coordPartial a F (γ t) +
        (γ' t a : ℂ) * ∑ b, (γ' t b : ℂ) * coordPartial b (coordPartial a F) (γ t))) t := by
  have hev : (fun u => deriv (fun w => F (γ w)) u) =ᶠ[𝓝 t] fun u => ∑ a, (γ' u a : ℂ) * coordPartial a F (γ u) := by
    filter_upwards [hγU, h1] with u hu hu1
    exact (hasDerivAt_curve ((hF.differentiableOn two_ne_zero).differentiableAt (hU.mem_nhds hu)) hu1).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine HasDerivAt.fun_sum fun a _ => ?_
  exact (h2 a).ofReal_comp.mul
    (hasDerivAt_curve (partial_differentiableAt hF hU hγU.self_of_nhds a) h1.self_of_nhds)

/-! ## 2. The polar form -/

section
variable {s x y : ℝ}

/-- `∂_s β`. -/
def βs (x y : ℝ) : Coord 3 := ![x / y, (1 - x) / y, (x * (x - 1) + y ^ 2) / y]
/-- `∂_x β`. -/
def βx (s x y : ℝ) : Coord 3 := ![s / y, -s / y, s * (2 * x - 1) / y]
/-- `∂_x² β`. -/
def βxx (s y : ℝ) : Coord 3 := ![0, 0, 2 * s / y]
/-- `∂_y β`. -/
def βy (s x y : ℝ) : Coord 3 := ![-(s * x) / y ^ 2, -(s * (1 - x)) / y ^ 2, s - s * (x * (x - 1)) / y ^ 2]
/-- `∂_y² β`. -/
def βyy (s x y : ℝ) : Coord 3 := ![2 * (s * x) / y ^ 3, 2 * (s * (1 - x)) / y ^ 3, 2 * (s * (x * (x - 1))) / y ^ 3]

theorem hasDerivAt_s (s x y : ℝ) (a : Fin 3) : HasDerivAt (fun u => betaVec u x y a) (βs x y a) s := by
  fin_cases a
  · show HasDerivAt (fun u : ℝ => u * x / y) (x / y) s
    simpa using ((hasDerivAt_id s).mul_const x).div_const y
  · show HasDerivAt (fun u : ℝ => u * (1 - x) / y) ((1 - x) / y) s
    simpa using ((hasDerivAt_id s).mul_const (1 - x)).div_const y
  · show HasDerivAt (fun u : ℝ => u * (x * (x - 1) + y ^ 2) / y) ((x * (x - 1) + y ^ 2) / y) s
    simpa using ((hasDerivAt_id s).mul_const (x * (x - 1) + y ^ 2)).div_const y

theorem hasDerivAt_x (s x y : ℝ) (a : Fin 3) : HasDerivAt (fun u => betaVec s u y a) (βx s x y a) x := by
  have hi := hasDerivAt_id' x
  fin_cases a
  · show HasDerivAt (fun u : ℝ => s * u / y) (s / y) x
    exact ((hi.const_mul s).div_const y).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => s * (1 - u) / y) (-s / y) x
    exact (((hi.const_sub 1).const_mul s).div_const y).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => s * (u * (u - 1) + y ^ 2) / y) (s * (2 * x - 1) / y) x
    exact ((((hi.mul (hi.sub_const 1)).add_const (y ^ 2)).const_mul s).div_const y).congr_deriv (by ring)

theorem hasDerivAt_xx (s x y : ℝ) (a : Fin 3) : HasDerivAt (fun u => βx s u y a) (βxx s y a) x := by
  fin_cases a
  · exact hasDerivAt_const x (s / y)
  · exact hasDerivAt_const x (-s / y)
  · show HasDerivAt (fun u : ℝ => s * (2 * u - 1) / y) (2 * s / y) x
    exact (((((hasDerivAt_id' x).const_mul 2).sub_const 1).const_mul s).div_const y).congr_deriv (by ring)

theorem hasDerivAt_y (s x : ℝ) {y : ℝ} (hy : y ≠ 0) (a : Fin 3) :
    HasDerivAt (fun u => betaVec s x u a) (βy s x y a) y := by
  have hi := hasDerivAt_id' y
  fin_cases a
  · show HasDerivAt (fun u : ℝ => s * x / u) (-(s * x) / y ^ 2) y
    exact ((hasDerivAt_const y (s * x)).div hi hy).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => s * (1 - x) / u) (-(s * (1 - x)) / y ^ 2) y
    exact ((hasDerivAt_const y (s * (1 - x))).div hi hy).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => s * (x * (x - 1) + u ^ 2) / u) (s - s * (x * (x - 1)) / y ^ 2) y
    exact ((((hi.fun_pow 2).const_add (x * (x - 1))).const_mul s).div hi hy).congr_deriv (by
      push_cast
      field_simp
      ring)

theorem hasDerivAt_inv_sq (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun u : ℝ => c / u ^ 2) (-(2 * c) / y ^ 3) y :=
  ((hasDerivAt_const y c).div ((hasDerivAt_id' y).fun_pow 2) (pow_ne_zero 2 hy)).congr_deriv (by
    push_cast
    field_simp
    ring)

theorem hasDerivAt_yy (s x : ℝ) {y : ℝ} (hy : y ≠ 0) (a : Fin 3) :
    HasDerivAt (fun u => βy s x u a) (βyy s x y a) y := by
  fin_cases a
  · show HasDerivAt (fun u : ℝ => -(s * x) / u ^ 2) (2 * (s * x) / y ^ 3) y
    exact (hasDerivAt_inv_sq _ hy).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => -(s * (1 - x)) / u ^ 2) (2 * (s * (1 - x)) / y ^ 3) y
    exact (hasDerivAt_inv_sq _ hy).congr_deriv (by ring)
  · show HasDerivAt (fun u : ℝ => s - s * (x * (x - 1)) / u ^ 2) (2 * (s * (x * (x - 1))) / y ^ 3) y
    exact ((hasDerivAt_inv_sq _ hy).const_sub s).congr_deriv (by ring)

end

/-- **The polar form of the Wheeler–DeWitt operator.** For `F` of class `C²` on the nappe and `f(s, x, y) = F(β(s, x, y))`,
`wdwOp F` at `β(s, x, y)` is `−½ s⁻² ∂_s(s² ∂_s f) + ½ s⁻² y² (f_xx + f_yy)`. -/
theorem polar_form (hF : ContDiffOn ℝ 2 F nappe) {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    wdwOp F (betaVec s x y) =
      -(1 / 2) * ((s : ℂ) ^ 2)⁻¹ * deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => F (betaVec w x y)) u) s +
      1 / 2 * ((s : ℂ) ^ 2)⁻¹ * ((y : ℂ) ^ 2 *
        (deriv (fun u : ℝ => deriv (fun w : ℝ => F (betaVec s w y)) u) x +
          deriv (fun u : ℝ => deriv (fun w : ℝ => F (betaVec s x w)) u) y)) := by
  have hmem : betaVec s x y ∈ nappe := betaVec_mem hs hy
  have hpos : ∀ {t : ℝ}, 0 < t → ∀ᶠ u in 𝓝 t, 0 < u := fun ht => lt_mem_nhds ht
  -- the `s` direction
  have es1 : deriv (fun w : ℝ => F (betaVec w x y)) s = ∑ a, (βs x y a : ℂ) * coordPartial a F (betaVec s x y) :=
    (hasDerivAt_curve (γ := fun w => betaVec w x y)
      ((hF.differentiableOn two_ne_zero).differentiableAt (isOpen_nappe.mem_nhds hmem)) (hasDerivAt_s s x y)).deriv
  have es2 := second_deriv_curve (γ := fun w => betaVec w x y) (γ' := fun _ => βs x y) (γ'' := 0) (t := s) hF
    isOpen_nappe ((hpos hs).mono fun u hu => betaVec_mem hu hy) (Eventually.of_forall fun u => hasDerivAt_s u x y)
    (fun a => hasDerivAt_const s (βs x y a))
  have hsq : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (s : ℂ)) s := by
    simpa using ((hasDerivAt_id' s).ofReal_comp).fun_pow 2
  have es := (hsq.mul es2).deriv
  -- the `x` direction
  have ex := (second_deriv_curve (γ := fun w => betaVec s w y) (γ' := fun u => βx s u y) (γ'' := βxx s y) (t := x) hF
    isOpen_nappe (Eventually.of_forall fun u => betaVec_mem hs hy) (Eventually.of_forall fun u => hasDerivAt_x s u y)
    (hasDerivAt_xx s x y)).deriv
  -- the `y` direction
  have ey := (second_deriv_curve (γ := fun w => betaVec s x w) (γ' := fun u => βy s x u) (γ'' := βyy s x y) (t := y) hF
    isOpen_nappe ((hpos hy).mono fun u hu => betaVec_mem hs hu)
    ((hpos hy).mono fun u hu => hasDerivAt_y s x hu.ne') (hasDerivAt_yy s x hy.ne')).deriv
  have es' : deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => F (betaVec w x y)) u) s = _ := es
  rw [es', ex, ey, es1, wdwOp_eq]
  have c10 := partial_comm hF isOpen_nappe hmem 1 0
  have c20 := partial_comm hF isOpen_nappe hmem 2 0
  have c21 := partial_comm hF isOpen_nappe hmem 2 1
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  simp only [Fin.sum_univ_three, c10, c20, c21, βs, βx, βxx, βy, βyy, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply]
  generalize coordPartial 0 (coordPartial 0 F) (betaVec s x y) = P00
  generalize coordPartial 0 (coordPartial 1 F) (betaVec s x y) = P01
  generalize coordPartial 0 (coordPartial 2 F) (betaVec s x y) = P02
  generalize coordPartial 1 (coordPartial 1 F) (betaVec s x y) = P11
  generalize coordPartial 1 (coordPartial 2 F) (betaVec s x y) = P12
  generalize coordPartial 2 (coordPartial 2 F) (betaVec s x y) = P22
  generalize coordPartial 0 F (betaVec s x y) = P0
  generalize coordPartial 1 F (betaVec s x y) = P1
  generalize coordPartial 2 F (betaVec s x y) = P2
  simp
  field_simp
  ring

/-- **The Wheeler–DeWitt operator is the radial operator plus the hyperbolic Laplacian**:
`wdwOp F (β(s, x, y)) = −½ s⁻² (∂_s(s² ∂_s f) + hypLap f)`, with `hypLap = −y²(∂_x² + ∂_y²)` acting on `x + iy`. -/
theorem polar_form_hypLap (hF : ContDiffOn ℝ 2 F nappe) {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    wdwOp F (betaVec s x y) =
      -(1 / 2) * ((s : ℂ) ^ 2)⁻¹ *
        (deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => F (betaVec w x y)) u) s +
          hypLap (fun z => F (betaVec s z.re z.im)) (x + y * Complex.I)) := by
  rw [polar_form hF hs hy]
  simp only [hypLap, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

/-! ## 3. The metric in polar coordinates -/

/-- `(s, x, y)` as a point of `Coord 3` sent to `β(s, x, y)`. -/
def polarC (q : Coord 3) : Coord 3 := betaVec (q 0) (q 1) (q 2)

theorem jacobian_polarC {q : Coord 3} (hy : q 2 ≠ 0) :
    jacobian polarC q = Matrix.of fun a i => ![βs (q 1) (q 2) a, βx (q 0) (q 1) (q 2) a, βy (q 0) (q 1) (q 2) a] i := by
  have hd : ∀ a, DifferentiableAt ℝ (fun p : Coord 3 => polarC p a) q := by
    intro a
    fin_cases a
    · show DifferentiableAt ℝ (fun p : Coord 3 => p 0 * p 1 / p 2) q
      fun_prop (disch := exact hy)
    · show DifferentiableAt ℝ (fun p : Coord 3 => p 0 * (1 - p 1) / p 2) q
      fun_prop (disch := exact hy)
    · show DifferentiableAt ℝ (fun p : Coord 3 => p 0 * (p 1 * (p 1 - 1) + p 2 ^ 2) / p 2) q
      fun_prop (disch := exact hy)
  have line : ∀ (a i : Fin 3), HasDerivAt (fun t : ℝ => polarC (Function.update q i t) a)
      (coordPartial i (fun p => polarC p a) q) (q i) := by
    intro a i
    have h0 : HasFDerivAt (fun p : Coord 3 => polarC p a) (fderiv ℝ (fun p : Coord 3 => polarC p a) q)
        (Function.update q i (q i)) := by
      rw [Function.update_eq_self]; exact (hd a).hasFDerivAt
    exact h0.comp_hasDerivAt (q i) (hasDerivAt_update q i (q i))
  ext a i
  show coordPartial i (fun p => polarC p a) q = _
  fin_cases i
  · have h := line a 0
    have e : (fun t : ℝ => polarC (Function.update q 0 t) a) = fun t => betaVec t (q 1) (q 2) a := by
      funext t; simp [polarC]
    rw [e] at h
    exact h.unique (hasDerivAt_s _ _ _ a)
  · have h := line a 1
    have e : (fun t : ℝ => polarC (Function.update q 1 t) a) = fun t => betaVec (q 0) t (q 2) a := by
      funext t; simp [polarC]
    rw [e] at h
    exact h.unique (hasDerivAt_x _ _ _ a)
  · have h := line a 2
    have e : (fun t : ℝ => polarC (Function.update q 2 t) a) = fun t => betaVec (q 0) (q 1) t a := by
      funext t; simp [polarC]
    rw [e] at h
    exact h.unique (hasDerivAt_y _ _ hy a)

/-- **The DeWitt metric in polar coordinates is `−2 ds² + 2 s² (dx² + dy²)/y²`**: a cone over the hyperbolic plane. -/
theorem pullback_dewitt {q : Coord 3} (hy : q 2 ≠ 0) :
    pullback polarC dewittMetric q = Matrix.diagonal ![-2, 2 * q 0 ^ 2 / q 2 ^ 2, 2 * q 0 ^ 2 / q 2 ^ 2] := by
  unfold pullback
  rw [jacobian_polarC hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dewittMetric, Matrix.mul_apply, Fin.sum_univ_three, βs, βx, βy] <;> field_simp <;> ring

end RH.GravityLaw.DeWittWave
