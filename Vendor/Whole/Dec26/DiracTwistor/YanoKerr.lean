import Vendor.Whole.Dec26.DiracTwistor.YanoOperator
import Vendor.Whole.Dec26.DiracTwistor.YanoTableK
import Vendor.Whole.Dec26.DiracTwistor.DiracSeparation

/-!
# The electron's operator around a spinning hole, from the twistor's imaginary part

Tom, 2026-12-26: "Build it from Z's imaginary part and tie its constant to Carter's".

`holeOp M a` is `yanoOp` of `yano a`, the imaginary part of the two-index twistor, in the tree's Kerr metric.

* **`cov_yano`**: the derivative of `yano` is the volume of space, `∇_m f_{kj} = Σ sin θ ε_{mkj}`.
* **`fVec_kerr`**: in the twistor's frame `yano` is diagonal, with the entries `a cos θ, −a cos θ, i r, −i r`.
* **`holeOp_eq`**: the operator on any spinor field, component by component.
* **`holeOp_eigen`**, **`electron_constant`**: every separated solution of Dirac's equation is an eigenvector of it, and the eigenvalue is the constant `ℓ` of the separation.

**What it teaches.** The constant that splits the equation is the value of something: an operator made of the hole's own two-form. In the separated equations `ℓ` was only a number that has to be the same on both
sides; here it is what is measured.

The values `ℓ` can take are in `AngularValues.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.Identities RH.GravityLaw.KerrWave

variable {M a : ℝ} {q : Coord 4}

/-- **The derivative of the twistor's imaginary part is the volume of space**: `∇_m f_{kj} = Σ sin θ ε_{mkj}`, the volume contracted with `∂_t`. -/
theorem cov_yano (hq : q ∈ kerrDomain M a) (m k j : Fin 4) : covDeriv (kerrBL M a) (yano a) m k j q = Sig a (q 1) (q 2) * Real.sin (q 2) * epsS m k j := by
  rw [covDeriv_two_form (regular_BL hq) (coordPartial_BL hq) (raise_yano hq) (yano_antisymm a q), coordPartial_yano]
  exact alg_dyano (M := M) hq.1 hq.2.1 hq.2.2 (Sig_sin a _ _) rfl (Real.cos_sq' _) m k j

theorem epsS_cast : ∀ m k j : Fin 4, ((epsS m k j : ℝ) : ℂ) = epsS m k j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [epsS]

theorem yanoU_cast (a : ℝ) (q : Coord 4) : ∀ k j, ((yanoU a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) k j : ℝ) : ℂ) =
    uC a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) k j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [yanoU, uC, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val'] <;> push_cast <;> rfl

/-- **The twistor's imaginary part is diagonal in the frame**, with the entries `a cos θ, −a cos θ, i r, −i r`. -/
theorem fVec_kerr (hq : q ∈ kerrDomain M a) (A k : Fin 4) : fVec (kerrBL M a) (yano a) (kerrFrame M a) A q k =
    phiC a (q 1) (Real.cos (q 2)) Complex.I A * kerrFrame M a A q k := by
  have L := letters hq
  have hu : IsUnit (kerrBL M a q).det := isUnit_iff_ne_zero.2 (regular_BL hq).det
  have e : (kerrBL M a q)⁻¹ * yano a q = yanoU a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) := by
    rw [← raise_yano hq, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  simp only [fVec, e, yanoU_cast]
  exact alg_feigen L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c A k

theorem dForm_kerr (hq : q ∈ kerrDomain M a) (A B C : Fin 4) : dForm (kerrBL M a) (yano a) (kerrFrame M a) A B C q =
    d3C a (Real.sin (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C := by
  have L := letters hq
  simp only [dForm, cov_yano hq, Complex.ofReal_mul, epsS_cast]
  exact alg_d3 L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c A B C

/-- The electron's operator around the hole. -/
abbrev holeOp (M a : ℝ) (Ψ : Coord 4 → Fin 4 → ℂ) (q : Coord 4) : Fin 4 → ℂ := yanoOp (kerrBL M a) (kerrFrame M a) gam4 gam5 (yano a) Ψ q

/-- The sign of the hand of a component. -/
def hand : Fin 4 → ℂ := ![1, 1, -1, -1]

theorem gam5_mulVec (v : Fin 4 → ℂ) : ∀ x, (gam5 *ᵥ v) x = hand x * v x := by
  refine all4 ?_ ?_ ?_ ?_ <;> simp [gam5, hand, mulVec, dotProduct, Fin.sum_univ_four]

/-- **The operator of the twistor's imaginary part on any spinor field around the hole**, component by component. -/
theorem holeOp_eq (hq : q ∈ kerrDomain M a) (Ψ : Coord 4 → Fin 4 → ℂ) (x : Fin 4) : holeOp M a Ψ q x =
    hand x * (∑ A, phiC a (q 1) (Real.cos (q 2)) Complex.I A * ∑ z, gam4 A x z * frameD M a A (fun q => Ψ q z) q +
      ∑ y, kC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (rhoC a q) (rhoB a q) Complex.I x y * Ψ q y) := by
  have L := letters hq
  have h1 : ∀ A, spinDerV (kerrBL M a) (kerrFrame M a) gam4 Ψ (fVec (kerrBL M a) (yano a) (kerrFrame M a) A q) q =
      phiC a (q 1) (Real.cos (q 2)) Complex.I A • spinDer (kerrBL M a) (kerrFrame M a) gam4 Ψ A q := fun A => by
    rw [show fVec (kerrBL M a) (yano a) (kerrFrame M a) A q = fun k => phiC a (q 1) (Real.cos (q 2)) Complex.I A * kerrFrame M a A q k from funext (fVec_kerr hq A),
      spinDerV_smul, spinDerV_frame]
  have h2 : ∀ A z y, spinConn (kerrBL M a) (kerrFrame M a) gam4 A q z y = -(1 / 4) * ∑ B, ∑ C,
      wC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C * ∑ w, gam4 B z w * gam4 C w y := fun A z y => by
    rw [spinConn, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, spinOmega_kerr hq, gam4_mul]
  have h3 : ∀ y, ((1 / 6 : ℂ) • ∑ A, ∑ B, ∑ C, dForm (kerrBL M a) (yano a) (kerrFrame M a) A B C q • (gam4 A * gam4 B * gam4 C)) x y =
      tfC a (Real.sin (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I x y := fun y => by
    have h := alg_tf (a := a) (s := Real.sin (q 2)) (S := Sig a (q 1) (q 2)) (D := Del M a (q 1)) (R := rhoC a q) (Q := rhoB a q) (i := Complex.I) x y
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dForm_kerr hq, Matrix.mul_apply]
    rw [h]; ring
  rw [holeOp, yanoOp, gam5_mulVec]
  congr 1
  simp only [h1, mulVec_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h4 : ∀ A, (gam4 A *ᵥ spinDer (kerrBL M a) (kerrFrame M a) gam4 Ψ A q) x =
      ∑ z, gam4 A x z * frameD M a A (fun q => Ψ q z) q + ∑ z, gam4 A x z * ∑ y, spinConn (kerrBL M a) (kerrFrame M a) gam4 A q z y * Ψ q y := fun A => by
    simp only [mulVec, dotProduct, spinDer, Pi.add_apply, frameD, mul_add, Finset.sum_add_distrib]
  simp only [h4, mul_add, Finset.sum_add_distrib, add_assoc]
  congr 1
  simp only [← alg_K L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c x, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [h2]
    have := sum_swap (fun A z => phiC a (q 1) (Real.cos (q 2)) Complex.I A * gam4 A x z)
      (fun A z y => -(1 / 4) * ∑ B, ∑ C, wC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C * ∑ w, gam4 B z w * gam4 C w y) (Ψ q)
    simp only [mul_assoc, ← Finset.mul_sum] at this ⊢
    exact this
  · rw [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ => by rw [h3]

/-! ## On the separated spinor -/

section Rows

variable {M a r s c S D R Q i w k μ u u' v v' x x' y y' : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem krow0 : -(a * c) * -(((r ^ 2 + a ^ 2) / S * (-i * w) + a / S * (i * k)) * (v * x) + -(D / S) * (v' * x)) +
    -(i * r) * ((-(i * a * s / R) * (-i * w) + -(i / (s * R)) * (i * k)) * -(u * y) / Q + 1 / R * (-(u * y') / Q - -(u * y) / Q ^ 2 * -(i * a * s))) +
      -(a * c * (r - M) / S) * (v * x) + (-(a * r * s / S) - i * r * c / (2 * s * R)) * (-(u * y) / Q) =
    -i / S * (-(i * a * c) * ((D * (v' + i * ((r ^ 2 + a ^ 2) * w - a * k) / D * v) + (r - M) * v) * x) - r * (u * (y' + (-(a * w * s) + k / s + c / (2 * s)) * y))) := by
  rw [hS]; field_simp; redd

theorem krow1 : a * c * -(((r ^ 2 + a ^ 2) / D * (-i * w) + a / D * (i * k)) * -(u * y) / Q + -(u' * y) / Q - -(u * y) / Q ^ 2) +
    i * r * ((i * a * s / Q * (-i * w) + i / (s * Q) * (i * k)) * (v * x) + 1 / Q * (v * x')) + i * r * c / (2 * s * Q) * (v * x) + -(a * c / Q) * (-(u * y) / Q) =
    i / Q * (-(i * a * c) * ((u' - i * ((r ^ 2 + a ^ 2) * w - a * k) / D * u) * y) + r * (v * (x' + (a * w * s - k / s + c / (2 * s)) * x))) := by
  field_simp; redd

theorem krow2 : a * c * (((r ^ 2 + a ^ 2) / D * (-i * w) + a / D * (i * k)) * (u * x) / R + (u' * x) / R - u * x / R ^ 2) +
    -(i * r) * ((-(i * a * s / R) * (-i * w) + -(i / (s * R)) * (i * k)) * (v * y) + 1 / R * (v * y')) + a * c / R * (u * x / R) + -(i * r * c / (2 * s * R)) * (v * y) =
    -(i / R * (i * a * c * ((u' - i * ((r ^ 2 + a ^ 2) * w - a * k) / D * u) * x) + r * (v * (y' + (-(a * w * s) + k / s + c / (2 * s)) * y)))) := by
  field_simp; redd

theorem krow3 : -(a * c) * (((r ^ 2 + a ^ 2) / S * (-i * w) + a / S * (i * k)) * (v * y) + -(D / S) * (v' * y)) +
    i * r * ((i * a * s / Q * (-i * w) + i / (s * Q) * (i * k)) * (u * x) / R + 1 / Q * (u * x' / R - u * x / R ^ 2 * (i * a * s))) +
      (-(a * r * s / S) + i * r * c / (2 * s * Q)) * (u * x / R) + a * c * (r - M) / S * (v * y) =
    -(-i / S * (-(i * a * c) * ((D * (v' + i * ((r ^ 2 + a ^ 2) * w - a * k) / D * v) + (r - M) * v) * y) + r * (u * (x' + (a * w * s - k / s + c / (2 * s)) * x)))) := by
  rw [hS]; field_simp; redd

end Rows

variable {w k μ : ℂ} {Rm Rp Sm Sp : ℝ → ℂ}

/-- **The operator on the separated spinor.** -/
theorem holeOp_kerrSpinor (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) : holeOp M a (kerrSpinor a w k Rm Rp Sm Sp) q = fun s => phase w k q *
      ![-Complex.I / (Sig a (q 1) (q 2) : ℝ) * (-(Complex.I * a * (Real.cos (q 2) : ℝ)) * (rad1 M a w k Rp (q 1) * Sm (q 2)) - q 1 * (Rm (q 1) * angM a w k Sp (q 2))),
        Complex.I / rhoB a q * (-(Complex.I * a * (Real.cos (q 2) : ℝ)) * (rad0 M a w k Rm (q 1) * Sp (q 2)) + q 1 * (Rp (q 1) * angP a w k Sm (q 2))),
        Complex.I / rhoC a q * (Complex.I * a * (Real.cos (q 2) : ℝ) * (rad0 M a w k Rm (q 1) * Sm (q 2)) + q 1 * (Rp (q 1) * angM a w k Sp (q 2))),
        -Complex.I / (Sig a (q 1) (q 2) : ℝ) * (-(Complex.I * a * (Real.cos (q 2) : ℝ)) * (rad1 M a w k Rp (q 1) * Sp (q 2)) + q 1 * (Rm (q 1) * angP a w k Sm (q 2)))] s := by
  have L := letters hq
  obtain ⟨dR, dQ⟩ := diff_rho a q
  have m1 : mode w k Rm Sm q = phase w k q * (Rm (q 1) * Sm (q 2)) := rfl
  have m2 : mode w k Rp Sp q = phase w k q * (Rp (q 1) * Sp (q 2)) := rfl
  have m3 : mode w k Rp Sm q = phase w k q * (Rp (q 1) * Sm (q 2)) := rfl
  have m4 : mode w k Rm Sp q = phase w k q * (Rm (q 1) * Sp (q 2)) := rfl
  have f0 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 0) q = _ := fun A => frameD_div (differentiableAt_mode h1 h3) dR L.R0 A
  have f1 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 1) q = _ := fun A => frameD_mode h2 h4 A
  have f2 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 2) q = _ := fun A => frameD_mode h2 h3 A
  have f3 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 3) q = _ := fun A =>
    frameD_div (f := fun x => -mode w k Rm Sp x) (differentiableAt_mode h1 h4).fun_neg dQ L.Q0 A
  have v0 : kerrSpinor a w k Rm Rp Sm Sp q 0 = mode w k Rm Sm q / rhoC a q := rfl
  have v1 : kerrSpinor a w k Rm Rp Sm Sp q 1 = mode w k Rp Sp q := rfl
  have v2 : kerrSpinor a w k Rm Rp Sm Sp q 2 = mode w k Rp Sm q := rfl
  have v3 : kerrSpinor a w k Rm Rp Sm Sp q 3 = -mode w k Rm Sp q / rhoB a q := rfl
  funext x
  rw [holeOp_eq hq]
  revert x
  refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4, kC, phiC, hand, Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', zero_mul, add_zero, zero_add, one_mul,
      neg_mul, f0, f1, f2, f3, v0, v1, v2, v3, m1, m2, m3, m4, frameD_neg, frameD_mode h1 h3, frameD_mode h1 h4, (frameD_rho q _).1, (frameD_rho q _).2, kerrFrame, eC, rad0, rad1, angM, angP, mul_zero]
  · have := krow0 (w := w) (k := k) (u := Rm (q 1)) (v := Rp (q 1)) (v' := deriv Rp (q 1)) (x := Sm (q 2)) (y := Sp (q 2)) (y' := deriv Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination phase w k q * this
  · have := krow1 (w := w) (k := k) (u := Rm (q 1)) (u' := deriv Rm (q 1)) (v := Rp (q 1)) (x := Sm (q 2)) (x' := deriv Sm (q 2)) (y := Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination phase w k q * this
  · have := krow2 (w := w) (k := k) (u := Rm (q 1)) (u' := deriv Rm (q 1)) (v := Rp (q 1)) (x := Sm (q 2)) (y := Sp (q 2)) (y' := deriv Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination -(phase w k q) * this
  · have := krow3 (w := w) (k := k) (u := Rm (q 1)) (v := Rp (q 1)) (v' := deriv Rp (q 1)) (x := Sm (q 2)) (x' := deriv Sm (q 2)) (y := Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination -(phase w k q) * this

/-- **The constant of the separation is the eigenvalue of the operator**: where the four ordinary equations hold with the constant `ℓ`, the separated spinor is an eigenvector of `holeOp` with
the eigenvalue `ℓ`. -/
theorem holeOp_eigen (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) {l : ℂ} (r1 : rad0 M a w k Rm (q 1) = (μ * q 1 + Complex.I * l) * Rp (q 1)) (r2 : rad1 M a w k Rp (q 1) = (μ * q 1 - Complex.I * l) * Rm (q 1))
    (t1 : angM a w k Sp (q 2) = -Complex.I * (l + μ * a * (Real.cos (q 2) : ℝ)) * Sm (q 2)) (t2 : angP a w k Sm (q 2) = -Complex.I * (l - μ * a * (Real.cos (q 2) : ℝ)) * Sp (q 2)) :
    holeOp M a (kerrSpinor a w k Rm Rp Sm Sp) q = l • kerrSpinor a w k Rm Rp Sm Sp q := by
  have L := letters hq
  have hR := L.R0
  have hQ := L.Q0
  have eR : rhoC a q = q 1 - Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  have eQ : rhoB a q = q 1 + Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  have hI := Complex.I_sq
  rw [holeOp_kerrSpinor hq h1 h2 h3 h4, r1, r2, t1, t2, rho_mul a q]
  funext x
  revert x
  refine all4 ?_ ?_ ?_ ?_
  · show phase w k q * (-Complex.I / (rhoC a q * rhoB a q) * _) = l * (phase w k q * (Rm (q 1) * Sm (q 2)) / rhoC a q)
    field_simp
    rw [eQ]; ring_nf; simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]; ring
  · show phase w k q * (Complex.I / rhoB a q * _) = l * (phase w k q * (Rp (q 1) * Sp (q 2)))
    field_simp
    rw [eQ]; ring_nf; simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]; ring
  · show phase w k q * (Complex.I / rhoC a q * _) = l * (phase w k q * (Rp (q 1) * Sm (q 2)))
    field_simp
    rw [eR]; ring_nf; simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]; ring
  · show phase w k q * (-Complex.I / (rhoC a q * rhoB a q) * _) = l * (-(phase w k q * (Rm (q 1) * Sp (q 2))) / rhoB a q)
    field_simp
    rw [eR]; ring_nf; simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]; ring

/-- **Every separated solution of Dirac's equation around the hole has a definite value of the operator**, and that value is its constant of separation. -/
theorem electron_constant {I J : Set ℝ} (hdom : ∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → q ∈ kerrDomain M a) (h1 : ∀ r ∈ I, DifferentiableAt ℝ Rm r)
    (h2 : ∀ r ∈ I, DifferentiableAt ℝ Rp r) (h3 : ∀ θ ∈ J, DifferentiableAt ℝ Sm θ) (h4 : ∀ θ ∈ J, DifferentiableAt ℝ Sp θ) {r₀ θ₀ : ℝ} (hr : r₀ ∈ I) (hθ : θ₀ ∈ J)
    (hr0 : Rp r₀ ≠ 0) (hθ0 : Sm θ₀ ≠ 0)
    (H : ∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a w k Rm Rp Sm Sp) q = μ • kerrSpinor a w k Rm Rp Sm Sp q) :
    ∃ l : ℂ, (∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → holeOp M a (kerrSpinor a w k Rm Rp Sm Sp) q = l • kerrSpinor a w k Rm Rp Sm Sp q) ∧
      (∀ r ∈ I, rad0 M a w k Rm r = (μ * r + Complex.I * l) * Rp r ∧ rad1 M a w k Rp r = (μ * r - Complex.I * l) * Rm r) ∧
        ∀ θ ∈ J, angM a w k Sp θ = -Complex.I * (l + μ * a * (Real.cos θ : ℝ)) * Sm θ ∧ angP a w k Sm θ = -Complex.I * (l - μ * a * (Real.cos θ : ℝ)) * Sp θ := by
  obtain ⟨l, hrad, hang⟩ := (dirac_separation hdom h1 h2 h3 h4 hr hθ hr0 hθ0).1 H
  exact ⟨l, fun q hq1 hq2 => holeOp_eigen (hdom q hq1 hq2) (h1 _ hq1) (h2 _ hq1) (h3 _ hq2) (h4 _ hq2) (hrad _ hq1).1 (hrad _ hq1).2 (hang _ hq2).1 (hang _ hq2).2, hrad, hang⟩

end RH.DiracTwistor
