import Vendor.Whole.Dec26.DiracTwistor.DiracCurved
import Vendor.Whole.Dec26.DiracTwistor.YanoConstant

/-!
# The operator of a two-form on spinors, in any metric

Tom, 2026-12-26: "Build it from Z's imaginary part and tie its constant to Carter's".

* **`yanoOp`**: `γ⁵ (∑ γ^A ∇_{f(E_A)} + (1/6) ∑ (∇f)_{ABC} γ^A γ^B γ^C)`, Carter and McLenaghan's operator of a two-form `f`, for any metric and any frame with constant inner products.
* `yanoSymb`, **`yanoOp_phase`**: on a wave `e^{iλS} Ψ` it is `λ` times its symbol at `dS`, plus itself.
* **`yanoSymb_sq`**: the square of the symbol at the covector of a velocity `v` is the size of `f v` in the metric (`size` of `YanoConstant.lean`), times the identity.

**Triviality check.** `yanoSymb_sq` is Clifford's relation and the completeness of the frame (`frame_complete`). The operator is known (Carter and McLenaghan, 1979), new in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Identities

variable {g : MetricField 4} {E : Frame} {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {γ5 : Matrix (Fin 4) (Fin 4) ℂ} {f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ}
  {Ψ : Coord 4 → Fin 4 → ℂ} {p : Coord 4}

/-- The derivative of a spinor along any vector `V`. -/
def spinDerV (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (Ψ : Coord 4 → Fin 4 → ℂ) (V : Fin 4 → ℂ) (p : Coord 4) : Fin 4 → ℂ :=
  (fun s => ∑ m, V m * coordPartial m (fun q => Ψ q s) p) +
    ((-(1 / 4) : ℂ) • ∑ B, ∑ C, ip g p (covVec g (E B) V p) (E C p) • (γ B * γ C)) *ᵥ Ψ p

theorem spinDerV_frame (A : Fin 4) : spinDerV g E γ Ψ (E A p) p = spinDer g E γ Ψ A p := rfl

theorem spinDerV_smul (c : ℂ) (V : Fin 4 → ℂ) : spinDerV g E γ Ψ (fun k => c * V k) p = c • spinDerV g E γ Ψ V p := by
  have h : ∀ B C, ip g p (covVec g (E B) (fun k => c * V k) p) (E C p) = c * ip g p (covVec g (E B) V p) (E C p) := fun B C => by
    simp only [ip, covVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  unfold spinDerV
  simp only [h]
  rw [smul_add]
  congr 1
  · funext s
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [← smul_mulVec]
    congr 1
    simp only [mul_smul, ← Finset.smul_sum]
    rw [smul_comm]

/-- The vector `f(E_A)`: the form with its first index raised, on a vector of the frame. -/
def fVec (g : MetricField 4) (f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ) (E : Frame) (A : Fin 4) (p : Coord 4) (k : Fin 4) : ℂ :=
  ∑ j, ((((g p)⁻¹ * f p) k j : ℝ) : ℂ) * E A p j

/-- `(∇f)(E_A, E_B, E_C)`. -/
def dForm (g : MetricField 4) (f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ) (E : Frame) (A B C : Fin 4) (p : Coord 4) : ℂ :=
  ∑ m, ∑ k, ∑ j, ((covDeriv g f m k j p : ℝ) : ℂ) * (E A p m * E B p k * E C p j)

/-- **The operator of a two-form** `f`: `γ⁵ (∑ γ^A ∇_{f(E_A)} + (1/6) ∑ (∇f)_{ABC} γ^A γ^B γ^C)`, Carter and McLenaghan's. -/
def yanoOp (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (γ5 : Matrix (Fin 4) (Fin 4) ℂ) (f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (Ψ : Coord 4 → Fin 4 → ℂ) (p : Coord 4) : Fin 4 → ℂ :=
  γ5 *ᵥ (∑ A, γ A *ᵥ spinDerV g E γ Ψ (fVec g f E A p) p + ((1 / 6 : ℂ) • ∑ A, ∑ B, ∑ C, dForm g f E A B C p • (γ A * γ B * γ C)) *ᵥ Ψ p)

/-- The symbol of the operator at a covector `ξ`: what is left of it on a short wave with the phase `ξ`. -/
def yanoSymb (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (γ5 : Matrix (Fin 4) (Fin 4) ℂ) (f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℂ)
    (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • (γ5 * ∑ A, (∑ m, fVec g f E A p m * ξ m) • γ A)

/-- **On a wave `e^{iλS} Ψ`** the operator is `λ` times its symbol at `dS`, plus itself. -/
theorem yanoOp_phase {S : Coord 4 → ℝ} (hS : DifferentiableAt ℝ S p) (hΨ : ∀ s, DifferentiableAt ℝ (fun q => Ψ q s) p) (l : ℝ) :
    yanoOp g E γ γ5 f (fun q => Complex.exp (Complex.I * l * S q) • Ψ q) p =
      Complex.exp (Complex.I * l * S p) • ((l : ℂ) • (yanoSymb g E γ γ5 f (fun m => ((coordPartial m S p : ℝ) : ℂ)) p *ᵥ Ψ p) + yanoOp g E γ γ5 f Ψ p) := by
  have hSc := fun m => hasFDerivAt_ofReal hS m
  have he : ∀ m, DifferentiableAt ℝ (fun q => Complex.exp (Complex.I * l * S q)) p ∧
      coordPartial m (fun q => Complex.exp (Complex.I * l * S q)) p = Complex.I * l * ((coordPartial m S p : ℝ) : ℂ) * Complex.exp (Complex.I * l * S p) := fun m => by
    have h1 := ((hSc m).1.const_mul (Complex.I * l)).hasFDerivAt.cexp
    refine ⟨h1.differentiableAt, ?_⟩
    have h2 := (hSc m).2
    unfold coordPartial at h2 ⊢
    rw [h1.fderiv, fderiv_const_mul (hSc m).1]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, h2]
    ring
  have h1 : ∀ V : Fin 4 → ℂ, spinDerV g E γ (fun q => Complex.exp (Complex.I * l * S q) • Ψ q) V p =
      Complex.exp (Complex.I * l * S p) • ((Complex.I * l * ∑ m, V m * ((coordPartial m S p : ℝ) : ℂ)) • Ψ p + spinDerV g E γ Ψ V p) := fun V => by
    have hm : ∀ m s, coordPartial m (fun q => Complex.exp (Complex.I * l * S q) * Ψ q s) p =
        Complex.I * l * ((coordPartial m S p : ℝ) : ℂ) * Complex.exp (Complex.I * l * S p) * Ψ p s + Complex.exp (Complex.I * l * S p) * coordPartial m (fun q => Ψ q s) p :=
      fun m s => (coordPartial_mulC' (he m).1 (hΨ s) m).trans (by rw [(he m).2])
    unfold spinDerV
    rw [mulVec_smul, smul_add, smul_add, ← add_assoc]
    congr 1
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  set e := Complex.exp (Complex.I * l * S p)
  have h2 : ∑ A, γ A *ᵥ (e • ((Complex.I * l * ∑ m, fVec g f E A p m * ((coordPartial m S p : ℝ) : ℂ)) • Ψ p + spinDerV g E γ Ψ (fVec g f E A p) p)) =
      e • ((Complex.I * l) • ((∑ A, (∑ m, fVec g f E A p m * ((coordPartial m S p : ℝ) : ℂ)) • γ A) *ᵥ Ψ p) + ∑ A, γ A *ᵥ spinDerV g E γ Ψ (fVec g f E A p) p) := by
    rw [sum_mulVec, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mulVec_smul, mulVec_add, mulVec_smul, smul_mulVec, smul_smul]
  unfold yanoOp
  simp only [h1]
  have h3 : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (Complex.I • (γ5 * X)) *ᵥ Ψ p = Complex.I • (γ5 *ᵥ (X *ᵥ Ψ p)) := fun X => by rw [smul_mulVec, mulVec_mulVec]
  rw [h2, yanoSymb, h3, mulVec_smul, ← smul_add, mulVec_smul, add_assoc, mulVec_add, mulVec_smul, smul_smul, mul_comm Complex.I (l : ℂ)]

/-! ## The square of the symbol -/

/-- The square of `∑ a_A γ^A`. -/
theorem gamma_sq {η' : Fin 4 → Fin 4 → ℂ} (h : ∀ A B, γ A * γ B + γ B * γ A = (2 * η' A B) • 1) (a : Fin 4 → ℂ) :
    (∑ A, a A • γ A) * (∑ A, a A • γ A) = (∑ A, ∑ B, a A * η' A B * a B) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have e1 : (∑ A, a A • γ A) * (∑ A, a A • γ A) = ∑ A, ∑ B, (a A * a B) • (γ A * γ B) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have e2 : ∑ A, ∑ B, (a A * a B) • (γ A * γ B) = ∑ A, ∑ B, (a A * a B) • (γ B * γ A) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by rw [mul_comm (a B)]
  have e3 : (2 : ℂ) • ∑ A, ∑ B, (a A * a B) • (γ A * γ B) = (2 : ℂ) • (∑ A, ∑ B, a A * η' A B * a B) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [two_smul]
    nth_rw 2 [e2]
    rw [← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← smul_add, h, smul_smul, smul_smul]
    congr 1; ring
  rw [e1]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) e3

/-- A frame with the inner products `η` is complete: `∑ η'^{AB} E_A^m E_B^n = g^{mn}`. -/
theorem frame_complete {F G N N' : Matrix (Fin 4) (Fin 4) ℂ} (h : F * G * Fᵀ = N) (hN : N * N' = 1) : Fᵀ * N' * F = G⁻¹ := by
  have h1 : F * (G * Fᵀ * N') = 1 := by rw [← hN, ← h]; simp only [Matrix.mul_assoc]
  have h2 : G * Fᵀ * N' * F = 1 := mul_eq_one_comm.1 h1
  have h3 : G * (Fᵀ * N' * F) = 1 := by rw [← h2]; simp only [Matrix.mul_assoc]
  exact (Matrix.inv_eq_right_inv h3).symm

/-- **The square of the symbol is a number**: at the covector of a velocity `v`, the size of `f v` in the metric. -/
theorem yanoSymb_sq (hdet : IsUnit (g p).det) (hsymm : (g p).IsSymm) (hf : (f p)ᵀ = -f p) {N N' : Matrix (Fin 4) (Fin 4) ℂ}
    (hip : ∀ A B, ip g p (E A p) (E B p) = N A B) (hN : N * N' = 1) (h : ∀ A B, γ A * γ B + γ B * γ A = (2 * N' A B) • 1) (h5 : ∀ A, γ5 * γ A = -(γ A * γ5)) (h55 : γ5 * γ5 = 1)
    (v : Coord 4) :
    yanoSymb g E γ γ5 f (fun m => (((g p *ᵥ v) m : ℝ) : ℂ)) p * yanoSymb g E γ γ5 f (fun m => (((g p *ᵥ v) m : ℝ) : ℂ)) p =
      ((((f p *ᵥ v) ⬝ᵥ ((g p)⁻¹ *ᵥ (f p *ᵥ v)) : ℝ)) : ℂ) • 1 := by
  set w := f p *ᵥ v with hw
  -- the covector of the velocity on `f(E_A)`
  have e1 : ∀ j, ∑ m, ((g p)⁻¹ * f p) m j * (g p *ᵥ v) m = -w j := fun j => by
    have h1 : ∑ m, ((g p)⁻¹ * f p) m j * (g p *ᵥ v) m = (((g p)⁻¹ * f p)ᵀ *ᵥ (g p *ᵥ v)) j := rfl
    rw [h1, transpose_mul, transpose_nonsing_inv, hsymm.eq, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, hf, neg_mulVec, Pi.neg_apply]
  have ha : ∀ A, ∑ m, fVec g f E A p m * (((g p *ᵥ v) m : ℝ) : ℂ) = -∑ j, E A p j * ((w j : ℝ) : ℂ) := fun A => by
    simp only [fVec, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (fun x : ℝ => (x : ℂ)) (e1 j)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg] at this
    rw [show -(E A p j * ((w j : ℝ) : ℂ)) = E A p j * -((w j : ℝ) : ℂ) by ring, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  -- the frame is complete
  let F : Matrix (Fin 4) (Fin 4) ℂ := of fun A m => E A p m
  let G : Matrix (Fin 4) (Fin 4) ℂ := (g p).map Complex.ofReal
  have hF : F * G * Fᵀ = N := by
    ext A B
    rw [← hip A B]
    simp only [ip, Matrix.mul_apply, transpose_apply, F, G, of_apply, map_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hGi : G⁻¹ = (g p)⁻¹.map Complex.ofReal := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X.map Complex.ofReal) (mul_nonsing_inv (g p) hdet)
    have h2 : (g p * (g p)⁻¹).map Complex.ofReal = (g p).map Complex.ofReal * (g p)⁻¹.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    have h3 : (1 : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal = 1 := Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    simp only [h2, h3] at h1
    exact h1
  have hc := (frame_complete hF hN).trans hGi
  have hsum : ∑ A, ∑ B, (-∑ j, E A p j * ((w j : ℝ) : ℂ)) * N' A B * (-∑ j, E B p j * ((w j : ℝ) : ℂ)) = ((w ⬝ᵥ ((g p)⁻¹ *ᵥ w) : ℝ) : ℂ) := by
    have h1 : ((w ⬝ᵥ ((g p)⁻¹ *ᵥ w) : ℝ) : ℂ) = ∑ m, ∑ n, ((w m : ℝ) : ℂ) * (Fᵀ * N' * F) m n * ((w n : ℝ) : ℂ) := by
      rw [hc]
      simp only [dotProduct, mulVec, map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [h1]
    simp only [Matrix.mul_apply, transpose_apply, F, of_apply, Fin.sum_univ_four]
    ring
  have hX := gamma_sq (γ := γ) (η' := fun A B => N' A B) h (fun A => -∑ j, E A p j * ((w j : ℝ) : ℂ))
  rw [hsum] at hX
  rw [yanoSymb]
  simp only [ha]
  set X := ∑ A, (-∑ j, E A p j * ((w j : ℝ) : ℂ)) • γ A with hXd
  have h5X : γ5 * X = -(X * γ5) := by
    rw [hXd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => by rw [mul_smul_comm, smul_mul_assoc, h5, smul_neg]
  have h6 : γ5 * X * (γ5 * X) = -(X * X) := by
    have : γ5 * X * (γ5 * X) = -(X * (γ5 * γ5) * X) :=
      (congrArg (fun Y => Y * (γ5 * X)) h5X).trans (by noncomm_ring)
    rw [this, h55, Matrix.mul_one]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, h6, hX]
  simp

end RH.DiracTwistor
