import Vendor.Whole.Dec26.DiracTwistor.YanoCommute

/-!
# The electron's constant around a spinning hole is Carter's

Tom, 2026-12-26: "Build it from Z's imaginary part and tie its constant to Carter's".

`holeOp` (`YanoKerr.lean`) is the operator built from the imaginary part `f` of the two-index twistor `Z`; it commutes with Dirac's operator (`YanoCommute.lean`) and its eigenvalue on the separated
solutions is the constant `ℓ` of the separation. Here is what `ℓ` is.

* **`holeSymb_sq`**: the square of its symbol at the momentum of a body is Carter's constant of that body (`RH.GravityLaw.KerrGeodesic.carter`) times the identity: exactly, for light and for rest mass, with the
  mass of the hole on.
* `eigenvalue_sq_eq_carter`: so an eigenvalue of the symbol is a square root of Carter's constant.
* **`constant_tends_to_carter`**: for waves `e^{iλS} Ψ_λ`, `λ → ∞`, that are eigenvectors of the operator with the constants `ℓ_λ`, and whose phase has the momentum of a body as its gradient, `(ℓ_λ/λ)²` tends to
  Carter's constant of the body.

**What it teaches.** Carter's constant is a square, and the electron has its root. The form `f` is what is there before squaring: on a velocity its size is Carter's constant, on a spinor it is an operator whose
square has that size as its symbol. That is what Dirac's operator is to the wave operator, one step along.

**Triviality check.** `holeSymb_sq` joins two things computed apart: the operator, and the tree's constant from the separation of the geodesic equations; it goes through `carter_eq_size`. The limit is a statement
about any such family of waves; that there is one is not claimed.

What is not here: that such waves exist (the short-wave expansion of Dirac's equation); the exact square of the operator, against Carter's operator of second order on waves; the values `ℓ` takes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic

variable {M a : ℝ} {γ : ℝ → Coord 4} {t : ℝ}

/-- The inverse of the frame's inner products. -/
def etaInv : Matrix (Fin 4) (Fin 4) ℂ := !![0, -(1 / 2), 0, 0; -(1 / 2), 0, 0, 0; 0, 0, 0, 1 / 2; 0, 0, 1 / 2, 0]

theorem eta_mul_inv : etaC * etaInv = 1 := by
  ext x y; revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [etaC, etaInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem gam4_anticomm (A B : Fin 4) : gam4 A * gam4 B + gam4 B * gam4 A = (2 * etaInv A B) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h : (!![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) A B = 2 * etaInv A B := by
    revert A B
    refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [etaInv]
  ext x y
  rw [Matrix.add_apply, gam4_mul, gam4_mul, gam4_anti, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- The symbol of the electron's operator at the momentum of a body. -/
def holeSymb (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  yanoSymb (kerrBL M a) (kerrFrame M a) gam4 gam5 (yano a) (fun m => ((mom (kerrBL M a) γ t m : ℝ) : ℂ)) (γ t)

/-- **The square of the electron's operator is Carter's constant**, at the level of the symbol, exactly: for light and for every body, with the hole's mass on. -/
theorem holeSymb_sq (hp : γ t ∈ kerrDomain M a) : holeSymb M a γ t * holeSymb M a γ t = ((carter M a γ t : ℝ) : ℂ) • 1 := by
  have hu : IsUnit (kerrBL M a (γ t)).det := isUnit_iff_ne_zero.2 (regular_BL hp).det
  have hip : ∀ A B, ip (kerrBL M a) (γ t) (kerrFrame M a A (γ t)) (kerrFrame M a B (γ t)) = etaC A B := fun A B => by
    rw [← kerrFrame_ip hp A B, ip, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [lowerV, Finset.sum_mul]
  rw [carter_eq_size hp]
  exact yanoSymb_sq hu (kerrBL_isSymm M a _) (yano_antisymm a _) hip eta_mul_inv gam4_anticomm gam5_anti gam5_sq (vel γ t)

/-- **An eigenvalue of the symbol is a square root of Carter's constant.** -/
theorem eigenvalue_sq_eq_carter (hp : γ t ∈ kerrDomain M a) {u : Fin 4 → ℂ} (hu : u ≠ 0) {l : ℂ} (h : holeSymb M a γ t *ᵥ u = l • u) : l ^ 2 = ((carter M a γ t : ℝ) : ℂ) := by
  have h1 : (holeSymb M a γ t * holeSymb M a γ t) *ᵥ u = (l ^ 2) • u := by
    rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul, sq]
  rw [holeSymb_sq hp, smul_mulVec, one_mulVec] at h1
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hu
  exact (mul_right_cancel₀ hs (congrFun h1 s)).symm

/-- **On short waves the electron's constant is Carter's.** Waves `e^{iλS} Ψ_λ` with `λ → ∞`, whose phase has at a point the gradient `dS` equal to the momentum of a body there, whose amplitudes have a
limit that is not zero and vary slowly against `λ`: if each is an eigenvector of the operator with the constant `ℓ_λ`, then `(ℓ_λ/λ)²` tends to Carter's constant of the body. -/
theorem constant_tends_to_carter (hp : γ t ∈ kerrDomain M a) {S : Coord 4 → ℝ} (hS : DifferentiableAt ℝ S (γ t)) (hdS : ∀ m, coordPartial m S (γ t) = mom (kerrBL M a) γ t m)
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ≠ 0) {Ψ : ℕ → Coord 4 → Fin 4 → ℂ} (hΨ : ∀ n s, DifferentiableAt ℝ (fun q => Ψ n q s) (γ t)) {u : Fin 4 → ℂ} (hu : u ≠ 0)
    (hlim : Tendsto (fun n => Ψ n (γ t)) atTop (𝓝 u)) (hslow : Tendsto (fun n => ((lam n : ℂ))⁻¹ • holeOp M a (Ψ n) (γ t)) atTop (𝓝 0)) {l : ℕ → ℂ}
    (heig : ∀ n, holeOp M a (fun q => Complex.exp (Complex.I * lam n * S q) • Ψ n q) (γ t) = l n • (Complex.exp (Complex.I * lam n * S (γ t)) • Ψ n (γ t))) :
    Tendsto (fun n => (l n / lam n) ^ 2) atTop (𝓝 ((carter M a γ t : ℝ) : ℂ)) := by
  have hl : ∀ n, (lam n : ℂ) ≠ 0 := fun n => by exact_mod_cast hlam n
  -- the equation at order one
  have h1 : ∀ n, (l n / lam n) • Ψ n (γ t) = holeSymb M a γ t *ᵥ Ψ n (γ t) + ((lam n : ℂ))⁻¹ • holeOp M a (Ψ n) (γ t) := fun n => by
    have h := yanoOp_phase (g := kerrBL M a) (E := kerrFrame M a) (γ := gam4) (γ5 := gam5) (f := yano a) hS (hΨ n) (lam n)
    simp only [hdS] at h
    have h2 := (heig n).symm.trans h
    rw [smul_comm] at h2
    have h3 := smul_right_injective (Fin 4 → ℂ) (Complex.exp_ne_zero (Complex.I * lam n * S (γ t))) h2
    have h4 := congrArg (fun v => ((lam n : ℂ))⁻¹ • v) h3
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (hl n), one_smul] at h4
    rw [div_eq_inv_mul]
    exact h4
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hu
  have hs' : u s ≠ 0 := hs
  have lim1 : Tendsto (fun n => holeSymb M a γ t *ᵥ Ψ n (γ t) + ((lam n : ℂ))⁻¹ • holeOp M a (Ψ n) (γ t)) atTop (𝓝 (holeSymb M a γ t *ᵥ u)) := by
    have hc : Continuous fun v : Fin 4 → ℂ => holeSymb M a γ t *ᵥ v := continuous_const.matrix_mulVec continuous_id
    simpa using ((hc.tendsto u).comp hlim).add hslow
  have comp := fun r => (tendsto_pi_nhds.1 lim1 r)
  have compΨ := fun r => (tendsto_pi_nhds.1 hlim r)
  set x := (holeSymb M a γ t *ᵥ u) s / u s with hx
  have lx : Tendsto (fun n => l n / lam n) atTop (𝓝 x) := by
    have h2 := (comp s).div (compΨ s) hs'
    refine h2.congr' ?_
    filter_upwards [(compΨ s).eventually_ne hs'] with n hn
    have h3 := congrFun (h1 n) s
    rw [Pi.smul_apply, smul_eq_mul] at h3
    show (holeSymb M a γ t *ᵥ Ψ n (γ t) + ((lam n : ℂ))⁻¹ • holeOp M a (Ψ n) (γ t)) s / Ψ n (γ t) s = l n / lam n
    rw [← h3, mul_div_assoc, div_self hn, mul_one]
  have hxu : holeSymb M a γ t *ᵥ u = x • u := by
    funext r
    have h2 : Tendsto (fun n => (l n / lam n) * Ψ n (γ t) r) atTop (𝓝 (x * u r)) := lx.mul (compΨ r)
    have h3 : (fun n => (l n / lam n) * Ψ n (γ t) r) = fun n => (holeSymb M a γ t *ᵥ Ψ n (γ t) + ((lam n : ℂ))⁻¹ • holeOp M a (Ψ n) (γ t)) r := funext fun n => congrFun (h1 n) r
    rw [h3] at h2
    exact tendsto_nhds_unique (comp r) h2
  rw [← eigenvalue_sq_eq_carter hp hu hxu]
  exact lx.pow 2

end RH.DiracTwistor
