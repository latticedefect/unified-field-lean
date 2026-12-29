import Vendor.Whole.Dec28.RadiationEntropy.SolidHarmonics

/-!
# Weyl's operator on polynomial spinors

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

As for light (`LightModes.lean`), a massless spinor does not feel the scale of space, and its vibrations on the sphere are the homogeneous solutions of Weyl's equation in flat four-space.

* `quat`: the matrices `1, iσ₁, iσ₂, iσ₃` (`quat_clifford`). `weylOp ψ = ∑ q_μ ∂_μ ψ`, Weyl's operator on polynomial spinors with two components, and `weylBar` with the adjoint matrices; `slash`, `slashBar` are
  the same with `x_μ` for `∂_μ`. `bar_weyl`: one after the other they are the Laplacian.
* `weyl_slashBar`, `slash_slashBar`: how the two kinds pass each other.
* **`lapC_surj`**: the Laplacian is onto the homogeneous polynomials, over the complex numbers.

The modes and their number are `WeylCount.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial SpherePacking

/-- Complex polynomials on four-space. -/
abbrev CPoly := MvPolynomial (Fin 4) ℂ

/-- Polynomial spinors with two components. -/
abbrev Spin := Fin 2 → CPoly

/-! ## 1. Complex polynomials -/

theorem pd_comm (i j : Fin 4) (p : CPoly) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Pi.single_apply, hp]
    split <;> split <;> simp_all <;> ring

theorem pdc_X (i j : Fin 4) : pderiv i (X j : CPoly) = if i = j then 1 else 0 := by
  classical
  rw [pderiv_X, Pi.single_apply]
  simp [eq_comm]

/-- The Laplacian. -/
def lapC (p : CPoly) : CPoly := ∑ i, pderiv i (pderiv i p)

/-- The Euler operator, which multiplies by the degree. -/
def eul (p : CPoly) : CPoly := ∑ i, X i * pderiv i p

theorem eul_hom {l : ℕ} {p : CPoly} (hp : p.IsHomogeneous l) : eul p = C (l : ℂ) * p := by simpa [eul, nsmul_eq_mul] using hp.sum_X_mul_pderiv

/-- A real polynomial as a complex one. -/
def toC : Poly →+* CPoly := MvPolynomial.map (algebraMap ℝ ℂ)

theorem toC_pd (i : Fin 4) (p : Poly) : pderiv i (toC p) = toC (pderiv i p) := pderiv_map ..

theorem toC_lap (p : Poly) : lapC (toC p) = toC (polynomialLaplacian 4 p) := by simp only [lapC, toC_pd, polynomialLaplacian_apply, map_sum]

theorem re_im (p : CPoly) : ∃ a b : Poly, p = toC a + C Complex.I * toC b := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨C z.re, C z.im, by simp only [toC, map_C, ← C_mul, ← C_add]; congr 1; exact (Complex.re_add_im z).symm.trans (by rw [mul_comm]; rfl)⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, rfl⟩ := hp
    exact ⟨a * X i, b * X i, by rw [map_mul, map_mul, show toC (X i) = X i from map_X _ _]; ring⟩

theorem toC_comp (m : ℕ) (a : Poly) : homogeneousComponent m (toC a) = toC (homogeneousComponent m a) := by
  ext d
  rw [coeff_homogeneousComponent, toC, coeff_map, coeff_map, coeff_homogeneousComponent]
  split <;> simp

/-- **The Laplacian is onto**, from the real statement. -/
theorem lapC_surj {m : ℕ} {p : CPoly} (hp : p.IsHomogeneous m) : ∃ q : CPoly, q.IsHomogeneous (m + 2) ∧ lapC q = p := by
  obtain ⟨a, b, e⟩ := re_im p
  have e2 : p = toC (homogeneousComponent m a) + C Complex.I * toC (homogeneousComponent m b) := by
    have h := congrArg (homogeneousComponent m) e
    rwa [homogeneousComponent_of_mem hp, if_pos rfl, map_add, homogeneousComponent_C_mul, toC_comp, toC_comp] at h
  obtain ⟨u, hu⟩ := homogeneousLaplacian_surjective (n := 4) (by norm_num) m ⟨_, homogeneousComponent_isHomogeneous m a⟩
  obtain ⟨v, hv⟩ := homogeneousLaplacian_surjective (n := 4) (by norm_num) m ⟨_, homogeneousComponent_isHomogeneous m b⟩
  have hu' : polynomialLaplacian 4 (u : Poly) = homogeneousComponent m a := congrArg Subtype.val hu
  have hv' : polynomialLaplacian 4 (v : Poly) = homogeneousComponent m b := congrArg Subtype.val hv
  refine ⟨toC u + C Complex.I * toC v, ?_, ?_⟩
  · have h1 : (toC (u : Poly)).IsHomogeneous (m + 2) := IsHomogeneous.map u.2 _
    have h2 : (toC (v : Poly)).IsHomogeneous (m + 2) := IsHomogeneous.map v.2 _
    have h3 := (isHomogeneous_C (Fin 4) Complex.I).mul h2
    rw [zero_add] at h3
    exact h1.add h3
  · rw [e2, ← hu', ← hv', ← toC_lap, ← toC_lap]
    simp only [lapC, map_add, pderiv_C_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-! ## 2. Weyl's operator -/

/-- `1, iσ₁, iσ₂, iσ₃`. -/
def quat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I]]

/-- They satisfy Clifford's relations of four-space: `q_μ* q_ν + q_ν* q_μ = 2δ_{μν}`. -/
theorem quat_clifford (μ ν : Fin 4) : (quat μ).conjTranspose * quat ν + (quat ν).conjTranspose * quat μ = if μ = ν then (2 : ℂ) • 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [quat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- A matrix with an operator for each of the four directions, on spinors. -/
def spinOp (q : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (D : Fin 4 → CPoly →ₗ[ℂ] CPoly) : Spin →ₗ[ℂ] Spin :=
  LinearMap.pi fun a => ∑ μ, ∑ b, q μ a b • (D μ ∘ₗ LinearMap.proj b)

theorem spinOp_apply (q : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (D : Fin 4 → CPoly →ₗ[ℂ] CPoly) (ψ : Spin) (a : Fin 2) : spinOp q D ψ a = ∑ μ, ∑ b, C (q μ a b) * D μ (ψ b) := by
  simp [spinOp, smul_eq_C_mul]

/-- **Weyl's operator** `∑ q_μ ∂_μ`. -/
def weylOp : Spin →ₗ[ℂ] Spin := spinOp quat fun μ => (pderiv μ).toLinearMap
/-- With the adjoint matrices. -/
def weylBar : Spin →ₗ[ℂ] Spin := spinOp (fun μ => (quat μ).conjTranspose) fun μ => (pderiv μ).toLinearMap
/-- `∑ q_μ x_μ`. -/
def slash : Spin →ₗ[ℂ] Spin := spinOp quat fun μ => LinearMap.mulLeft ℂ (X μ)
/-- `∑ q_μ* x_μ`. -/
def slashBar : Spin →ₗ[ℂ] Spin := spinOp (fun μ => (quat μ).conjTranspose) fun μ => LinearMap.mulLeft ℂ (X μ)

/-- `i` as a polynomial. -/
abbrev ic : CPoly := C Complex.I

theorem ic_sq : ic * ic = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

section forms

variable (D : Fin 4 → CPoly →ₗ[ℂ] CPoly) (ψ : Spin)

theorem form_0 : spinOp quat D ψ 0 = D 0 (ψ 0) + ic * D 1 (ψ 1) + D 2 (ψ 1) + ic * D 3 (ψ 0) := by
  rw [spinOp_apply]; simp [Fin.sum_univ_four, quat]
theorem form_1 : spinOp quat D ψ 1 = D 0 (ψ 1) + ic * D 1 (ψ 0) - D 2 (ψ 0) - ic * D 3 (ψ 1) := by
  rw [spinOp_apply]; simp [Fin.sum_univ_four, quat]; ring
theorem bar_0 : spinOp (fun μ => (quat μ).conjTranspose) D ψ 0 = D 0 (ψ 0) - ic * D 1 (ψ 1) - D 2 (ψ 1) - ic * D 3 (ψ 0) := by
  rw [spinOp_apply]; simp [Fin.sum_univ_four, quat, Matrix.conjTranspose_apply]; ring
theorem bar_1 : spinOp (fun μ => (quat μ).conjTranspose) D ψ 1 = D 0 (ψ 1) - ic * D 1 (ψ 0) + D 2 (ψ 0) + ic * D 3 (ψ 1) := by
  rw [spinOp_apply]; simp [Fin.sum_univ_four, quat, Matrix.conjTranspose_apply]; ring

end forms

theorem weylOp_0 (ψ : Spin) : weylOp ψ 0 = pderiv 0 (ψ 0) + ic * pderiv 1 (ψ 1) + pderiv 2 (ψ 1) + ic * pderiv 3 (ψ 0) := form_0 _ _
theorem weylOp_1 (ψ : Spin) : weylOp ψ 1 = pderiv 0 (ψ 1) + ic * pderiv 1 (ψ 0) - pderiv 2 (ψ 0) - ic * pderiv 3 (ψ 1) := form_1 _ _
theorem weylBar_0 (ψ : Spin) : weylBar ψ 0 = pderiv 0 (ψ 0) - ic * pderiv 1 (ψ 1) - pderiv 2 (ψ 1) - ic * pderiv 3 (ψ 0) := bar_0 _ _
theorem weylBar_1 (ψ : Spin) : weylBar ψ 1 = pderiv 0 (ψ 1) - ic * pderiv 1 (ψ 0) + pderiv 2 (ψ 0) + ic * pderiv 3 (ψ 1) := bar_1 _ _
theorem slash_0 (ψ : Spin) : slash ψ 0 = X 0 * ψ 0 + ic * (X 1 * ψ 1) + X 2 * ψ 1 + ic * (X 3 * ψ 0) := form_0 _ _
theorem slash_1 (ψ : Spin) : slash ψ 1 = X 0 * ψ 1 + ic * (X 1 * ψ 0) - X 2 * ψ 0 - ic * (X 3 * ψ 1) := form_1 _ _
theorem slashBar_0 (ψ : Spin) : slashBar ψ 0 = X 0 * ψ 0 - ic * (X 1 * ψ 1) - X 2 * ψ 1 - ic * (X 3 * ψ 0) := bar_0 _ _
theorem slashBar_1 (ψ : Spin) : slashBar ψ 1 = X 0 * ψ 1 - ic * (X 1 * ψ 0) + X 2 * ψ 0 + ic * (X 3 * ψ 1) := bar_1 _ _

/-- **One after the other they are the Laplacian.** -/
theorem bar_weyl (ψ : Spin) : weylBar (weylOp ψ) = fun a => lapC (ψ a) := by
  funext a
  fin_cases a
  · show weylBar (weylOp ψ) 0 = lapC (ψ 0)
    rw [weylBar_0, weylOp_0, weylOp_1, lapC, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C_mul]
    linear_combination (-(pderiv 1 (pderiv 1 (ψ 0))) - pderiv 3 (pderiv 3 (ψ 0))) * ic_sq + ic * pd_comm 0 3 (ψ 0) + ic * pd_comm 0 1 (ψ 1) + pd_comm 0 2 (ψ 1) + ic * pd_comm 1 2 (ψ 0) +
      (pderiv 1 (pderiv 3 (ψ 1)) - pderiv 3 (pderiv 1 (ψ 1))) * ic_sq - pd_comm 1 3 (ψ 1) + ic * pd_comm 2 3 (ψ 1)
  · show weylBar (weylOp ψ) 1 = lapC (ψ 1)
    rw [weylBar_1, weylOp_0, weylOp_1, lapC, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C_mul]
    linear_combination (-(pderiv 1 (pderiv 1 (ψ 1))) - pderiv 3 (pderiv 3 (ψ 1))) * ic_sq - ic * pd_comm 0 3 (ψ 1) + ic * pd_comm 0 1 (ψ 0) - pd_comm 0 2 (ψ 0) - ic * pd_comm 1 2 (ψ 1) +
      (pderiv 3 (pderiv 1 (ψ 0)) - pderiv 1 (pderiv 3 (ψ 0))) * ic_sq + pd_comm 1 3 (ψ 0) + ic * pd_comm 2 3 (ψ 0)

theorem weyl_bar (ψ : Spin) : weylOp (weylBar ψ) = fun a => lapC (ψ a) := by
  funext a
  fin_cases a
  · show weylOp (weylBar ψ) 0 = lapC (ψ 0)
    rw [weylOp_0, weylBar_0, weylBar_1, lapC, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C_mul]
    linear_combination (-(pderiv 1 (pderiv 1 (ψ 0))) - pderiv 3 (pderiv 3 (ψ 0))) * ic_sq - ic * pd_comm 0 3 (ψ 0) - ic * pd_comm 0 1 (ψ 1) - pd_comm 0 2 (ψ 1) + ic * pd_comm 1 2 (ψ 0) +
      (pderiv 1 (pderiv 3 (ψ 1)) - pderiv 3 (pderiv 1 (ψ 1))) * ic_sq - pd_comm 1 3 (ψ 1) + ic * pd_comm 2 3 (ψ 1)
  · show weylOp (weylBar ψ) 1 = lapC (ψ 1)
    rw [weylOp_1, weylBar_0, weylBar_1, lapC, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C_mul]
    linear_combination (-(pderiv 1 (pderiv 1 (ψ 1))) - pderiv 3 (pderiv 3 (ψ 1))) * ic_sq + ic * pd_comm 0 3 (ψ 1) - ic * pd_comm 0 1 (ψ 0) + pd_comm 0 2 (ψ 0) - ic * pd_comm 1 2 (ψ 1) +
      (pderiv 3 (pderiv 1 (ψ 0)) - pderiv 1 (pderiv 3 (ψ 0))) * ic_sq + pd_comm 1 3 (ψ 0) + ic * pd_comm 2 3 (ψ 0)

/-- `∑ q_μ ∂_μ ∑ q_ν* x_ν = 4 + 2E − ∑ q_μ x_μ ∑ q_ν* ∂_ν`. -/
theorem weyl_slashBar (χ : Spin) (a : Fin 2) : weylOp (slashBar χ) a = 4 * χ a + 2 * eul (χ a) - slash (weylBar χ) a := by
  fin_cases a
  · show weylOp (slashBar χ) 0 = 4 * χ 0 + 2 * eul (χ 0) - slash (weylBar χ) 0
    rw [weylOp_0, slashBar_0, slashBar_1, slash_0, weylBar_0, weylBar_1, eul, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C, pderiv_mul, pdc_X, Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, one_mul, zero_add]
    linear_combination (-(2 * χ 0) - 2 * (X 1 * pderiv 1 (χ 0)) - 2 * (X 3 * pderiv 3 (χ 0))) * ic_sq
  · show weylOp (slashBar χ) 1 = 4 * χ 1 + 2 * eul (χ 1) - slash (weylBar χ) 1
    rw [weylOp_1, slashBar_0, slashBar_1, slash_1, weylBar_0, weylBar_1, eul, Fin.sum_univ_four]
    simp only [map_add, map_sub, pderiv_C, pderiv_mul, pdc_X, Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, one_mul, zero_add]
    linear_combination (-(2 * χ 1) - 2 * (X 1 * pderiv 1 (χ 1)) - 2 * (X 3 * pderiv 3 (χ 1))) * ic_sq

/-- `|x|²` as a complex polynomial. -/
def rsqC : CPoly := ∑ i, X i ^ 2

theorem slash_slashBar (χ : Spin) (a : Fin 2) : slash (slashBar χ) a = rsqC * χ a := by
  fin_cases a
  · show slash (slashBar χ) 0 = rsqC * χ 0
    rw [slash_0, slashBar_0, slashBar_1, rsqC, Fin.sum_univ_four]
    linear_combination (-(X 1 ^ 2 * χ 0) - X 3 ^ 2 * χ 0) * ic_sq
  · show slash (slashBar χ) 1 = rsqC * χ 1
    rw [slash_1, slashBar_0, slashBar_1, rsqC, Fin.sum_univ_four]
    linear_combination (-(X 1 ^ 2 * χ 1) - X 3 ^ 2 * χ 1) * ic_sq

theorem rsqC_ne : rsqC ≠ 0 := fun h => by
  have := congrArg (eval fun _ => (1 : ℂ)) h
  simp [rsqC] at this

theorem slashBar_inj : Function.Injective slashBar := fun χ χ' h => funext fun a => by
  have h1 := congrFun (congrArg slash h) a
  rw [slash_slashBar, slash_slashBar] at h1
  exact mul_left_cancel₀ rsqC_ne h1

end RH.RadiationEntropy
