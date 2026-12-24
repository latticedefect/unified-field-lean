import Vendor.Whole.Dec24.GravityLaw.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinate derivatives of matrix-valued functions

Product rule, chain rule and symmetry of second derivatives for `coordPartial`, and the entrywise derivative `dM` of a
matrix-valued function. On the proof path: the transformation laws of the Christoffel symbols and the curvature under a
change of coordinates are identities between matrices of functions, and these are the rules that differentiate them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Covariance

open scoped BigOperators Matrix ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entrywise partial derivative of a matrix-valued function. -/
def dM (i : Fin n) (F : MetricField n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => coordPartial i (fun q => F q a b) p

/-- Every entry of `F` is differentiable at `p`. -/
def DiffM (F : MetricField n) (p : Coord n) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun q => F q a b) p

/-- Every entry of `F` is `C^m` at `p`. -/
def SmoothM (m : ℕ∞ω) (F : MetricField n) (p : Coord n) : Prop :=
  ∀ a b, ContDiffAt ℝ m (fun q => F q a b) p

theorem SmoothM.diffM {m : ℕ∞ω} {F : MetricField n} {p : Coord n} (h : SmoothM m F p) (hm : 1 ≤ m) :
    DiffM F p := fun a b => (h a b).differentiableAt (by
      intro h0; rw [h0] at hm; exact absurd hm (by norm_num))

theorem vec_eq_sum (v : Coord n) : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Coord n) := by
  ext b
  simp [Finset.sum_apply, Pi.single_apply]

/-- Functions equal near `p` have the same partial derivatives at `p`. -/
theorem coordPartial_congr {f h : Coord n → E} {p : Coord n} (i : Fin n) (e : f =ᶠ[nhds p] h) :
    coordPartial i f p = coordPartial i h p := by
  unfold coordPartial; rw [e.fderiv_eq]

theorem dM_congr {F G : MetricField n} {p : Coord n} (i : Fin n) (e : F =ᶠ[nhds p] G) :
    dM i F p = dM i G p := by
  ext a b
  exact coordPartial_congr i (e.mono fun q hq => by simp only [hq])

theorem coordPartial_add {f h : Coord n → E} {p : Coord n} (i : Fin n)
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    coordPartial i (fun q => f q + h q) p = coordPartial i f p + coordPartial i h p := by
  unfold coordPartial; rw [fderiv_fun_add hf hh]; rfl

theorem coordPartial_sum {ι : Type*} (s : Finset ι) {f : ι → Coord n → E} {p : Coord n} (i : Fin n)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) p) :
    coordPartial i (fun q => ∑ k ∈ s, f k q) p = ∑ k ∈ s, coordPartial i (f k) p := by
  unfold coordPartial; rw [fderiv_fun_sum hf]; simp

theorem coordPartial_smul {c : Coord n → ℝ} {f : Coord n → E} {p : Coord n} (i : Fin n)
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    coordPartial i (fun q => c q • f q) p = c p • coordPartial i f p + coordPartial i c p • f p := by
  unfold coordPartial; rw [fderiv_fun_smul hc hf]; simp

theorem coordPartial_mul {c f : Coord n → ℝ} {p : Coord n} (i : Fin n)
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    coordPartial i (fun q => c q * f q) p = coordPartial i c p * f p + c p * coordPartial i f p := by
  have := coordPartial_smul i hc hf
  simp only [smul_eq_mul] at this
  rw [this]; ring

/-- The derivative of `φ` in the `i`-th direction is the `i`-th column of the Jacobian. -/
theorem fderiv_single (φ : Coord n → Coord n) {p : Coord n} (hφ : DifferentiableAt ℝ φ p) (i : Fin n) :
    fderiv ℝ φ p (Pi.single i 1) = fun a => jacobian φ p a i := by
  ext a
  simp only [jacobian, Matrix.of_apply, coordPartial]
  rw [(hasFDerivAt_pi'.1 hφ.hasFDerivAt a).fderiv]
  rfl

/-- The derivative of `f` in the direction `v` is `∑ v^a ∂_a f`. -/
theorem fderiv_vec (f : Coord n → E) (p v : Coord n) :
    fderiv ℝ f p v = ∑ a, v a • coordPartial a f p := by
  conv_lhs => rw [vec_eq_sum v]
  rw [map_sum]
  simp only [map_smul, coordPartial]

/-- The chain rule `∂_i (f ∘ φ) = ∑_a (∂φ^a/∂x^i) (∂_a f) ∘ φ`. -/
theorem coordPartial_comp {f : Coord n → E} {φ : Coord n → Coord n} {p : Coord n} (i : Fin n)
    (hf : DifferentiableAt ℝ f (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    coordPartial i (fun q => f (φ q)) p = ∑ a, jacobian φ p a i • coordPartial a f (φ p) := by
  have h : fderiv ℝ (fun q => f (φ q)) p = (fderiv ℝ f (φ p)).comp (fderiv ℝ φ p) := fderiv_comp p hf hφ
  rw [← fderiv_vec, ← fderiv_single φ hφ i, coordPartial, h]
  rfl

/-- Second partial derivatives of a `C²` function commute. -/
theorem coordPartial_comm {f : Coord n → E} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    coordPartial i (coordPartial j f) p = coordPartial j (coordPartial i f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : Fin n, coordPartial a (coordPartial b f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have : fderiv ℝ (fun q => fderiv ℝ f q (Pi.single b (1 : ℝ))) p =
        (fderiv ℝ (fderiv ℝ f) p).flip (Pi.single b 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun q => fderiv ℝ f q (Pi.single b (1 : ℝ))) p (Pi.single a 1) = _
    rw [this]; rfl
  rw [key, key]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- The partial derivative of a `C^(m+1)` function is `C^m`. -/
theorem contDiffAt_coordPartial {m k : ℕ∞ω} {f : Coord n → E} {p : Coord n} (hf : ContDiffAt ℝ k f p)
    (hm : m + 1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (coordPartial i f) p :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

/-! ### Matrix rules -/

theorem SmoothM.mul {m : ℕ∞ω} {F G : MetricField n} {p : Coord n} (hF : SmoothM m F p) (hG : SmoothM m G p) :
    SmoothM m (fun q => F q * G q) p := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hF a k).mul (hG k b)

theorem SmoothM.transpose {m : ℕ∞ω} {F : MetricField n} {p : Coord n} (hF : SmoothM m F p) :
    SmoothM m (fun q => (F q)ᵀ) p := fun a b => hF b a

theorem SmoothM.of_le {m k : ℕ∞ω} {F : MetricField n} {p : Coord n} (hF : SmoothM m F p) (h : k ≤ m) :
    SmoothM k F p := fun a b => (hF a b).of_le h

theorem DiffM.mul {F G : MetricField n} {p : Coord n} (hF : DiffM F p) (hG : DiffM G p) :
    DiffM (fun q => F q * G q) p := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hF a k).mul (hG k b)

theorem DiffM.transpose {F : MetricField n} {p : Coord n} (hF : DiffM F p) :
    DiffM (fun q => (F q)ᵀ) p := fun a b => hF b a

theorem dM_mul {F G : MetricField n} {p : Coord n} (i : Fin n) (hF : DiffM F p) (hG : DiffM G p) :
    dM i (fun q => F q * G q) p = dM i F p * G p + F p * dM i G p := by
  ext a b
  simp only [dM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [coordPartial_sum Finset.univ (f := fun k q => F q a k * G q k b) i fun k _ => (hF a k).mul (hG k b),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => coordPartial_mul i (hF a k) (hG k b)

theorem dM_sub {F G : MetricField n} {p : Coord n} (i : Fin n) (hF : DiffM F p) (hG : DiffM G p) :
    dM i (fun q => F q - G q) p = dM i F p - dM i G p := by
  ext a b
  simp only [dM, Matrix.of_apply, Matrix.sub_apply, coordPartial]
  rw [fderiv_fun_sub (hF a b) (hG a b)]; rfl

theorem dM_transpose (F : MetricField n) (p : Coord n) (i : Fin n) :
    dM i (fun q => (F q)ᵀ) p = (dM i F p)ᵀ := rfl

/-- The chain rule for a matrix-valued function. -/
theorem dM_comp {F : MetricField n} {φ : Coord n → Coord n} {p : Coord n} (i : Fin n)
    (hF : DiffM F (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    dM i (fun q => F (φ q)) p = ∑ a, jacobian φ p a i • dM a F (φ p) := by
  ext b c
  simp only [dM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
  exact coordPartial_comp i (hF b c) hφ

theorem smooth_det {m : ℕ∞ω} {F : MetricField n} {p : Coord n} (hF : SmoothM m F p) :
    ContDiffAt ℝ m (fun q => (F q).det) p := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  have h : ContDiffAt ℝ m (fun q => ∏ i, F q (σ i) i) p := contDiffAt_prod fun i _ => hF _ _
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffAt_const.mul h

/-- The inverse of a `C^m` matrix with nonzero determinant is `C^m`. -/
theorem SmoothM.inv {m : ℕ∞ω} {F : MetricField n} {p : Coord n} (hF : SmoothM m F p) (hd : (F p).det ≠ 0) :
    SmoothM m (fun q => (F q)⁻¹) p := by
  intro a b
  have hadj : ContDiffAt ℝ m (fun q => (F q).adjugate a b) p := by
    simp only [Matrix.adjugate_apply]
    refine smooth_det (F := fun q => (F q).updateRow b (Pi.single a 1)) fun c d => ?_
    by_cases h : c = b
    · subst h; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne h]; exact hF c d
  have : (fun q => (F q)⁻¹ a b) = fun q => ((F q).det)⁻¹ * (F q).adjugate a b := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [this]
  exact ((smooth_det hF).inv hd).mul hadj

/-- The Jacobian of a `C^(m+1)` map is `C^m`. -/
theorem smooth_jacobian {m k : ℕ∞ω} {φ : Coord n → Coord n} {p : Coord n} (hφ : ContDiffAt ℝ k φ p)
    (hm : m + 1 ≤ k) : SmoothM m (jacobian φ) p := fun a i =>
  contDiffAt_coordPartial (contDiffAt_pi.1 hφ a) hm i

/-- `∂_i J^a_j = ∂_j J^a_i`: the second derivatives of a `C²` map commute. -/
theorem dM_jacobian_comm {φ : Coord n → Coord n} {p : Coord n} (hφ : ContDiffAt ℝ 2 φ p) (i j a : Fin n) :
    dM i (jacobian φ) p a j = dM j (jacobian φ) p a i :=
  coordPartial_comm (contDiffAt_pi.1 hφ a) i j

/-- `∂_i ∂_j F = ∂_j ∂_i F` for a `C²` matrix-valued function. -/
theorem dM_dM_comm {F : MetricField n} {p : Coord n} (hF : SmoothM 2 F p) (i j : Fin n) :
    dM i (dM j F) p = dM j (dM i F) p := by
  ext a b
  exact coordPartial_comm (hF a b) i j

theorem SmoothM.dM {m k : ℕ∞ω} {F : MetricField n} {p : Coord n} (hF : SmoothM k F p) (hm : m + 1 ≤ k)
    (i : Fin n) : SmoothM m (dM i F) p := fun a b => contDiffAt_coordPartial (hF a b) hm i

end RH.GravityLaw.Covariance
