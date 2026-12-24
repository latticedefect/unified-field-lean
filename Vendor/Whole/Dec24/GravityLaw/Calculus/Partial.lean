import Vendor.Whole.Dec24.GravityLaw.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rules for the partial derivative `coordPartial`

Sums, products, quotients, the chain rule, functions of one coordinate, locality, and the symmetry of second partials.

On the proof path: the Christoffel symbols and the Ricci tensor of every metric of this folder are computed with these rules.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Calculus

open scoped BigOperators Topology
open Filter

variable {n : ℕ}

section Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Functions equal near `p` have equal partial derivatives at `p`. -/
theorem coordPartial_congr {f h : Coord n → V} {p : Coord n} (hfh : f =ᶠ[𝓝 p] h) (i : Fin n) :
    coordPartial i f p = coordPartial i h p := by
  simp only [coordPartial, hfh.fderiv_eq]

/-- Functions equal near `p` have partial derivatives equal near `p`. -/
theorem coordPartial_eventuallyEq {f h : Coord n → V} {p : Coord n} (hfh : f =ᶠ[𝓝 p] h) (i : Fin n) :
    coordPartial i f =ᶠ[𝓝 p] coordPartial i h :=
  hfh.eventuallyEq_nhds.mono fun _ hq => coordPartial_congr hq i

/-- Functions equal on an open set have equal partial derivatives there. -/
theorem coordPartial_congr_of_isOpen {f h : Coord n → V} {U : Set (Coord n)} (hU : IsOpen U)
    (hfh : ∀ q ∈ U, f q = h q) {p : Coord n} (hp : p ∈ U) (i : Fin n) :
    coordPartial i f p = coordPartial i h p :=
  coordPartial_congr (eventually_of_mem (hU.mem_nhds hp) hfh) i

@[simp] theorem coordPartial_const (i : Fin n) (c : V) (p : Coord n) :
    coordPartial i (fun _ : Coord n => c) p = 0 := by
  simp [coordPartial]

theorem coordPartial_add {f h : Coord n → V} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q + h q) p = coordPartial i f p + coordPartial i h p := by
  simp [coordPartial, fderiv_fun_add hf hh]

theorem coordPartial_sub {f h : Coord n → V} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q - h q) p = coordPartial i f p - coordPartial i h p := by
  simp [coordPartial, fderiv_fun_sub hf hh]

theorem coordPartial_neg (f : Coord n → V) (i : Fin n) (p : Coord n) :
    coordPartial i (fun q => -f q) p = -coordPartial i f p := by
  simp [coordPartial, fderiv_fun_neg]

/-- A constant factor comes out of the partial derivative, for every function. -/
theorem coordPartial_const_smul (c : ℝ) (f : Coord n → V) (i : Fin n) (p : Coord n) :
    coordPartial i (fun q => c • f q) p = c • coordPartial i f p := by
  have h : fderiv ℝ (fun q => c • f q) p = c • fderiv ℝ f p := by
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) p
  simp [coordPartial, h]

theorem coordPartial_sum {ι : Type*} (s : Finset ι) {F : ι → Coord n → V} {p : Coord n}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) p) (i : Fin n) :
    coordPartial i (fun q => ∑ a ∈ s, F a q) p = ∑ a ∈ s, coordPartial i (F a) p := by
  simp [coordPartial, fderiv_fun_sum hF]

theorem coordPartial_smul {c : Coord n → ℝ} {f : Coord n → V} {p : Coord n} (hc : DifferentiableAt ℝ c p)
    (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => c q • f q) p = c p • coordPartial i f p + coordPartial i c p • f p := by
  simp [coordPartial, fderiv_fun_smul hc hf]

/-- The chain rule for a function of one real variable after a real function on `ℝⁿ`. -/
theorem coordPartial_comp {φ : ℝ → V} {f : Coord n → ℝ} {p : Coord n} (hφ : DifferentiableAt ℝ φ (f p))
    (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => φ (f q)) p = coordPartial i f p • deriv φ (f p) := by
  have h := (hφ.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ f) p _ = _
  rw [h, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
  rfl

/-- The partial derivative in the `i`-th coordinate is the derivative along the `i`-th coordinate line. -/
theorem coordPartial_eq_deriv_update {f : Coord n → V} {p : Coord n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i f p = deriv (fun t => f (Function.update p i t)) (p i) := by
  have h1 : HasDerivAt (Function.update p i) (Pi.single i (1 : ℝ)) (p i) := hasDerivAt_update p i (p i)
  have h2 : HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (p i) h1).deriv.symm

/-- The partial derivative of a function of the one coordinate `x_j`, for every function. -/
theorem coordPartial_coord_fun (f : ℝ → V) (i j : Fin n) (p : Coord n) :
    coordPartial i (fun q => f (q j)) p = if i = j then deriv f (p j) else 0 := by
  by_cases hf : DifferentiableAt ℝ f (p j)
  · have hproj : HasFDerivAt (fun q : Coord n => q j) (ContinuousLinearMap.proj (R := ℝ) j) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
    have h := (HasFDerivAt.comp (f := fun q : Coord n => q j) p hf.hasFDerivAt hproj).fderiv
    change fderiv ℝ (f ∘ fun q : Coord n => q j) p _ = _
    rw [h, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have hn : ¬ DifferentiableAt ℝ (fun q : Coord n => f (q j)) p := by
      intro hd
      apply hf
      have h1 : DifferentiableAt ℝ (Function.update p j) (p j) := (hasDerivAt_update p j (p j)).differentiableAt
      have h2 : DifferentiableAt ℝ (fun q : Coord n => f (q j)) (Function.update p j (p j)) := by
        rw [Function.update_eq_self]; exact hd
      have h3 := DifferentiableAt.comp (p j) h2 h1
      have h4 : ((fun q : Coord n => f (q j)) ∘ Function.update p j) = f := by
        funext t; simp
      rwa [h4] at h3
    simp [coordPartial, fderiv_zero_of_not_differentiableAt hn, deriv_zero_of_not_differentiableAt hf]

/-- The first partials of a function that is `C²` at `p` are differentiable at `p`. -/
theorem differentiableAt_coordPartial {f : Coord n → V} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) (i : Fin n) :
    DifferentiableAt ℝ (coordPartial i f) p := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

/-- The partials of a `C^{m+1}` function are `C^m`. -/
theorem contDiffAt_coordPartial {f : Coord n → V} {p : Coord n} {m k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f p)
    (hmk : m + 1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (coordPartial i f) p :=
  (hf.fderiv_right hmk).clm_apply contDiffAt_const

/-- A function that is `C²` at `p` is differentiable near `p`. -/
theorem eventually_differentiableAt {f : Coord n → V} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  (hf.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num)

/-- Second partials of a function that is `C²` at `p` commute at `p`. -/
theorem coordPartial_comm {f : Coord n → V} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    coordPartial i (coordPartial j f) p = coordPartial j (coordPartial i f) p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : Fin n, coordPartial a (coordPartial b f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have h2 := fderiv_clm_apply h1 (differentiableAt_const (Pi.single b (1 : ℝ) : Coord n))
    change fderiv ℝ (fun q => fderiv ℝ f q (Pi.single b 1)) p (Pi.single a 1) = _
    rw [h2]
    simp
  rw [key, key]
  exact hf.isSymmSndFDerivAt (by simp) _ _

end Vector

section Real

theorem coordPartial_const_mul (c : ℝ) (f : Coord n → ℝ) (i : Fin n) (p : Coord n) :
    coordPartial i (fun q => c * f q) p = c * coordPartial i f p :=
  coordPartial_const_smul c f i p

theorem coordPartial_mul_const (f : Coord n → ℝ) (c : ℝ) (i : Fin n) (p : Coord n) :
    coordPartial i (fun q => f q * c) p = coordPartial i f p * c := by
  simp only [mul_comm _ c, coordPartial_const_mul]

theorem coordPartial_div_const (f : Coord n → ℝ) (c : ℝ) (i : Fin n) (p : Coord n) :
    coordPartial i (fun q => f q / c) p = coordPartial i f p / c := by
  simp only [div_eq_mul_inv, coordPartial_mul_const]

theorem coordPartial_mul {f h : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q * h q) p = coordPartial i f p * h p + f p * coordPartial i h p := by
  simp [coordPartial, fderiv_fun_mul hf hh]
  ring

/-- The chain rule for real functions. -/
theorem coordPartial_real_comp {φ : ℝ → ℝ} {f : Coord n → ℝ} {p : Coord n} (hφ : DifferentiableAt ℝ φ (f p))
    (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => φ (f q)) p = deriv φ (f p) * coordPartial i f p := by
  rw [coordPartial_comp hφ hf, smul_eq_mul, mul_comm]

theorem coordPartial_pow {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (m : ℕ) (i : Fin n) :
    coordPartial i (fun q => f q ^ m) p = m * f p ^ (m - 1) * coordPartial i f p := by
  rw [coordPartial_real_comp (φ := fun x => x ^ m) (differentiableAt_pow m) hf]
  simp

theorem coordPartial_inv {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0)
    (i : Fin n) : coordPartial i (fun q => (f q)⁻¹) p = -coordPartial i f p / f p ^ 2 := by
  rw [coordPartial_real_comp (φ := fun x => x⁻¹) (differentiableAt_inv hne) hf, (hasDerivAt_inv hne).deriv]
  ring

theorem coordPartial_div {f h : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (hne : h p ≠ 0) (i : Fin n) :
    coordPartial i (fun q => f q / h q) p =
      (coordPartial i f p * h p - f p * coordPartial i h p) / h p ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [coordPartial_mul (h := fun q => (h q)⁻¹) hf (hh.fun_inv hne), coordPartial_inv hh hne]
  field_simp
  ring

theorem coordPartial_exp {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => Real.exp (f q)) p = Real.exp (f p) * coordPartial i f p := by
  rw [coordPartial_real_comp Real.differentiableAt_exp hf, Real.deriv_exp]

theorem coordPartial_sin {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => Real.sin (f q)) p = Real.cos (f p) * coordPartial i f p := by
  rw [coordPartial_real_comp Real.differentiableAt_sin hf, Real.deriv_sin]

theorem coordPartial_cos {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => Real.cos (f q)) p = -Real.sin (f p) * coordPartial i f p := by
  rw [coordPartial_real_comp Real.differentiableAt_cos hf, Real.deriv_cos]

/-- The partial derivative of a coordinate. -/
@[simp] theorem coordPartial_coord (i j : Fin n) (p : Coord n) :
    coordPartial i (fun q : Coord n => q j) p = if i = j then 1 else 0 := by
  simpa using coordPartial_coord_fun (fun x : ℝ => x) i j p

end Real

end RH.GravityLaw.Calculus
