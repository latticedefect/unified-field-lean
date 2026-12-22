import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-!
# Partial derivatives on `ℝ^ι`

* `pd i f x`: the partial derivative `∂_i f` at `x`.
* `HasPD f d x`: `f` is differentiable at `x` with partial derivatives `d`; the rules for sums, products, quotients, powers and
  the chain rule with a function of one variable.
* `pd_comm`: second partial derivatives of a `C²` function commute.

On the proof path: the calculus of `RH.MPHole.ricci_kerrSchild` and of the equal-spin metric.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivative `∂_i f` at `x`. -/
noncomputable def pd (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- The linear form with coefficients `d`. -/
noncomputable def lform (d : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ := ∑ i, d i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)

theorem lform_apply (d v : ι → ℝ) : lform d v = ∑ i, d i * v i := by
  simp [lform, _root_.sum_apply]

theorem lform_single (d : ι → ℝ) (i : ι) : lform d (Pi.single i 1) = d i := by
  simp [lform_apply, Pi.single_apply]

theorem eq_lform (L : (ι → ℝ) →L[ℝ] ℝ) : L = lform fun i => L (Pi.single i 1) := by
  ext v
  rw [lform_apply]
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- `f` is differentiable at `x` with partial derivatives `d`. -/
def HasPD (f : (ι → ℝ) → ℝ) (d : ι → ℝ) (x : ι → ℝ) : Prop := HasFDerivAt f (lform d) x

variable {f g : (ι → ℝ) → ℝ} {d e : ι → ℝ} {x : ι → ℝ}

theorem HasPD.of_eq {L : (ι → ℝ) →L[ℝ] ℝ} (h : HasFDerivAt f L x) (hL : ∀ v, L v = ∑ i, d i * v i) : HasPD f d x := by
  have : L = lform d := by ext v; rw [hL, lform_apply]
  unfold HasPD
  rwa [← this]

theorem HasPD.pd (h : HasPD f d x) (i : ι) : pd i f x = d i := by
  unfold RH.MPHole.pd
  rw [HasFDerivAt.fderiv h, lform_single]

theorem HasPD.differentiableAt (h : HasPD f d x) : DifferentiableAt ℝ f x := HasFDerivAt.differentiableAt h

theorem hasPD_of_differentiableAt (h : DifferentiableAt ℝ f x) : HasPD f (fun i => RH.MPHole.pd i f x) x := by
  unfold HasPD
  have := h.hasFDerivAt
  rwa [eq_lform (fderiv ℝ f x)] at this

theorem HasPD.congr_d (h : HasPD f d x) (he : ∀ i, d i = e i) : HasPD f e x := by
  rwa [show e = d from (funext he).symm]

theorem HasPD.congr_f (h : HasPD f d x) (hf : g =ᶠ[nhds x] f) : HasPD g d x :=
  HasFDerivAt.congr_of_eventuallyEq h hf

theorem hasPD_const (c : ℝ) : HasPD (fun _ : ι → ℝ => c) (fun _ => 0) x :=
  HasPD.of_eq (hasFDerivAt_const c x) fun v => by simp

theorem hasPD_coord (j : ι) : HasPD (fun y : ι → ℝ => y j) (fun i => if i = j then 1 else 0) x :=
  HasPD.of_eq (hasFDerivAt_apply (𝕜 := ℝ) j x) fun v => by simp

theorem HasPD.add (hf : HasPD f d x) (hg : HasPD g e x) : HasPD (fun y => f y + g y) (fun i => d i + e i) x :=
  HasPD.of_eq (HasFDerivAt.fun_add hf hg) fun v => by
    simp [lform_apply, add_mul, Finset.sum_add_distrib]

theorem HasPD.neg (hf : HasPD f d x) : HasPD (fun y => -f y) (fun i => -d i) x :=
  HasPD.of_eq (HasFDerivAt.fun_neg hf) fun v => by simp [lform_apply]

theorem HasPD.sub (hf : HasPD f d x) (hg : HasPD g e x) : HasPD (fun y => f y - g y) (fun i => d i - e i) x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasPD.mul (hf : HasPD f d x) (hg : HasPD g e x) :
    HasPD (fun y => f y * g y) (fun i => d i * g x + f x * e i) x :=
  HasPD.of_eq (HasFDerivAt.fun_mul hf hg) fun v => by
    simp only [add_apply, smul_apply, smul_eq_mul, lform_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem HasPD.const_mul (c : ℝ) (hf : HasPD f d x) : HasPD (fun y => c * f y) (fun i => c * d i) x :=
  ((hasPD_const c).mul hf).congr_d fun i => by ring

/-- The chain rule with a function of one variable. -/
theorem HasPD.comp_deriv {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (hf : HasPD f d x) :
    HasPD (fun y => φ (f y)) (fun i => φ' * d i) x :=
  HasPD.of_eq (hφ.comp_hasFDerivAt x hf) fun v => by
    simp [lform_apply, Finset.mul_sum, mul_assoc]

theorem HasPD.inv (hf : HasPD f d x) (h0 : f x ≠ 0) :
    HasPD (fun y => (f y)⁻¹) (fun i => -d i / f x ^ 2) x :=
  (HasPD.comp_deriv (hasDerivAt_inv h0) hf).congr_d fun i => by ring

theorem HasPD.div (hf : HasPD f d x) (hg : HasPD g e x) (h0 : g x ≠ 0) :
    HasPD (fun y => f y / g y) (fun i => (d i * g x - f x * e i) / g x ^ 2) x := by
  have := hf.mul (hg.inv h0)
  simp only [← div_eq_mul_inv] at this
  exact this.congr_d fun i => by field_simp; ring

theorem HasPD.pow (n : ℕ) (hf : HasPD f d x) :
    HasPD (fun y => f y ^ n) (fun i => n * f x ^ (n - 1) * d i) x :=
  HasPD.comp_deriv (hasDerivAt_pow n (f x)) hf

theorem HasPD.sum {α : Type*} {s : Finset α} {F : α → (ι → ℝ) → ℝ} {D : α → ι → ℝ}
    (h : ∀ a ∈ s, HasPD (F a) (D a) x) : HasPD (fun y => ∑ a ∈ s, F a y) (fun i => ∑ a ∈ s, D a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPD_const (ι := ι) (x := x) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem pd_congr (h : f =ᶠ[nhds x] g) (i : ι) : pd i f x = pd i g x := by
  unfold pd; rw [h.fderiv_eq]

theorem differentiableAt_pd (h : ContDiffAt ℝ 2 f x) (i : ι) : DifferentiableAt ℝ (pd i f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

/-- Second partial derivatives of a `C²` function commute. -/
theorem pd_comm (h : ContDiffAt ℝ 2 f x) (i j : ι) : pd i (pd j f) x = pd j (pd i f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : ι, pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ) : ι → ℝ) x)
    have h3 : pd a (pd b f) x = _ := congrArg (fun L => L (Pi.single a (1 : ℝ))) h2.fderiv
    rw [h3]
    simp
  rw [key, key]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

end RH.MPHole
