import Vendor.Whole.Jan01.CrystalStep.Flux
import Vendor.Whole.Dec29.TwistedTorus.Linear

/-!
# The flux gives every small gluon field on the crystal an action of at least four times its size

Small fields near the flux: `a i t` is a matrix without trace for each of the four moves `i` and each layer `t` of a crystal `m` layers long. `TT i` carries a field one step along the move `i`.

* `TT_comm`: the four carryings commute, because the fluxes in the faces are in the centre.
* **`action_gap`**: the curvature of the field, `∑_{i<j} |∇_i a_j − ∇_j a_i|²`, and the gauge condition, `|∑ ∇_i* a_i|²`, are together at least `4 ∑ |a_i|²`, whatever `m` is. It is the tree's Hodge
  identity (`RH.TwistedTorus.hodge`) with `avg² + avg = 2`.

So in the smallest crystal with flux no direction of the field is flat but the changes of colour axes. Without the flux the constant commuting fields are flat.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Finset Matrix StatementsV3 RH.ColourLattice

/-- The size of a matrix, and the product it comes from: `Re tr (Xᴴ Y)`. -/
def ipm (X Y : M3) : ℝ := (Matrix.trace (Xᴴ * Y)).re

theorem ipm_add_left (X Y Z : M3) : ipm (X + Y) Z = ipm X Z + ipm Y Z := by
  unfold ipm; rw [conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem ipm_add_right (X Y Z : M3) : ipm X (Y + Z) = ipm X Y + ipm X Z := by
  unfold ipm; rw [Matrix.mul_add, trace_add, Complex.add_re]

theorem ipm_smul_left (r : ℝ) (X Y : M3) : ipm (r • X) Y = r * ipm X Y := by
  unfold ipm; rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

theorem ipm_smul_right (r : ℝ) (X Y : M3) : ipm X (r • Y) = r * ipm X Y := by
  unfold ipm; rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

theorem ipm_symm (X Y : M3) : ipm X Y = ipm Y X := by
  unfold ipm
  have h : (Xᴴ * Y)ᴴ = Yᴴ * X := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← h, trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem ipm_self (X : M3) : ipm X X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  unfold ipm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem ipm_nonneg (X : M3) : 0 ≤ ipm X X := by rw [ipm_self]; positivity

theorem ipm_link (i : Fin 4) (X Y : M3) : ipm (Wm i * X * (Wm i)ᴴ) (Wm i * Y * (Wm i)ᴴ) = ipm X Y := by
  unfold ipm
  congr 1
  have h := star_Wm i
  calc _ = Matrix.trace (Wm i * (Xᴴ * ((Wm i)ᴴ * Wm i) * Y) * (Wm i)ᴴ) := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- **The four links together at most double a gluon.** -/
theorem avg_size {X : M3} (h : X.trace = 0) : ipm (avg X) (avg X) ≤ 4 * ipm X X := by
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  have k : ∀ x y z : ℂ, ‖x + y + z - 2 * x‖ ^ 2 + ‖y + z + x - 2 * y‖ ^ 2 + ‖z + x + y - 2 * z‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    intro x y z
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [sq_nonneg (x.re + y.re + z.re), sq_nonneg (x.im + y.im + z.im)]
  have k1 := k (X 0 1) (X 1 2) (X 2 0)
  have k2 := k (X 0 2) (X 1 0) (X 2 1)
  rw [ipm_self, ipm_self]
  simp only [avg_entry, h, Fin.sum_univ_three]
  simp [a1, a2, a3, a4]
  nlinarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 1‖, sq_nonneg ‖X 2 2‖]

theorem avg_pair {X : M3} (h : X.trace = 0) (Y : M3) : ipm (avg X) Y ≤ ipm X X + ipm Y Y := by
  have h1 := avg_size h
  have h2 := ipm_nonneg (avg X + (-2 : ℝ) • Y)
  rw [ipm_add_left, ipm_add_right, ipm_add_right, ipm_smul_left, ipm_smul_left, ipm_smul_right, ipm_smul_right, ipm_symm Y (avg X)] at h2
  nlinarith

/-! ## Fields on the crystal -/

variable {m : ℕ} [NeZero m]

/-- A field: a matrix for each layer. -/
abbrev Fd (m : ℕ) := ZMod m → M3

/-- The product of two fields. -/
def ipF : Fd m →ₗ[ℝ] Fd m →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∑ t, ipm (f t) (g t))
    (fun f g k => by rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => ipm_add_left _ _ _)
    (fun r f g => by rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun t _ => ipm_smul_left _ _ _)
    (fun f g k => by rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => ipm_add_right _ _ _)
    (fun r f g => by rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun t _ => ipm_smul_right _ _ _)

theorem ipF_apply (f g : Fd m) : ipF f g = ∑ t, ipm (f t) (g t) := rfl

/-- A field carried one step along the move `i`. -/
def TT (i : Fin 4) : Fd m →ₗ[ℝ] Fd m where
  toFun f t := Wm i * f (t + 1) * (Wm i)ᴴ
  map_add' f g := by funext t; simp only [Pi.add_apply]; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r f := by funext t; simp only [Pi.smul_apply, RingHom.id_apply]; rw [Matrix.mul_smul, Matrix.smul_mul]

/-- And one step back. -/
def TT' (i : Fin 4) : Fd m →ₗ[ℝ] Fd m where
  toFun f t := (Wm i)ᴴ * f (t - 1) * Wm i
  map_add' f g := by funext t; simp only [Pi.add_apply]; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r f := by funext t; simp only [Pi.smul_apply, RingHom.id_apply]; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem TT_apply (i : Fin 4) (f : Fd m) (t : ZMod m) : TT i f t = Wm i * f (t + 1) * (Wm i)ᴴ := rfl

theorem TT_TT' (i : Fin 4) (f : Fd m) : TT i (TT' i f) = f := by
  funext t
  show Wm i * ((Wm i)ᴴ * f (t + 1 - 1) * Wm i) * (Wm i)ᴴ = f t
  have h := Wm_star i
  rw [add_sub_cancel_right]
  calc _ = (Wm i * (Wm i)ᴴ) * f t * (Wm i * (Wm i)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem ipF_TT (i : Fin 4) (f g : Fd m) : ipF (TT i f) (TT i g) = ipF f g := by
  simp only [ipF_apply, TT_apply, ipm_link]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun t => ipm (f t) (g t)

/-- Two links commute up to the flux. -/
theorem link_comm (i j : Fin 4) : ∃ z : ℂ, z * star z = 1 ∧ Wm j * Wm i = z • (Wm i * Wm j) := by
  obtain ⟨k, hk⟩ := zz_centre i j
  refine ⟨om ^ k, ?_, ?_⟩
  · rw [star_pow, ← mul_pow, show om * star om = 1 from centreSU3_mul_star, one_pow]
  · have h : W j * W i = RH.ColourGlue.centre 3 ^ k * (W i * W j) := by rw [← hk]; unfold zz; group
    have h2 := congrArg (Subtype.val : SUN 3 → M3) h
    have h3 : ((RH.ColourGlue.centre 3 ^ k * (W i * W j) : SUN 3) : M3) = ((RH.ColourGlue.centre 3 ^ k : SUN 3) : M3) * (Wm i * Wm j) := rfl
    rw [h3, coe_centre_pow, Matrix.smul_mul, Matrix.one_mul] at h2
    exact h2

/-- **The four carryings commute.** -/
theorem TT_comm (i j : Fin 4) (f : Fd m) : TT i (TT j f) = TT j (TT i f) := by
  obtain ⟨z, hz, h⟩ := link_comm i j
  funext t
  show Wm i * (Wm j * f (t + 1 + 1) * (Wm j)ᴴ) * (Wm i)ᴴ = Wm j * (Wm i * f (t + 1 + 1) * (Wm i)ᴴ) * (Wm j)ᴴ
  have e1 : Wm i * (Wm j * f (t + 1 + 1) * (Wm j)ᴴ) * (Wm i)ᴴ = (Wm i * Wm j) * f (t + 1 + 1) * (Wm i * Wm j)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e2 : Wm j * (Wm i * f (t + 1 + 1) * (Wm i)ᴴ) * (Wm j)ᴴ = (Wm j * Wm i) * f (t + 1 + 1) * (Wm j * Wm i)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, e2, h, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul]

theorem sum_TT (b : Fd m) (t : ZMod m) : ∑ i, TT i b t = avg (b (t + 1)) := rfl

/-- One field: the four differences along the moves are together at least four times its size. -/
theorem diff_low {b : Fd m} (h : ∀ t, (b t).trace = 0) : 4 * ipF b b ≤ ∑ i, ipF (TT i b - b) (TT i b - b) := by
  have e1 : ∀ i, ipF (TT i b - b) (TT i b - b) = 2 * ipF b b - 2 * ipF (TT i b) b := fun i => by
    have h1 := ipF_TT i b b
    have h2 : ipF b (TT i b) = ipF (TT i b) b := by simp only [ipF_apply]; exact sum_congr rfl fun t _ => ipm_symm _ _
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have e2 : ∑ i, ipF (TT i b) b = ∑ t, ipm (avg (b (t + 1))) (b t) := by
    have h3 : ∑ i, ipF (TT i b) b = ipF (∑ i, TT i b) b := by rw [map_sum, LinearMap.sum_apply]
    rw [h3, ipF_apply]
    exact sum_congr rfl fun t _ => by rw [Finset.sum_apply, sum_TT]
  have e3 : ∑ t, ipm (avg (b (t + 1))) (b t) ≤ 2 * ipF b b := by
    calc _ ≤ ∑ t, (ipm (b (t + 1)) (b (t + 1)) + ipm (b t) (b t)) := sum_le_sum fun t _ => avg_pair (h _) _
      _ = _ := by
        have h4 : ∑ t, ipm (b (t + 1)) (b (t + 1)) = ∑ t, ipm (b t) (b t) := Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun t => ipm (b t) (b t)
        rw [sum_add_distrib, h4, ipF_apply]; ring
  simp only [e1, sum_sub_distrib, ← mul_sum, e2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- **The flux gives every small gluon field an action of at least four times its size**, on a crystal of any length. -/
theorem action_gap {a : Fin 4 → Fd m} (h : ∀ i t, (a i t).trace = 0) :
    4 * ∑ i, ipF (a i) (a i) ≤
      ∑ i : Fin 4, ∑ j ∈ univ.filter (fun j : Fin 4 => i < j), ipF ((TT i (a j) - a j) - (TT j (a i) - a i)) ((TT i (a j) - a j) - (TT j (a i) - a i)) +
        ipF (∑ i, (TT' i (a i) - a i)) (∑ i, (TT' i (a i) - a i)) := by
  have hs : ∀ x y : Fd m, ipF x y = ipF y x := fun x y => by simp only [ipF_apply]; exact sum_congr rfl fun t _ => ipm_symm _ _
  rw [RH.TwistedTorus.hodge ipF TT TT' hs ipF_TT TT_TT' TT_comm a, sum_comm, mul_sum]
  exact sum_le_sum fun j _ => diff_low (h j)

end RH.CrystalStep
