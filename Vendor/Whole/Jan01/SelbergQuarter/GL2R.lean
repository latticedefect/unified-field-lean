import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Selberg's ¼, part Q2 (the group): Cartan decomposition of `GL₂(ℝ)` and the distance `d(g·i, i)`

Plan: `dag/plans/2027-01-01_selberg_quarter_plan.md`, part Q2.

## What is proved

* `rot θ` is the rotation matrix; `rot_mem : rot θ ∈ SO(2)`, `rot_add`, `rot_transpose`.
* **Cartan with respect to `SO(2)`** (`cartan`, `cartan_GL`): every real `2 × 2` matrix `g` with `det g ≠ 0` is
  `rot θ₁ · diag(d₁, d₂) · rot θ₂` with `d₁ ≥ |d₂| > 0`; `d₂` has the sign of `det g`. This is the singular value
  decomposition with the sign absorbed. The proof is explicit: `g` acts on `ℂ = ℝ²` as `z ↦ αz + βz̄`, and the rotations
  turn `α`, `β` to the positive axis; `d₁ = |α| + |β|`, `d₂ = |α| − |β|`.
* `transpose_mem_double_coset`: `gᵀ = k · g · k'` with `k, k' ∈ SO(2)`.
* **Distance.** `hdist g = dist (g • I) I` in Mathlib's hyperbolic metric on `ℍ` (`UpperHalfPlane.dist`), for Mathlib's
  action of `GL (Fin 2) ℝ` on `ℍ`. `cosh_hdist`: for `det g > 0`, `cosh (hdist g) = ‖g‖_F² / (2 |det g|)`, with
  `‖g‖_F² = frob g = Σ g_ij²`.
* `hdist_eq_log_cartan`: in Cartan terms `hdist g = log (d₁ / |d₂|)`.
* `hdist_orth_mul_mul`: `hdist` is bi-`SO(2)`-invariant (in fact bi-`O(2)`-invariant on `det > 0`);
  `hdist_scalar_mul`: `hdist (λ g) = hdist g` for every scalar `λ`.
* `dist_smul_of_det_pos`: every `g` with `det g > 0` acts on `ℍ` by an isometry (from Mathlib's `IsIsometricSMul SL(2, ℝ) ℍ`).

Reuses: Mathlib's `UpperHalfPlane.cosh_dist`, `UpperHalfPlane.glAction`, `IsIsometricSMul SL(2, ℝ) ℍ`, `Complex.arg`.
The Haar lower bound is in `GL2RHaar.lean`. No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open Matrix Real UpperHalfPlane
open scoped MatrixGroups

namespace RH.SelbergQuarter

/-! ## 1. Rotations -/

/-- The rotation matrix by the angle `θ`. -/
def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

theorem rot_add (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

theorem rot_zero : rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

theorem rot_transpose (θ : ℝ) : (rot θ)ᵀ = rot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

theorem det_rot (θ : ℝ) : (rot θ).det = 1 := by
  simp [rot, det_fin_two]; nlinarith [sin_sq_add_cos_sq θ]

theorem rot_mem (θ : ℝ) : rot θ ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, rot_transpose, rot_add, add_neg_cancel,
    rot_zero]
  exact ⟨rfl, det_rot θ⟩

/-- `rot u · diag(d₁, d₂) · rot v`, entry by entry, with `A = (d₁ + d₂)/2`, `B = (d₁ − d₂)/2`. -/
theorem rot_diag_rot (u v d₁ d₂ : ℝ) :
    rot u * diagonal ![d₁, d₂] * rot v =
      !![(d₁ + d₂) / 2 * cos (u + v) + (d₁ - d₂) / 2 * cos (u - v),
          (d₁ - d₂) / 2 * sin (u - v) - (d₁ + d₂) / 2 * sin (u + v);
        (d₁ + d₂) / 2 * sin (u + v) + (d₁ - d₂) / 2 * sin (u - v),
          (d₁ + d₂) / 2 * cos (u + v) - (d₁ - d₂) / 2 * cos (u - v)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add, cos_sub, sin_sub, vecMul_diagonal] <;> ring

/-! ## 2. The Cartan decomposition -/

/-- **Cartan decomposition of `GL₂(ℝ)` with respect to `SO(2)`.** Every invertible real `2 × 2` matrix is
`rot θ₁ · diag(d₁, d₂) · rot θ₂` with `d₁ ≥ |d₂| > 0`. -/
theorem cartan (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det ≠ 0) :
    ∃ θ₁ θ₂ d₁ d₂ : ℝ, |d₂| ≤ d₁ ∧ 0 < |d₂| ∧ g = rot θ₁ * diagonal ![d₁, d₂] * rot θ₂ := by
  set p : ℂ := ⟨g 0 0 + g 1 1, g 1 0 - g 0 1⟩
  set q : ℂ := ⟨g 0 0 - g 1 1, g 1 0 + g 0 1⟩
  have hpc := Complex.norm_mul_cos_arg p
  have hps := Complex.norm_mul_sin_arg p
  have hqc := Complex.norm_mul_cos_arg q
  have hqs := Complex.norm_mul_sin_arg q
  have hpn := norm_nonneg p
  have hqn := norm_nonneg q
  have key : g = rot ((Complex.arg p + Complex.arg q) / 2) *
      diagonal ![(‖p‖ + ‖q‖) / 2, (‖p‖ - ‖q‖) / 2] * rot ((Complex.arg p - Complex.arg q) / 2) := by
    rw [rot_diag_rot]
    have e1 : (Complex.arg p + Complex.arg q) / 2 + (Complex.arg p - Complex.arg q) / 2 = Complex.arg p := by
      ring
    have e2 : (Complex.arg p + Complex.arg q) / 2 - (Complex.arg p - Complex.arg q) / 2 = Complex.arg q := by
      ring
    rw [e1, e2]
    have h1 : (‖p‖ + ‖q‖) / 2 + (‖p‖ - ‖q‖) / 2 = ‖p‖ := by ring
    have h2 : (‖p‖ + ‖q‖) / 2 - (‖p‖ - ‖q‖) / 2 = ‖q‖ := by ring
    rw [h1, h2]
    simp only [p, q] at hpc hps hqc hqs
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  refine ⟨_, _, _, _, ?_, ?_, key⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_pos]
    intro h0
    apply hg
    rw [key, det_mul, det_mul, det_rot, det_rot, det_diagonal, Fin.prod_univ_two]
    simp [h0]

/-- The Cartan decomposition of an element of `GL (Fin 2) ℝ`, with the rotations in `SO(2)` and the sign of `d₂`
that of `det g`. -/
theorem cartan_GL (g : GL (Fin 2) ℝ) :
    ∃ θ₁ θ₂ d₁ d₂ : ℝ, |d₂| ≤ d₁ ∧ 0 < |d₂| ∧ (g : Matrix (Fin 2) (Fin 2) ℝ).det = d₁ * d₂ ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) = rot θ₁ * diagonal ![d₁, d₂] * rot θ₂ := by
  obtain ⟨θ₁, θ₂, d₁, d₂, h1, h2, h⟩ := cartan (g : Matrix (Fin 2) (Fin 2) ℝ) (by
    simpa using (Matrix.GeneralLinearGroup.det g).ne_zero)
  refine ⟨θ₁, θ₂, d₁, d₂, h1, h2, ?_, h⟩
  rw [h, det_mul, det_mul, det_rot, det_rot, det_diagonal, Fin.prod_univ_two]
  simp

/-- The Cartan decomposition gives the symmetry `gᵀ ∈ SO(2) · g · SO(2)`. -/
theorem transpose_mem_double_coset (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det ≠ 0) :
    ∃ k ∈ specialOrthogonalGroup (Fin 2) ℝ, ∃ k' ∈ specialOrthogonalGroup (Fin 2) ℝ, gᵀ = k * g * k' := by
  obtain ⟨θ₁, θ₂, d₁, d₂, -, -, h⟩ := cartan g hg
  refine ⟨rot (-θ₁ - θ₂), rot_mem _, rot (-θ₁ - θ₂), rot_mem _, ?_⟩
  have hD : (diagonal ![d₁, d₂])ᵀ = diagonal ![d₁, d₂] := diagonal_transpose _
  rw [h, transpose_mul, transpose_mul, hD, rot_transpose, rot_transpose]
  simp only [Matrix.mul_assoc]
  have e1 : -θ₁ - θ₂ + θ₁ = -θ₂ := by ring
  have e2 : θ₂ + (-θ₁ - θ₂) = -θ₁ := by ring
  rw [← Matrix.mul_assoc (rot (-θ₁ - θ₂)), rot_add, rot_add, e1, e2]

/-! ## 3. The hyperbolic distance of `g · i` from `i` -/

/-- `r(g) = d_hyp(g · i, i)`, for Mathlib's action of `GL (Fin 2) ℝ` on `ℍ` and its hyperbolic metric. -/
def hdist (g : GL (Fin 2) ℝ) : ℝ := dist (g • I) I

/-- The squared Frobenius norm `Σ g_ij²`. -/
def frob (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

theorem frob_eq_trace (M : Matrix (Fin 2) (Fin 2) ℝ) : frob M = trace (Mᵀ * M) := by
  simp [frob, trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem frob_orth_mul (k M : Matrix (Fin 2) (Fin 2) ℝ) (hk : k ∈ orthogonalGroup (Fin 2) ℝ) :
    frob (k * M) = frob M := by
  rw [mem_orthogonalGroup_iff'] at hk
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᵀ, hk,
    Matrix.one_mul]

theorem frob_mul_orth (k M : Matrix (Fin 2) (Fin 2) ℝ) (hk : k ∈ orthogonalGroup (Fin 2) ℝ) :
    frob (M * k) = frob M := by
  rw [mem_orthogonalGroup_iff] at hk
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, hk, Matrix.mul_one]

theorem val_det (g : GL (Fin 2) ℝ) :
    ((Matrix.GeneralLinearGroup.det g : ℝˣ) : ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ).det := rfl

theorem cosh_alg (a b c d D : ℝ) (hD : D ≠ 0) (hN : c ^ 2 + d ^ 2 ≠ 0)
    (hl : (a * c + b * d) ^ 2 + D ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) :
    1 + (((a * c + b * d) / (c ^ 2 + d ^ 2)) ^ 2 + (D / (c ^ 2 + d ^ 2) - 1) ^ 2) /
      (2 * (D / (c ^ 2 + d ^ 2)) * 1) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / (2 * D) := by
  field_simp
  linear_combination hl

/-- **`cosh r(g) = ‖g‖_F² / (2 |det g|)`** for `det g > 0`. -/
theorem cosh_hdist (g : GL (Fin 2) ℝ) (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
    cosh (hdist g) = frob g / (2 * |(g : Matrix (Fin 2) (Fin 2) ℝ).det|) := by
  have hg' : 0 < ((Matrix.GeneralLinearGroup.det g : ℝˣ) : ℝ) := hg
  set a := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = a * d - b * c := det_fin_two _
  have hN : Complex.normSq (denom g I) = c ^ 2 + d ^ 2 := by
    simp [denom, Complex.normSq_apply, c, d]; ring
  have hNpos : 0 < c ^ 2 + d ^ 2 := by
    rw [← hN]; exact Complex.normSq_pos.2 (denom_ne_zero g I)
  have him : (g • I).im = (a * d - b * c) / (c ^ 2 + d ^ 2) := by
    rw [im_smul_eq_div_normSq, hN, val_det, hdet, abs_of_pos (hdet ▸ hg)]; simp
  have hre : (g • I).re = (a * c + b * d) / (c ^ 2 + d ^ 2) := by
    rw [re_smul, Complex.div_re, hN]
    simp [num, denom, a, b, c, d]
    field_simp
    ring
  have hz : ‖((g • I : ℍ) : ℂ) - ((I : ℍ) : ℂ)‖ ^ 2 = (g • I).re ^ 2 + ((g • I).im - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [coe_I]; ring
  have hf : frob g = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := rfl
  have hD : 0 < a * d - b * c := hdet ▸ hg
  unfold hdist
  rw [cosh_dist, Complex.dist_eq, hz, hre, him, I_im, hf, hdet, abs_of_pos hD]
  exact cosh_alg a b c d _ hD.ne' hNpos.ne' (by ring)

/-- `cosh` is injective on `[0, ∞)`. -/
theorem eq_of_cosh_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : cosh x = cosh y) : x = y := by
  have h1 := (cosh_le_cosh (x := x) (y := y)).1 h.le
  have h2 := (cosh_le_cosh (x := y) (y := x)).1 h.ge
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h1 h2
  exact le_antisymm h1 h2

theorem hdist_nonneg (g : GL (Fin 2) ℝ) : 0 ≤ hdist g := dist_nonneg

/-- `r(λ g) = r(g)` for every scalar `λ`: the scalars act trivially on `ℍ`. -/
theorem hdist_scalar_mul (u : ℝˣ) (g : GL (Fin 2) ℝ) :
    hdist (GeneralLinearGroup.scalar (Fin 2) u * g) = hdist g := by
  unfold hdist; rw [mul_smul, glScalar_smul]

theorem det_mul_orth {k₁ g k₂ : GL (Fin 2) ℝ}
    (h₁ : (k₁ : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ)
    (h₂ : (k₂ : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ) :
    ((k₁ * g * k₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have e1 : (k₁ : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := h₁.2
  have e2 : (k₂ : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := h₂.2
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, e1, e2, one_mul, mul_one]

/-- **`r` is bi-`SO(2)`-invariant.** -/
theorem hdist_orth_mul_mul (k₁ g k₂ : GL (Fin 2) ℝ)
    (h₁ : (k₁ : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ)
    (h₂ : (k₂ : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
    hdist (k₁ * g * k₂) = hdist g := by
  have hd := det_mul_orth (g := g) h₁ h₂
  apply eq_of_cosh_eq (hdist_nonneg _) (hdist_nonneg _)
  rw [cosh_hdist _ (hd ▸ hg), cosh_hdist _ hg, hd, Units.val_mul, Units.val_mul, frob_mul_orth _ _ h₂.1,
    frob_orth_mul _ _ h₁.1]

/-- **`r = log (d₁ / |d₂|)` in Cartan coordinates**, for `det g > 0`. -/
theorem hdist_eq_log_cartan (g : GL (Fin 2) ℝ) (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    {θ₁ θ₂ d₁ d₂ : ℝ} (h1 : |d₂| ≤ d₁) (h2 : 0 < |d₂|)
    (h : (g : Matrix (Fin 2) (Fin 2) ℝ) = rot θ₁ * diagonal ![d₁, d₂] * rot θ₂) :
    hdist g = log (d₁ / |d₂|) := by
  have hd1 : 0 < d₁ := lt_of_lt_of_le h2 h1
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = d₁ * d₂ := by
    rw [h, det_mul, det_mul, det_rot, det_rot, det_diagonal, Fin.prod_univ_two]; simp
  have hd2 : 0 < d₂ := by
    rw [hdet] at hg; exact pos_of_mul_pos_right hg hd1.le
  rw [abs_of_pos hd2] at h1 ⊢
  have hfr : frob (g : Matrix (Fin 2) (Fin 2) ℝ) = d₁ ^ 2 + d₂ ^ 2 := by
    rw [h, frob_mul_orth _ _ (rot_mem _).1, frob_orth_mul _ _ (rot_mem _).1]; simp [frob]
  apply eq_of_cosh_eq (hdist_nonneg _) (Real.log_nonneg ((one_le_div hd2).2 h1))
  rw [cosh_hdist _ hg, cosh_log (div_pos hd1 hd2), hfr, hdet, abs_of_pos (mul_pos hd1 hd2)]
  field_simp

/-- Every `g` with `det g > 0` acts on `ℍ` as an element of `SL(2, ℝ)`. -/
theorem exists_SL_smul (g : GL (Fin 2) ℝ) (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
    ∃ s : SL(2, ℝ), ∀ z : ℍ, g • z = s • z := by
  set t := √((g : Matrix (Fin 2) (Fin 2) ℝ).det)
  have ht : 0 < t := Real.sqrt_pos.2 hg
  have htt : t * t = (g : Matrix (Fin 2) (Fin 2) ℝ).det := Real.mul_self_sqrt hg.le
  have hs1 : (t⁻¹ • (g : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
    rw [det_smul, Fintype.card_fin, ← htt]; field_simp
  let s : SL(2, ℝ) := ⟨t⁻¹ • (g : Matrix (Fin 2) (Fin 2) ℝ), hs1⟩
  refine ⟨s, fun z => UpperHalfPlane.ext ?_⟩
  · rw [coe_specialLinearGroup_apply s z, coe_smul_of_det_pos hg]
    have ht' : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 ht).ne'
    have hs : ∀ i j, (s : Matrix (Fin 2) (Fin 2) ℝ) i j = t⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℝ) i j :=
      fun i j => rfl
    have hc : ∀ x y : ℂ, ((t⁻¹ : ℝ) : ℂ) * x / (((t⁻¹ : ℝ) : ℂ) * y) = x / y :=
      fun x y => mul_div_mul_left x y ht'
    simp only [num, denom, Algebra.algebraMap_self, RingHom.id_apply, hs, Complex.ofReal_mul]
    rw [← hc]
    congr 1 <;> ring

/-- **Every `g` with `det g > 0` is an isometry of `ℍ`.** -/
theorem dist_smul_of_det_pos (g : GL (Fin 2) ℝ) (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (z w : ℍ) :
    dist (g • z) (g • w) = dist z w := by
  obtain ⟨s, hs⟩ := exists_SL_smul g hg
  rw [hs, hs]; exact dist_smul s z w

end RH.SelbergQuarter

#print axioms RH.SelbergQuarter.cartan
#print axioms RH.SelbergQuarter.cartan_GL
#print axioms RH.SelbergQuarter.transpose_mem_double_coset
#print axioms RH.SelbergQuarter.cosh_hdist
#print axioms RH.SelbergQuarter.hdist_eq_log_cartan
#print axioms RH.SelbergQuarter.hdist_orth_mul_mul
#print axioms RH.SelbergQuarter.hdist_scalar_mul
#print axioms RH.SelbergQuarter.dist_smul_of_det_pos
