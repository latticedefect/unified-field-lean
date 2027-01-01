import Vendor.Whole.Jan01.TurningLambda.Hole
import Vendor.Whole.Dec31.DeSitterHole.Metric

/-!
# Without spin it is the hole at rest with `Λ`, of either sign

**In plain words.** The tree's hole with `Λ` and no spin, `RH.DeSitterHole.holeC`, is written with the sphere laid out flat (stereographic coordinates `x, y`); the turning hole with the angles `cos θ` and `φ`. `flatten` goes from one to the other, `x + iy = 2 tan(θ/2) e^{iφ}`.

* **`still_is_hole`**: the turning hole with spin zero is the pullback of `holeC 1 1 (2M) k`, for every `k`. **`still_is_ads`**: with `k = −1/L²` that is the tree's anti-de Sitter hole `RH.GravityLaw.AdsHole.hole`.

**Triviality check.** A change of coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrVacuum RH.GravityLaw.AdsHole RH.DeSitterHole Real Matrix

/-- `2 tan(θ/2)` in terms of `c = cos θ`. -/
def flatR (c : ℝ) : ℝ := 2 * √((1 - c) / (1 + c))

/-- From the angles to the flat sheet. -/
def flatten (q : Coord 4) : Coord 4 := ![q 0, q 1, flatR (q 2) * cos (q 3), flatR (q 2) * sin (q 3)]

variable {c : ℝ}

theorem flatR_sq (h1 : -1 < c) (h2 : c < 1) : flatR c ^ 2 = 4 * (1 - c) / (1 + c) := by
  rw [flatR, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]; ring

theorem flatR_pos (h1 : -1 < c) (h2 : c < 1) : 0 < flatR c := mul_pos two_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)))

theorem hasDerivAt_flatR (h1 : -1 < c) (h2 : c < 1) : HasDerivAt flatR (-4 / ((1 + c) ^ 2 * flatR c)) c := by
  have n : 1 + c ≠ 0 := by linarith
  have pos : (1 - c) / (1 + c) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have h := ((((hasDerivAt_id' c).const_sub 1).fun_div ((hasDerivAt_id' c).const_add 1) n).sqrt pos).const_mul 2
  refine h.congr_deriv ?_
  have s0 : √((1 - c) / (1 + c)) ≠ 0 := (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
  rw [flatR]; field_simp; ring

/-- The derivative of `flatten`. -/
theorem jacobian_flatten {q : Coord 4} (h1 : -1 < q 2) (h2 : q 2 < 1) : jacobian flatten q =
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -4 / ((1 + q 2) ^ 2 * flatR (q 2)) * cos (q 3), -(flatR (q 2) * sin (q 3)); 0, 0, -4 / ((1 + q 2) ^ 2 * flatR (q 2)) * sin (q 3), flatR (q 2) * cos (q 3)] := by
  have p : ∀ k : Fin 4, HasFDerivAt (fun q : Coord 4 => q k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) q := fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt
  have dR := HasDerivAt.comp_hasFDerivAt (h₂ := flatR) (f := fun q : Coord 4 => q 2) q (hasDerivAt_flatR h1 h2) (p 2)
  have dc := HasDerivAt.comp_hasFDerivAt (h₂ := cos) (f := fun q : Coord 4 => q 3) q (hasDerivAt_cos (q 3)) (p 3)
  have ds := HasDerivAt.comp_hasFDerivAt (h₂ := sin) (f := fun q : Coord 4 => q 3) q (hasDerivAt_sin (q 3)) (p 3)
  have hx := dR.mul dc
  have hy := dR.mul ds
  ext i j
  revert i
  refine all4 ?_ ?_ ?_ ?_
  · show fderiv ℝ (fun q : Coord 4 => q 0) q (Pi.single j 1) = _
    rw [(p 0).fderiv]; fin_cases j <;> simp
  · show fderiv ℝ (fun q : Coord 4 => q 1) q (Pi.single j 1) = _
    rw [(p 1).fderiv]; fin_cases j <;> simp
  · show fderiv ℝ (fun q : Coord 4 => flatR (q 2) * cos (q 3)) q (Pi.single j 1) = _
    rw [show fderiv ℝ (fun q : Coord 4 => flatR (q 2) * cos (q 3)) q = _ from hx.fderiv]
    fin_cases j <;> simp <;> ring
  · show fderiv ℝ (fun q : Coord 4 => flatR (q 2) * sin (q 3)) q (Pi.single j 1) = _
    rw [show fderiv ℝ (fun q : Coord 4 => flatR (q 2) * sin (q 3)) q = _ from hy.fderiv]
    fin_cases j <;> simp <;> ring

/-- The flat sheet in the angles, with free letters. -/
theorem flat_matrix (F G D R s c r2 : ℝ) {v : ℝ} (e1 : D ^ 2 * G = r2 / v) (e2 : R ^ 2 * G = r2 * v) (sc : s ^ 2 + c ^ 2 = 1) :
    (!![-F, 0, 0, 0; 0, F⁻¹, 0, 0; 0, 0, r2 / v, 0; 0, 0, 0, r2 * v] : Matrix (Fin 4) (Fin 4) ℝ) =
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, D * c, -(R * s); 0, 0, D * s, R * c] : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * Matrix.diagonal ![-F, F⁻¹, G, G] * !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, D * c, -(R * s); 0, 0, D * s, R * c] := by
  have hd : Matrix.diagonal ![-F, F⁻¹, G, G] = !![-F, 0, 0, 0; 0, F⁻¹, 0, 0; 0, 0, G, 0; 0, 0, 0, G] := by ext x y; fin_cases x <;> fin_cases y <;> rfl
  rw [hd]
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Matrix.transpose_apply] <;> entries
  all_goals first
    | ring1
    | (linear_combination (-1 : ℝ) * e1 - D ^ 2 * G * sc)
    | (linear_combination (-1 : ℝ) * e2 - R ^ 2 * G * sc)

theorem conf_flatten {q : Coord 4} (h1 : -1 < q 2) (h2 : q 2 < 1) : conf (n := 1) 1 (flatten q) = 2 / (1 + q 2) := by
  have n : 1 + q 2 ≠ 0 := by linarith
  have e : conf (n := 1) 1 (flatten q) = 1 + 1 / 4 * ((flatR (q 2) * cos (q 3)) ^ 2 + (flatR (q 2) * sin (q 3)) ^ 2) := by rw [conf, Fin.sum_univ_two]; rfl
  rw [e, show (flatR (q 2) * cos (q 3)) ^ 2 + (flatR (q 2) * sin (q 3)) ^ 2 = flatR (q 2) ^ 2 * (sin (q 3) ^ 2 + cos (q 3) ^ 2) by ring, sin_sq_add_cos_sq, flatR_sq h1 h2]
  field_simp; ring

/-- The hole at rest over the flat sheet. -/
theorem hole_flat (M k : ℝ) {q : Coord 4} (h1 : -1 < q 2) (h2 : q 2 < 1) : holeC 1 1 (2 * M) k (flatten q) =
    Matrix.diagonal (![-lapseC 1 1 (2 * M) k (q 1), (lapseC 1 1 (2 * M) k (q 1))⁻¹, (q 1 * (1 + q 2) / 2) ^ 2, (q 1 * (1 + q 2) / 2) ^ 2] : Fin 4 → ℝ) := by
  have n : 1 + q 2 ≠ 0 := by linarith
  have c0 : q 1 / conf (n := 1) 1 (flatten q) = q 1 * (1 + q 2) / 2 := by rw [conf_flatten h1 h2]; field_simp
  have f1 : flatten q 1 = q 1 := rfl
  rw [holeC, stat]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  refine all4 (P := fun i => statDiag (n := 1) (-1) 1 (lapseC 1 1 (2 * M) k) (flatten q) i = ![-lapseC 1 1 (2 * M) k (q 1), (lapseC 1 1 (2 * M) k (q 1))⁻¹, (q 1 * (1 + q 2) / 2) ^ 2, (q 1 * (1 + q 2) / 2) ^ 2] i) ?_ ?_ ?_ ?_ i
  · exact (statDiag_zero (n := 1) (-1) 1 _ (flatten q)).trans (by rw [f1]; exact neg_one_mul _)
  · exact (statDiag_one (n := 1) (-1) 1 _ (flatten q)).trans (by rw [f1]; rfl)
  · exact (statDiag_ss (n := 1) (-1) 1 (lapseC 1 1 (2 * M) k) (flatten q) 0).trans (by rw [f1, c0]; rfl)
  · exact (statDiag_ss (n := 1) (-1) 1 (lapseC 1 1 (2 * M) k) (flatten q) 1).trans (by rw [f1, c0]; rfl)

/-- The turning hole with no spin, entry by entry. -/
theorem still_matrix (M k : ℝ) {q : Coord 4} (hr : q 1 ≠ 0) : turning M 0 k q =
    !![-lapseC 1 1 (2 * M) k (q 1), 0, 0, 0; 0, (lapseC 1 1 (2 * M) k (q 1))⁻¹, 0, 0; 0, 0, q 1 ^ 2 / (1 - q 2 ^ 2), 0; 0, 0, 0, q 1 ^ 2 * (1 - q 2 ^ 2)] := by
  have hQ : QL M 0 k (q 1) = q 1 ^ 2 * lapseC 1 1 (2 * M) k (q 1) := by rw [QL, lapseC]; field_simp; ring
  have hP : PL 0 k (q 2) = 1 - q 2 ^ 2 := by rw [PL]; ring
  have hS : Sg 0 q = q 1 ^ 2 := by rw [Sg]; ring
  rw [turning, turn, hQ, hP, hS]
  generalize lapseC 1 1 (2 * M) k (q 1) = F
  have a1 : ((0 : ℝ) ^ 2 * (1 - q 2 ^ 2) - q 1 ^ 2 * F) / q 1 ^ 2 = -F := by field_simp; ring
  have a2 : q 1 ^ 2 / (q 1 ^ 2 * F) = F⁻¹ := div_mul_cancel_left₀ (pow_ne_zero 2 hr) F
  have a3 : ((q 1 ^ 2 + 0 ^ 2) ^ 2 * (1 - q 2 ^ 2) - 0 ^ 2 * (1 - q 2 ^ 2) ^ 2 * (q 1 ^ 2 * F)) / q 1 ^ 2 = q 1 ^ 2 * (1 - q 2 ^ 2) := by field_simp; ring
  rw [a1, a2, a3]
  simp only [zero_mul, zero_div]

/-- **The turning hole with no spin is the hole at rest with `Λ = 3k`.** -/
theorem still_is_hole (M k : ℝ) {q : Coord 4} (hr : q 1 ≠ 0) (h1 : -1 < q 2) (h2 : q 2 < 1) : turning M 0 k q = pullback flatten (holeC 1 1 (2 * M) k) q := by
  have n : 1 + q 2 ≠ 0 := by linarith
  have n' : 1 - q 2 ≠ 0 := by linarith
  have R2 := flatR_sq h1 h2
  have R0 := (flatR_pos h1 h2).ne'
  have v0 : 1 - q 2 ^ 2 ≠ 0 := by rw [show 1 - q 2 ^ 2 = (1 - q 2) * (1 + q 2) by ring]; exact mul_ne_zero n' n
  have e1 : (-4 / ((1 + q 2) ^ 2 * flatR (q 2))) ^ 2 * (q 1 * (1 + q 2) / 2) ^ 2 = q 1 ^ 2 / (1 - q 2 ^ 2) := by
    have : (-4 / ((1 + q 2) ^ 2 * flatR (q 2))) ^ 2 * (q 1 * (1 + q 2) / 2) ^ 2 = 4 * q 1 ^ 2 / ((1 + q 2) ^ 2 * flatR (q 2) ^ 2) := by field_simp; ring
    rw [this, R2]; field_simp; ring
  have e2 : flatR (q 2) ^ 2 * (q 1 * (1 + q 2) / 2) ^ 2 = q 1 ^ 2 * (1 - q 2 ^ 2) := by rw [R2]; field_simp; ring
  rw [still_matrix M k hr, pullback, jacobian_flatten h1 h2, flat_matrix _ _ _ _ _ _ _ e1 e2 (sin_sq_add_cos_sq (q 3))]
  exact congrArg (fun X => _ᵀ * X * _) (hole_flat M k h1 h2).symm

/-- **For `Λ < 0` it is the tree's anti-de Sitter hole.** -/
theorem still_is_ads (M L : ℝ) {q : Coord 4} (hr : q 1 ≠ 0) (h1 : -1 < q 2) (h2 : q 2 < 1) : turning M 0 (-(1 / L ^ 2)) q = pullback flatten (hole 1 1 (2 * M) L) q := by
  rw [still_is_hole M _ hr h1 h2, ads_is_case]

end RH.TurningLambda
