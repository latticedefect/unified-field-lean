import Vendor.Whole.Jan01.TurningLambda.Table

/-!
# The curvature of the turning metric with two free functions

**In plain words.** However the two functions `Q` and `P` are chosen, the whole curvature in the frame is four numbers (`curvF`): `A`, the curvature of the plane of time and radius; `B`, of the plane that touches the sphere; `C`, the same for all four planes that mix the two;
and `T`, the twist between the two. Ricci sees `A + 2C` and `B + 2C` and never the twist (`curvF_ricci`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

/-- The plane of time and radius. -/
def nA (a r c S Q P Q1 Q2 : ℝ) : ℝ := (-(S ^ 2 * Q2) + 4 * r * S * Q1 + (Q - a ^ 2 * P) * (2 * a ^ 2 * c ^ 2 - 6 * r ^ 2)) / (2 * S ^ 3)
/-- The plane that touches the sphere. -/
def nB (a r c S Q P P1 P2 : ℝ) : ℝ := (-(S ^ 2 * P2) + 4 * a ^ 2 * c * S * P1 + (Q - a ^ 2 * P) * (6 * a ^ 2 * c ^ 2 - 2 * r ^ 2)) / (2 * S ^ 3)
/-- The four planes that mix. -/
def nC (a r c S Q P Q1 P1 : ℝ) : ℝ := -(S * (a ^ 2 * c * P1 + r * Q1) + 2 * (Q - a ^ 2 * P) * (a ^ 2 * c ^ 2 - r ^ 2)) / (2 * S ^ 3)
/-- The twist. -/
def nT (a r c S Q P Q1 P1 : ℝ) : ℝ := a * (S * (c * Q1 - r * P1) - 4 * r * c * (Q - a ^ 2 * P)) / (2 * S ^ 3)

/-- **The curvature in the frame**: four numbers. `dᵢ` are the entries of the metric in the frame. -/
def curvF (d₀ d₁ d₂ d₃ A B C T : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let f01 : Matrix (Fin 4) (Fin 4) ℝ := !![0, C * d₁, 0, 0; -(C * d₀), 0, 0, 0; 0, 0, 0, T * d₁; 0, 0, T * d₀, 0]
  let f02 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, C * d₂, 0; 0, 0, 0, -(T * d₂); -(C * d₀), 0, 0, 0; 0, -(T * d₀), 0, 0]
  let f03 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, A * d₃; 0, 0, -(2 * T * d₂), 0; 0, 2 * T * d₁, 0, 0; -(A * d₀), 0, 0, 0]
  let f12 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 2 * T * d₃; 0, 0, B * d₂, 0; 0, -(B * d₁), 0, 0; -(2 * T * d₀), 0, 0, 0]
  let f13 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, T * d₃, 0; 0, 0, 0, C * d₃; T * d₁, 0, 0, 0; 0, -(C * d₁), 0, 0]
  let f23 : Matrix (Fin 4) (Fin 4) ℝ := !![0, -(T * d₃), 0, 0; -(T * d₂), 0, 0, 0; 0, 0, 0, C * d₃; 0, 0, -(C * d₂), 0]
  ![![0, f01, f02, f03], ![-f01, 0, f12, f13], ![-f02, -f12, 0, f23], ![-f03, -f13, -f23, 0]]

theorem curvF_anti (d₀ d₁ d₂ d₃ A B C T : ℝ) : ∀ x y : Fin 4, curvF d₀ d₁ d₂ d₃ A B C T y x = -curvF d₀ d₁ d₂ d₃ A B C T x y := by
  have z : (0 : Matrix (Fin 4) (Fin 4) ℝ) = -0 := neg_zero.symm
  exact all4 (all4 z rfl rfl rfl) (all4 (neg_neg _).symm z rfl rfl) (all4 (neg_neg _).symm (neg_neg _).symm z rfl) (all4 (neg_neg _).symm (neg_neg _).symm (neg_neg _).symm z)

/-- **What Ricci sees**: `A + 2C` along time and radius, `B + 2C` along the sphere. The twist drops out. -/
theorem curvF_ricci (d₀ d₁ d₂ d₃ A B C T : ℝ) : ∀ b d : Fin 4, ∑ x, curvF d₀ d₁ d₂ d₃ A B C T x d x b =
    (!![(A + 2 * C) * d₀, 0, 0, 0; 0, (B + 2 * C) * d₁, 0, 0; 0, 0, (B + 2 * C) * d₂, 0; 0, 0, 0, (A + 2 * C) * d₃] : Matrix (Fin 4) (Fin 4) ℝ) b d := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [curvF] <;> entries <;> ring1

variable {a r c S Q P : ℝ}

/-- The curvature of the frame `S/Q, S/P, P/S, −Q/S`. -/
abbrev phi (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  curvF (S / Q) (S / P) (P / S) (-Q / S) (nA a r c S Q P Q1 Q2) (nB a r c S Q P P1 P2) (nC a r c S Q P Q1 P1) (nT a r c S Q P Q1 P1)

/-- The curvature of the connection in the plane of two coordinates. -/
def curvW (a r c S Q P Q1 P1 Q2 P2 : ℝ) (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  tdw a r c S Q P Q1 P1 Q2 P2 i j - tdw a r c S Q P Q1 P1 Q2 P2 j i + (tw a r c S Q P Q1 P1 i * tw a r c S Q P Q1 P1 j - tw a r c S Q P Q1 P1 j * tw a r c S Q P Q1 P1 i)

/-- Unfolds the tables of a plane and compares the entries. -/
macro "plane " R:term : tactic => `(tactic| (
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [curvW, phi, tw, w0, w1, w2, w3, tdw, w0r, w0c, w1r, w1c, w2r, w2c, w3r, w3c, curvF, nA, nB, nC, nT, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul] <;> entries <;> lfin $R))

theorem plane01 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) : curvW a r c S Q P Q1 P1 Q2 P2 0 1 = a • phi a r c S Q P Q1 P1 Q2 P2 2 0 + phi a r c S Q P Q1 P1 Q2 P2 3 0 := by
  plane R

theorem plane02 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) : curvW a r c S Q P Q1 P1 Q2 P2 0 2 = a • phi a r c S Q P Q1 P1 Q2 P2 2 1 + phi a r c S Q P Q1 P1 Q2 P2 3 1 := by
  plane R

theorem plane12 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) : curvW a r c S Q P Q1 P1 Q2 P2 1 2 = phi a r c S Q P Q1 P1 Q2 P2 0 1 := by
  plane R

theorem plane03 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) : curvW a r c S Q P Q1 P1 Q2 P2 0 3 = S • phi a r c S Q P Q1 P1 Q2 P2 2 3 := by
  plane R

theorem plane13 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) :
    curvW a r c S Q P Q1 P1 Q2 P2 1 3 = (-(r ^ 2 + a ^ 2)) • phi a r c S Q P Q1 P1 Q2 P2 0 2 + (-(a * (1 - c ^ 2))) • phi a r c S Q P Q1 P1 Q2 P2 0 3 := by
  plane R

theorem plane23 (R : Rel a r c S Q P) (Q1 P1 Q2 P2 : ℝ) :
    curvW a r c S Q P Q1 P1 Q2 P2 2 3 = (-(r ^ 2 + a ^ 2)) • phi a r c S Q P Q1 P1 Q2 P2 1 2 + (-(a * (1 - c ^ 2))) • phi a r c S Q P Q1 P1 Q2 P2 1 3 := by
  plane R

end RH.TurningLambda
