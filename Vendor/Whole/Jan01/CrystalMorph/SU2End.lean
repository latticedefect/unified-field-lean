import Vendor.Whole.Jan01.CrystalMorph.Ends

/-!
# The end of the colour morph: the `SU(2)` crystal, its two colours with a step and its flat colour

At the end of `RH.ColourMorph` the links of the crystal fix the held colour, and the `ℤ₃` flux of `SU(3)` is the flux `−1` of `SU(2)` on the four
clock–shift faces at half the coupling (`RH.CrystalMorph.end_face_flux`, `end_face_plain`, `zz_plain`). Here is that `SU(2)` crystal at weak coupling.

* The links of the flux: `W₂ = (iσ_z, −iσ_z, iσ_x, −iσ_x)`. The faces `(0,1)`, `(2,3)` carry no flux (`W₂` commute there), the four others carry
  `−1` (they anticommute): `flux_zero`.
* **`su2_colours`**: linearised at the flux, the faces' cost `Σ_f w_f ‖L_f‖²` (`w = 1/2` without flux, `1/4` with) splits into the three colours
  `σ_x`, `σ_y`, `σ_z` with no cross terms: `Qx + Qy + Qz` (`U_i = W_i(1 + A_i)`, `A_i = i(x_i σ_x + y_i σ_y + z_i σ_z)`, `A_0 = 0`).
* **`modes_x`**, **`modes_z`**: in integer coordinates `σ_x` and `σ_z` are a change of axes `2(z₂ − u₂)²` and two modes
  `¾(4z² + 4u² − 2·(4/3) z u)`: `GaussChain`'s chain with the strength `4/3`, whose step is `3 − 2√2`, the rung `q = 2` of the Wick ladder
  (`su2_step_rung`, with `RH.CrystalMorph.su2_step`).
* **`flat_y`**: `σ_y` has no step. Its form is `(a + b)ᵀ P (a + b)` with `P` positive, so every staggered field `b = −a` costs nothing.

**What it says.** At the end of the morph two colours of `SU(2)` move at the `q = 2` rung, as the slow colours of `SU(3)` move at the `q = 3`
rung, and the third colour is flat at this order: the flux on the four clock–shift faces has Pfaffian `0` mod 2, so its vacuum has a modulus.

**Not here.** That the linearised form is the limit of the cost over `t²` along `SU(2)` (the Hessian at the flux); the quantum step of this
crystal (its Haar and Laplace integrals, as `CrystalStep` has them for `SU(3)`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CrystalMorph

open Matrix Complex

/-- `2 × 2` complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def pX : M2 := !![0, 1; 1, 0]
def pY : M2 := !![0, -I; I, 0]
def pZ : M2 := !![1, 0; 0, -1]

/-- The links of the flux at the end of the morph. -/
def W2 : Fin 4 → M2 := ![I • pZ, -(I • pZ), I • pX, -(I • pX)]

/-- The flux of a face: `1` on `(0,1)` and `(2,3)`, `−1` on the four clock–shift faces. -/
def eps (i j : Fin 4) : ℂ := if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else -1

/-- The weight of a face: `1/2` without flux, `1/4` with (half the coupling). -/
def wt (i j : Fin 4) : ℝ := if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 / 2 else 1 / 4

/-- **At the flux every face is at its minimum**: `W_i W_j = ε_ij W_j W_i`. -/
theorem flux_zero : ∀ i j : Fin 4, i < j → W2 i * W2 j - eps i j • (W2 j * W2 i) = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    (ext r c; fin_cases r <;> fin_cases c <;> simp [W2, eps, pX, pZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq])

/-- The size of a matrix, `Σ |X_rc|²`. -/
def frob (X : M2) : ℝ := ∑ r, ∑ c, ‖X r c‖ ^ 2

/-- A tangent at the flux in the three colours, with the first link fixed. -/
def tang (x y z : Fin 3 → ℝ) : Fin 4 → M2 :=
  Fin.cons 0 fun k => I • ((x k : ℂ) • pX + (y k : ℂ) • pY + (z k : ℂ) • pZ)

/-- The first-order change of a face, `U_i V_j − ε U_j V_i` at `U = W(1 + A)`, `V = W(1 + B)`. -/
def lin (A B : Fin 4 → M2) (i j : Fin 4) : M2 :=
  W2 i * A i * W2 j + W2 i * W2 j * B j - eps i j • (W2 j * A j * W2 i + W2 j * W2 i * B i)

/-- The faces' cost to second order. -/
def quadL (A B : Fin 4 → M2) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), wt i j * frob (lin A B i j)

/-- The colour `σ_x`, between a layer `a` and the next `b`. -/
def Qx (a b : Fin 3 → ℝ) : ℝ :=
  2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + a 0 * a 1 + a 0 * a 2 - 2 * a 1 * a 2 - b 0 * b 1 - b 0 * b 2 -
    2 * b 1 * b 2 + a 0 * b 1 + a 0 * b 2 - a 1 * b 0 + 2 * a 1 * b 2 - a 2 * b 0 + 2 * a 2 * b 1

/-- The colour `σ_y`. -/
def Qy (a b : Fin 3 → ℝ) : ℝ :=
  2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) - a 0 * a 1 - a 0 * a 2 - 2 * a 1 * a 2 - b 0 * b 1 - b 0 * b 2 -
    2 * b 1 * b 2 + 4 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) - a 0 * b 1 - a 0 * b 2 - a 1 * b 0 - 2 * a 1 * b 2 - a 2 * b 0 - 2 * a 2 * b 1

/-- The colour `σ_z`. -/
def Qz (a b : Fin 3 → ℝ) : ℝ :=
  2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + a 0 * a 1 + a 0 * a 2 - 2 * a 1 * a 2 - b 0 * b 1 - b 0 * b 2 -
    2 * b 1 * b 2 - a 0 * b 1 - a 0 * b 2 + a 1 * b 0 - 2 * a 1 * b 2 + a 2 * b 0 - 2 * a 2 * b 1

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- **Linearised at the flux the faces split into the three colours, with no cross terms.** -/
theorem su2_colours (ax ay az bx by' bz : Fin 3 → ℝ) :
    quadL (tang ax ay az) (tang bx by' bz) = Qx ax bx + Qy ay by' + Qz az bz := by
  simp only [quadL, frob, Fin.sum_univ_four, Fin.sum_univ_two, norm_sq_eq]
  simp [Finset.filter, Fin.sum_univ_four, lin, tang, W2, eps, wt, pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two, Fin.cons,
    Fin.cases, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Complex.ext_iff]
  simp only [Qx, Qy, Qz]
  ring

/-- The integer coordinates of the modes. -/
def mXs (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![-z 0 - z 1, z 0 + z 2, z 1 + z 2]
def mYx (u : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 0 + u 1, u 0 - u 2, u 1 - u 2]
def mYz (u : Fin 3 → ℝ) : Fin 3 → ℝ := ![-u 0 - u 1, -u 0 + u 2, -u 1 + u 2]

/-- **`σ_x` in its modes**: a change of axes and two modes of `GaussChain`'s chain with the strength `4/3`. -/
theorem modes_x (z u : Fin 3 → ℝ) : Qx (mXs z) (mYx u) = 2 * (z 2 - u 2) ^ 2 + 3 / 4 * (4 * z 0 ^ 2 + 4 * u 0 ^ 2 - 2 * (4 / 3) * (z 0 * u 0)) +
    3 / 4 * (4 * z 1 ^ 2 + 4 * u 1 ^ 2 - 2 * (4 / 3) * (z 1 * u 1)) := by
  simp [Qx, mXs, mYx]; ring

/-- **`σ_z` in its modes**: the same. -/
theorem modes_z (z u : Fin 3 → ℝ) : Qz (mXs z) (mYz u) = 2 * (z 2 - u 2) ^ 2 + 3 / 4 * (4 * z 0 ^ 2 + 4 * u 0 ^ 2 - 2 * (4 / 3) * (z 0 * u 0)) +
    3 / 4 * (4 * z 1 ^ 2 + 4 * u 1 ^ 2 - 2 * (4 / 3) * (z 1 * u 1)) := by
  simp [Qz, mXs, mYz]; ring

/-- The coordinates are changes of variables. -/
theorem mXs_inj : Function.Injective mXs := by
  intro z w h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [mXs] at h0 h1 h2
  ext k; fin_cases k <;> simp <;> linarith

theorem mYx_inj : Function.Injective mYx := by
  intro z w h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [mYx] at h0 h1 h2
  ext k; fin_cases k <;> simp <;> linarith

theorem mYz_inj : Function.Injective mYz := by
  intro z w h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [mYz] at h0 h1 h2
  ext k; fin_cases k <;> simp <;> linarith

/-- The block of `σ_y`: `P`, positive. -/
def pP (a : Fin 3 → ℝ) : ℝ := 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) - a 0 * a 1 - a 0 * a 2 - 2 * a 1 * a 2

theorem pP_pos (a : Fin 3 → ℝ) : 0 ≤ pP a := by
  unfold pP
  nlinarith [sq_nonneg (a 1 - a 2), sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0), sq_nonneg (a 1 + a 2 - a 0)]

/-- **`σ_y` has no step**: its form is `P(a + b)`, zero on every staggered field. -/
theorem flat_y : (∀ a b : Fin 3 → ℝ, Qy a b = pP (a + b)) ∧ (∀ a : Fin 3 → ℝ, Qy a (-a) = 0) ∧ ∀ a b, 0 ≤ Qy a b := by
  have e : ∀ a b : Fin 3 → ℝ, Qy a b = pP (a + b) := fun a b => by simp [Qy, pP]; ring
  refine ⟨e, fun a => ?_, fun a b => by rw [e]; exact pP_pos _⟩
  rw [e]; simp [pP]

/-- **The two colours with a step move at the rung `q = 2`**: strength `4/3`, step `3 − 2√2 = tan` of half the Wick turn of `q = 2`. -/
theorem su2_step_rung : rung (4 / 3) = 2 ∧ stepOf (4 / 3) = 3 - 2 * √2 ∧ stepOf (4 / 3) + 1 / stepOf (4 / 3) = 6 ∧
    stepOf (4 / 3) = tan (WickAngle.wickAngle 2 / 2) := by
  obtain ⟨h1, h2, h3⟩ := su2_step
  refine ⟨h2, h1, ?_, by rw [h1, h3]⟩
  rw [stepOf_add_inv (by norm_num) (by norm_num)]; norm_num

end RH.CrystalMorph
