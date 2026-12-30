import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Echo
import Vendor.Whole.Dec30.OpenEnd.At167

/-!
# Wave system, Track J2, module 6: the opened 167 determinant does not vanish at `u = 1` (cell 12)

## Hits used

* `Definitions/Def_RH_Thesis_Ramanujan167.lean`: **`RH.Thesis.Ramanujan167.brandt167`**.
* `OpenEnd/At167.lean`: **`RH.OpenEnd.At167.B`** (`B₂(167)` over `ℂ`), **`sqrt2_sq`**, `sqrt2_ne`.
* `OpenEnd/Echo.lean`: **`RH.OpenEnd.Dop`**, **`RH.OpenEnd.P`**.

## This module

At `u = 1`, `q = 2`: `D_op(1) = det(3 − B − P_c)`. At the cell `c = 12`, **`M12_mul_N12`**: `(3 − B − P₁₂) · N = 198 · 1` for an
explicit integer matrix `N` (from Sage, checked by the kernel), so **`det_M12_ne_zero`** and **`Dop_one_ne_zero`**:
`D_op(1) ≠ 0` (Sage: `det(3 − B − P₁₂) = −6534`). In the echo's variable this is `Pz(√2) ≠ 0`: the photon's other closed Ihara
root `u = 1` (`1 + 2u² − 3u = (1 − u)(1 − 2u)`) is not a root once the loop is opened, so the bound state at `z = 1/√2` is a
pole of the echo and not cancelled (module 7, `photon_pole_167`).

**Triviality check.** A certificate: one integer matrix product, compared entry by entry. Nothing structural is claimed.

What is not here: the same at the cells `0` and `14` (Sage: `−3267`, `−6534`); not needed for the statements at `12`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Matrix
open RH.Thesis.Ramanujan167 (brandt167)

/-- `3 − B − P₁₂` over `ℤ`. -/
def M12 : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => (if i = j then 3 else 0) - brandt167 i j - (if i = j ∧ i = 12 then 1 else 0)

/-- `198 · (3 − B − P₁₂)⁻¹`, from Sage. -/
def N12 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![225, 252, 126, 180, 144, 120, 144, 132, 132, 0, 72, 42, -198, 120, 96;
  126, 252, 126, 180, 144, 120, 144, 132, 132, 0, 72, 42, -198, 120, 96;
  63, 126, 162, 90, 72, 60, 72, 66, 66, 0, 36, 54, -198, 60, 48;
  90, 180, 90, 270, 216, 180, 216, 198, 198, 0, 108, 30, -198, 180, 144;
  72, 144, 72, 216, 288, 210, 216, 222, 240, 0, 126, 24, -198, 210, 168;
  60, 120, 60, 180, 210, 252, 210, 198, 198, 0, 138, 20, -198, 186, 162;
  72, 144, 72, 216, 216, 210, 288, 240, 222, 0, 126, 24, -198, 210, 168;
  66, 132, 66, 198, 222, 198, 240, 324, 270, 0, 132, 22, -198, 264, 198;
  66, 132, 66, 198, 240, 198, 222, 270, 324, 0, 132, 22, -198, 264, 198;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -198, 0, 0;
  36, 72, 36, 108, 126, 138, 126, 132, 132, 0, 162, 12, -198, 138, 150;
  63, 126, 162, 90, 72, 60, 72, 66, 66, 0, 36, 120, -198, 60, 48;
  -99, -198, -198, -198, -198, -198, -198, -198, -198, -198, -198, -66, -198, -198, -198;
  60, 120, 60, 180, 210, 186, 210, 264, 264, 0, 138, 20, -198, 318, 228;
  48, 96, 48, 144, 168, 162, 168, 198, 198, 0, 150, 16, -198, 228, 288]

theorem M12_mul_N12 : M12 * N12 = (198 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  have h : ∀ i j, (M12 * N12) i j = ((198 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) i j := by decide +kernel
  exact Matrix.ext h

theorem det_M12_ne_zero : M12.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det M12_mul_N12
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one, Fintype.card_fin] at h
  norm_num at h

theorem sqrt2C_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := RH.OpenEnd.At167.sqrt2_sq

/-- **`D_op(1) ≠ 0` at the cell `12`**: `det(3 − B − P₁₂) ≠ 0`. -/
theorem Dop_one_ne_zero : RH.OpenEnd.Dop RH.OpenEnd.At167.B 12 (((√2 : ℝ) : ℂ) ^ 2) 1 ≠ 0 := by
  have e : (1 + ((√2 : ℝ) : ℂ) ^ 2 * 1 ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - (1 : ℂ) • RH.OpenEnd.At167.B +
      (1 - ((√2 : ℝ) : ℂ) ^ 2 * 1 ^ 2) • RH.OpenEnd.P 12 = (Int.castRingHom ℂ).mapMatrix M12 := by
    rw [sqrt2C_sq]
    ext i j
    simp only [M12, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, RH.OpenEnd.P, Matrix.diagonal_apply, smul_eq_mul, RH.OpenEnd.At167.B,
      eq_intCast, Int.cast_sub]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 12
      · subst hi; simp; ring
      · simp [hi]; ring
    · simp [hij]
  rw [RH.OpenEnd.Dop, e, ← RingHom.map_det]
  exact (Int.cast_ne_zero).2 det_M12_ne_zero

end RH.WaveSystem.TrackJ2
