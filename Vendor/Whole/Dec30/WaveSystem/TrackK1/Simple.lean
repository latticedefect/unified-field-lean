import Vendor.Whole.Dec30.WaveSystem.TrackK1.BoundState

/-!
# Wave system, Track K1, module 5c: the vacuum is a simple zero of the echo's denominator

## Hits used

* `WaveSystem/TrackJ2/Echo.lean`: **`DopPoly`**, **`eval_DopPoly`**, **`Pz`** (`= DopPoly(t²).comp(C t⁻¹ X)`), `Pz_ne_zero`.
* Module 1: **`fk_eq`** (`fk = (1 − qu) Rk`), `Rk`, `Ak`, `Ck`, `Qk`.
* Module 2: **`R_vac_pos`** (`R(1/q) > 0`).
* Modules 3–5: **`dop_eq_fk`**, `spec_vac`, `vac`, `tq`, `tq_sq`, `cellData`.

## This module

* **`DopPoly_eq`**: as polynomials, `D_op = (1 − qX) · Rpoly`, `Rpoly` the quotient of module 1 with the spectral data of the cell.
* **`rootMultiplicity_vacuum`**: `ord_{1/√q} Pz = 1` at every class of every Ramanujan family with `q ≥ 2`.
* **`rootMultiplicity_vacuum_Ps`**: `ord_{1/√q} Ps = 0`. Together: the vacuum is a **simple pole** of the echo `−Ps/Pz`.

What it teaches: the vacuum's pole is simple, as the constant's pole of `φ` at `s = 1` on the surface; the residue it leaves
(J2's `constraint_of_pole`) is one linear condition, not more.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial Complex Finset

theorem Rk_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (lam w : ι → ℝ) (i₀ : ι) (x : ℝ) :
    Rk (q : ℂ) (fun i => (lam i : ℂ)) (fun i => (w i : ℂ)) i₀ (x : ℂ) = ((Rk q lam w i₀ x : ℝ) : ℂ) := by
  simp only [Rk, Ak, Ck, Qk]
  push_cast
  rfl

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

/-- The quotient polynomial `D_op / (1 − qX)`. -/
def Rpoly : ℂ[X] := Rk (C (F.q : ℂ)) (fun i => C (spec F i : ℂ)) (fun i => C (wt F c i : ℂ)) (vac F c) X

theorem eval_Rpoly (u : ℂ) :
    eval u (Rpoly F c) = Rk (F.q : ℂ) (fun i => (spec F i : ℂ)) (fun i => (wt F c i : ℂ)) (vac F c) u := by
  simp only [Rpoly, Rk, Ak, Ck, Qk, eval_prod, eval_finset_sum, eval_add, eval_sub, eval_mul, eval_C, eval_X,
    eval_pow, eval_one]

/-- **The vacuum's factor splits off the opened determinant as polynomials.** -/
theorem DopPoly_eq : TrackJ2.DopPoly (Bc F) c (F.q : ℂ) = (1 - C (F.q : ℂ) * X) * Rpoly F c := by
  refine Polynomial.funext fun u => ?_
  have hv : (fun i => (spec F i : ℂ)) (vac F c) = (F.q : ℂ) + 1 := by simp [spec_vac]
  rw [TrackJ2.eval_DopPoly, dop_eq_fk, fk_eq (q := (F.q : ℂ)) (lam := fun i => (spec F i : ℂ))
    (w := fun i => (wt F c i : ℂ)) (i₀ := vac F c) hv u, eval_mul, eval_Rpoly]
  simp

include hq in
theorem lin_eq : (1 - C (F.q : ℂ) * X).comp (C (tq F)⁻¹ * X) = C (-((F.q : ℂ) * (tq F)⁻¹)) * (X - C (tq F)⁻¹) := by
  have ht : tq F ≠ 0 := by rw [tq, ofReal_ne_zero]; exact (sqrt_pos F hq).ne'
  have hq2 := tq_sq F
  refine Polynomial.funext fun u => ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [← hq2]
  field_simp
  ring

include hR hq in
/-- **The vacuum is a simple zero of the echo's denominator.** -/
theorem rootMultiplicity_vacuum : rootMultiplicity (tq F)⁻¹ (TrackJ2.Pz (Bc F) c (tq F)) = 1 := by
  have ht : tq F ≠ 0 := by rw [tq, ofReal_ne_zero]; exact (sqrt_pos F hq).ne'
  have hPz := TrackJ2.Pz_ne_zero (Bc F) c (tq F)
  have e : TrackJ2.Pz (Bc F) c (tq F) =
      C (-((F.q : ℂ) * (tq F)⁻¹)) * (X - C (tq F)⁻¹) * (Rpoly F c).comp (C (tq F)⁻¹ * X) := by
    rw [TrackJ2.Pz, tq_sq, DopPoly_eq, mul_comp, lin_eq F hq]
  rw [e] at hPz ⊢
  have hne1 : C (-((F.q : ℂ) * (tq F)⁻¹)) * (X - C (tq F)⁻¹) ≠ 0 := left_ne_zero_of_mul hPz
  rw [rootMultiplicity_mul hPz, rootMultiplicity_mul hne1, rootMultiplicity_C, rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero]
  rw [IsRoot, eval_comp, eval_mul, eval_C, eval_X, eval_Rpoly]
  have e2 : (tq F)⁻¹ * (tq F)⁻¹ = ((1 / (cellData F hR hq c).q : ℝ) : ℂ) := by
    rw [← mul_inv, ← sq, tq_sq, cd_q]
    push_cast
    rw [one_div]
  rw [e2]
  have e3 := Rk_ofReal (F.q : ℝ) (spec F) (wt F c) (vac F c) (1 / (cellData F hR hq c).q)
  rw [ofReal_natCast] at e3
  rw [e3, ofReal_eq_zero]
  exact ((cellData F hR hq c).R_vac_pos).ne'

include hR hq in
/-- **The vacuum is not a zero of the numerator**: `ord_{1/√q} Ps = 0`, so it is a simple pole of the echo. -/
theorem rootMultiplicity_vacuum_Ps : rootMultiplicity (tq F)⁻¹ (TrackJ2.Ps (Bc F) c (tq F)) = 0 :=
  rootMultiplicity_eq_zero (vacuum_pole_Ps F hR hq c)

end Family

end RH.WaveSystem.TrackK1
