import Vendor.Whole.Dec30.MeasurementFrobenius.Uncertainty
import Vendor.Whole.Dec30.OneRule.GoldenPlane
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The colour clock turns the golden qubit; what commutes with the step at 2 cannot, and the step split by colour can

Tom, 2026-12-30: "Prove the colour clock is a turn of the golden qubit and no Hecke operator"; then "should be a focus here from the thesis mechanism to the mateh we have
here on dirac". First file of the folder.

**The thesis.** Chapter 10 has two objects on two-dimensional planes. §10.2.2: the step `B₂(167)` split by the colour of the cell it lands on, cut down to the Frobenius-odd plane, makes all 2 by 2 matrices;
it is proposed as the weak force's algebra. §10.4.4: a link `U` in `U(3)` turns a plane by the angle of `det U`; the colour clock turns with it, the other way round.

**What the tree had**, used by name: the golden qubit `gZ`, `gX` of that plane (`GoldenBell.lean`), `T₄ = X T₂ X` (`HeckeGalois.lean`), `B₂(167)` on the plane (`brandt_goldenR`), the certificate that the plane is
the whole kernel of `B² + B − 1` (`RH.OneRule.certificate`).

* `link`: the turn of a link. **`link_eq_clock`**: it is the turn by the angle of `det U`. `link_mul`: links in a row add their turns; `link_colour`: pure colour, `det U = 1`, gives none.
* `XZ_eq_J`: the quarter turn is the product of the qubit's two observables. **`link_turns`**: a link turns the pair (energy `Z`, Galois swap `X`) by twice its angle. `clock_pi`: at half a round the states change sign and the
  pair has come round.
* **`quarter_turn`**: a quarter turn takes `T₂` to `T₄`; the next one takes it back (`quarter_back`).
* **`hecke_plane`**: a real matrix on the 15 cells that commutes with `B₂(167)` acts on the plane as `a + bZ`. **`no_hecke_clock`**: so if it acts there as a multiple of a turn, and not as zero, the turn is `1` or `−1`.
* **`colour_turns`**: with `G` the steps that land on a green cell, `B − 2G + G(B − G)` acts on the plane as the clock's quarter turn.

**What it teaches.** What commutes with the step at 2 reads the energy of the golden pair and cannot turn it. Split the same step by colour and it can: the algebra that colour makes on the plane, §10.2.2, holds the turn that a link makes, §10.4.4.

**Triviality check.** `clock_turns_Z` is a computation with 2 by 2 matrices, true of any such pair, and `XZ = J` is how `X` was defined (`N_eq`). The content is `hecke_plane` and `colour_turns`, which are about the 15 cells. For
whole matrices `hecke_plane` is `RH.OneRule.golden_commutant`. "Hecke operator" here means: commutes with `B₂(167)`; that the Brandt matrices commute is `Vendor/Whole/Dec30/BrandtCommute`, on class sets, not matched here
with this literal. The step and its green part make all 2 by 2 matrices of the plane, so some combination had to be the quarter turn; `colour_turns` is one, written out. It uses of the colouring only that the cells 4 and 6 are green and 7 and 8 are not; the graph has other colourings.

What is not here: a reason for the links to act on this plane at all. That is the thesis's assignment, and it is a definition here too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden

/-! ## The clock -/

/-- A complex number as the real matrix it multiplies by. On a link `U` it is taken at `det U`. -/
def ofC (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, -z.im; z.im, z.re]

/-- The turn by `θ`. -/
def clock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem ofC_mul (z w : ℂ) : ofC (z * w) = ofC z * ofC w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem ofC_one : ofC 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofC]

theorem ofC_exp (θ : ℝ) : ofC (Complex.exp (θ * Complex.I)) = clock θ := by
  simp [ofC, clock, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The turn of a colour link**: `det U` for `U` in `U(3)`, as a matrix on the plane. -/
def link (U : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℝ := ofC (U : Matrix (Fin 3) (Fin 3) ℂ).det

/-- Links in a row turn the clock one after the other. -/
theorem link_mul (U V : Matrix.unitaryGroup (Fin 3) ℂ) : link (U * V) = link U * link V := by
  rw [link, link, link, ← ofC_mul]
  congr 1
  exact Matrix.det_mul _ _

/-- **Pure colour, `det U = 1`, does not move the clock.** -/
theorem link_colour {U : Matrix.unitaryGroup (Fin 3) ℂ} (h : (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1) : link U = 1 := by
  rw [link, h, ofC_one]

theorem clock_add (s t : ℝ) : clock (s + t) = clock s * clock t := by
  rw [← ofC_exp, ← ofC_exp, ← ofC_exp, ← ofC_mul, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem clock_zero : clock 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock]

theorem clock_transpose (θ : ℝ) : (clock θ)ᵀ = clock (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock]

theorem clock_mul_neg (θ : ℝ) : clock θ * clock (-θ) = 1 := by rw [← clock_add, add_neg_cancel, clock_zero]

theorem clock_neg_mul (θ : ℝ) : clock (-θ) * clock θ = 1 := by rw [← clock_add, neg_add_cancel, clock_zero]

/-- Half a round is `−1`. -/
theorem clock_pi : clock Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock]

/-- **The turn of a link is the turn by the angle of `det U`.** -/
theorem link_eq_clock (U : Matrix.unitaryGroup (Fin 3) ℂ) : link U = clock (Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det) := by
  have h : ‖(U : Matrix (Fin 3) (Fin 3) ℂ).det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  have h2 := Complex.norm_mul_exp_arg_mul_I (U : Matrix (Fin 3) (Fin 3) ℂ).det
  rw [h, Complex.ofReal_one, one_mul] at h2
  rw [← ofC_exp, h2]; rfl

/-! ## The quarter turn is the product of the golden qubit's two observables -/

/-- The quarter turn. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem J_eq : J = gJ.map (Rat.cast) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, gJ]

private theorem s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

theorem gZ_eq : gZ = (Real.sqrt 5)⁻¹ • !![1, -2; -2, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gZ, gZc, gM]

theorem gX_eq : gX = (Real.sqrt 5)⁻¹ • !![2, 1; 1, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gX, gXc, gN]

/-- **`XZ = J`**: the Galois swap times the flip energy is the clock's quarter turn. -/
theorem XZ_eq_J : gX * gZ = J := by
  rw [gX_eq, gZ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, s5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J] <;> norm_num

theorem clock_eq (θ : ℝ) : clock θ = Real.cos θ • 1 + Real.sin θ • (gX * gZ) := by
  rw [XZ_eq_J]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock, J]

theorem clock_quarter : clock (Real.pi / 2) = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock, J]

/-- The turn of a link is `Re det U + Im det U · XZ`: at `det U = i` it is the quarter turn. -/
theorem link_eq (U : Matrix.unitaryGroup (Fin 3) ℂ) : link U =
    (U : Matrix (Fin 3) (Fin 3) ℂ).det.re • 1 + (U : Matrix (Fin 3) (Fin 3) ℂ).det.im • (gX * gZ) := by
  rw [XZ_eq_J, link]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofC, J]

/-- **The clock turns the energy into the swap at twice its angle.** -/
theorem clock_turns_Z (θ : ℝ) : clock θ * gZ * clock (-θ) = Real.cos (2 * θ) • gZ + Real.sin (2 * θ) • gX := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [gZ_eq, gX_eq, mul_smul_comm, smul_mul_assoc, smul_comm (Real.cos (2 * θ)), smul_comm (Real.sin (2 * θ)), ← smul_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith [h]

/-- And the swap into minus the energy. -/
theorem clock_turns_X (θ : ℝ) : clock θ * gX * clock (-θ) = Real.cos (2 * θ) • gX - Real.sin (2 * θ) • gZ := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [gZ_eq, gX_eq, mul_smul_comm, smul_mul_assoc, smul_comm (Real.cos (2 * θ)), smul_comm (Real.sin (2 * θ)), ← smul_sub]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith [h]

/-- **A link turns the energy towards the Galois swap by twice its angle.** -/
theorem link_turns (U : Matrix.unitaryGroup (Fin 3) ℂ) : link U * gZ * (link U)ᵀ =
    Real.cos (2 * Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det) • gZ + Real.sin (2 * Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det) • gX := by
  rw [link_eq_clock, clock_transpose, clock_turns_Z]

/-- And the Galois swap towards minus the energy. -/
theorem link_turns_X (U : Matrix.unitaryGroup (Fin 3) ℂ) : link U * gX * (link U)ᵀ =
    Real.cos (2 * Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det) • gX - Real.sin (2 * Complex.arg (U : Matrix (Fin 3) (Fin 3) ℂ).det) • gZ := by
  rw [link_eq_clock, clock_transpose, clock_turns_X]

/-! ## Read on the cells of `B₂(167)` -/

/-- The golden plane over `ℝ`. -/
def plane : Matrix (Fin 15) (Fin 2) ℝ := goldenR.map (Int.castRingHom ℝ)

/-- `B₂(167)` over `ℝ`. -/
def flipR : Matrix (Fin 15) (Fin 15) ℝ := brandt167.map (Int.castRingHom ℝ)

/-- The step at 2 acts on the plane by the golden block. -/
theorem flip_plane : flipR * plane = plane * gAr := by
  rw [flipR, plane, gAr, ← Matrix.map_mul, ← Matrix.map_mul, brandt_goldenR]

/-- The plane is two-dimensional: nothing on it is lost. -/
theorem plane_inj {k : Type*} {P Q : Matrix (Fin 2) k ℝ} (h : plane * P = plane * Q) : P = Q := by
  have row : ∀ (P : Matrix (Fin 2) k ℝ) (j : k), (plane * P) 4 j = P 0 j ∧ (plane * P) 7 j = P 1 j := by
    intro P j
    constructor <;> simp [plane, goldenR, gold1, gold2, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  fin_cases i
  · exact (row P j).1.symm.trans ((congrFun (congrFun h 4) j).trans (row Q j).1)
  · exact (row P j).2.symm.trans ((congrFun (congrFun h 7) j).trans (row Q j).2)

/-- The golden block is the qubit's energy: `A = (√5 Z − 1)/2`. -/
theorem gAr_eq_Z : gAr = (1 / 2 : ℝ) • (Real.sqrt 5 • gZ - 1) := by
  have hs : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [gZ_eq, smul_smul, hs, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gAr, goldBlock]
  norm_num

theorem gAr_lit : gAr = !![0, -1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gAr, goldBlock]

/-- **A quarter turn of the clock takes `T₂` to `T₄`.** -/
theorem quarter_turn : clock (Real.pi / 2) * gAr * clock (-(Real.pi / 2)) = (heckePowM 2 goldBlock 2).map (Int.castRingHom ℝ) := by
  have h : clock (Real.pi / 2) * gAr * clock (-(Real.pi / 2)) = -1 - gAr := by
    rw [gAr_lit]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [clock, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, T4_golden, gAr_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goldBlock]

/-- And `T₄` back to `T₂`. -/
theorem quarter_back : clock (Real.pi / 2) * (heckePowM 2 goldBlock 2).map (Int.castRingHom ℝ) * clock (-(Real.pi / 2)) = gAr := by
  have h : (heckePowM 2 goldBlock 2).map (Int.castRingHom ℝ) = !![-1, 1; 1, 0] := by
    rw [T4_golden]; ext i j; fin_cases i <;> fin_cases j <;> simp [goldBlock]
  rw [h, gAr_lit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## What commutes with the step at 2 -/

/-- **What commutes with the step at 2 commutes with the energy on the plane.** For any real matrix `T` on the 15 cells that acts on the plane by `C`. -/
theorem commutes_on_plane {T : Matrix (Fin 15) (Fin 15) ℝ} {C : Matrix (Fin 2) (Fin 2) ℝ} (hT : T * flipR = flipR * T)
    (hC : T * plane = plane * C) : C * gZ = gZ * C := by
  have h1 : C * gAr = gAr * C := by
    apply plane_inj
    calc plane * (C * gAr) = T * flipR * plane := by rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← flip_plane, Matrix.mul_assoc]
      _ = plane * (gAr * C) := by rw [hT, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, flip_plane, Matrix.mul_assoc]
  rw [gAr_eq_Z] at h1
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul] at h1
  have h2 := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
  exact smul_right_injective _ (by positivity : Real.sqrt 5 ≠ 0) (sub_left_injective h2)

/-- **It keeps the plane.** -/
theorem keeps_plane {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) : ∃ C : Matrix (Fin 2) (Fin 2) ℝ, T * plane = plane * C := by
  let P : Matrix (Fin 15) (Fin 15) ℝ := RH.OneRule.goldPoly.map (Int.castRingHom ℝ)
  let K : Matrix (Fin 15) (Fin 15) ℝ := RH.OneRule.goldCert.map (Int.castRingHom ℝ)
  let S : Matrix (Fin 2) (Fin 15) ℝ := Matrix.of fun i j => if i = 0 then (if j = 4 then 1 else 0) else (if j = 7 then 1 else 0)
  have hP : P = flipR * flipR + flipR - 1 := by
    simp only [P, flipR, RH.OneRule.goldPoly]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hTP : T * P = P * T := by
    rw [hP]; simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
    rw [← Matrix.mul_assoc, hT, Matrix.mul_assoc, hT, ← Matrix.mul_assoc]
  have h0 : P * plane = 0 := by
    have : RH.OneRule.goldPoly * goldenR = 0 := by decide +kernel
    simp only [P, plane]; rw [← Matrix.map_mul, this]; ext i j; simp
  have hK : K * P = (88 : ℝ) • (1 - plane * S) := by
    have hS : plane * S = RH.OneRule.goldProj.map (Int.castRingHom ℝ) := by
      ext i j
      simp only [plane, S, goldenR, RH.OneRule.goldProj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp_all
    simp only [K, P]; rw [← Matrix.map_mul, RH.OneRule.certificate, hS]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, map_mul, map_sub, apply_ite (Int.castRingHom ℝ), map_one, map_zero]
    norm_num
  refine ⟨S * (T * plane), ?_⟩
  have h1 : K * (P * (T * plane)) = 0 := by rw [← Matrix.mul_assoc P, ← hTP, Matrix.mul_assoc T, h0, Matrix.mul_zero, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, hK, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc plane] at h1
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))

/-- **What commutes with the step at 2 is `a + bZ` on the golden plane.** Over the whole numbers it is `RH.OneRule.golden_commutant`. -/
theorem hecke_plane {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) : ∃ a b : ℝ, T * plane = plane * (a • 1 + b • gZ) := by
  obtain ⟨C, hC⟩ := keeps_plane hT
  have h := commutes_on_plane hT hC
  have h5 : (Real.sqrt 5)⁻¹ ≠ 0 := by positivity
  have hs : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [gZ_eq, mul_smul_comm, smul_mul_assoc] at h
  have h1 := smul_right_injective _ h5 h
  have e0 := congrFun (congrFun h1 0) 0
  have e1 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  refine ⟨C 0 0 + C 0 1 / 2, -(C 0 1 / 2) * Real.sqrt 5, ?_⟩
  rw [hC]; congr 1
  rw [gZ_eq, smul_smul, mul_assoc, hs, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem clock_comm_iff (θ : ℝ) : clock θ * gZ = gZ * clock θ ↔ Real.sin θ = 0 := by
  have h5 : (Real.sqrt 5)⁻¹ ≠ 0 := by positivity
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [clock, gZ_eq, Matrix.mul_apply, Fin.sum_univ_two] at h0
    have : (Real.sqrt 5)⁻¹ * (4 * Real.sin θ) = 0 := by linear_combination h0
    simpa [h5] using this
  · intro h
    rw [clock_eq, h, zero_smul, add_zero, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- **No Hecke operator turns the clock.** If a real matrix on the cells commutes with the step at 2 and acts on the golden plane as a
turn of the clock, up to a factor, then the factor is zero or the turn is `1` or `−1`. -/
theorem no_hecke_clock {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) {c θ : ℝ}
    (h : T * plane = plane * (c • clock θ)) : c = 0 ∨ clock θ = 1 ∨ clock θ = -1 := by
  rcases eq_or_ne c 0 with hc | hc
  · exact Or.inl hc
  right
  have h1 := commutes_on_plane hT h
  rw [smul_mul_assoc, mul_smul_comm] at h1
  have hs := (clock_comm_iff θ).1 (smul_right_injective _ hc h1)
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h2 | h2
  · left; rw [clock_eq, hs, h2]; simp
  · right; rw [clock_eq, hs, h2]; simp

/-! ## The step split by colour -/

/-- The steps of `B₂(167)` that land on a green cell. Green is the thesis's second colour, the cells 1, 4, 6, 9, 11, 13 (Appendix E). -/
def green : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if j ∈ ({1, 4, 6, 9, 11, 13} : Finset (Fin 15)) then brandt167 i j else 0

/-- No step joins two green cells: it is a colour. -/
theorem green_proper (i j : Fin 15) (h : i ∈ ({1, 4, 6, 9, 11, 13} : Finset (Fin 15))) : green i j = 0 := by
  have e : (Matrix.of fun i j => if i ∈ ({1, 4, 6, 9, 11, 13} : Finset (Fin 15)) then green i j else 0 : Matrix (Fin 15) (Fin 15) ℤ) = 0 := by decide +kernel
  have h1 := congrFun (congrFun e i) j
  simpa only [Matrix.of_apply, if_pos h, Matrix.zero_apply] using h1

/-- **Split by colour, the step at 2 turns the clock**: on the golden plane `B − 2G + G(B − G)` is the quarter turn. -/
theorem colour_turns : (brandt167 - 2 • green + green * (brandt167 - green)) * goldenR = goldenR * !![0, -1; 1, 0] := by
  decide +kernel

/-- The green steps do not commute with the step at 2. -/
theorem green_not_hecke : green * brandt167 ≠ brandt167 * green := by decide +kernel

end RH.ThesisDirac
