import Definitions.Def_RH_Lattice_BrandtGolden
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec30.OneRule.Rule

/-!
# At 167, every operator that commutes with the step at 2 is `m + nφ` on the golden plane

Tom, 2026-12-30: "I think its it", to: on the golden plane at 167, `φ` builds every trace. Proved here, in place, from the
tree's data: `B₂(167)` (`RH.Connect.BrandtGolden.brandt167`), the golden vectors `gold1 = e₄ − e₆`, `gold2 = e₇ − e₈`, and
`B₃(167)` (`RH.Thesis.Framework.Brandt.B3_167`, Sage's `BrandtModule(167).hecke_matrix(3)`).

The tree has: `brandt_on_golden` (`B g₁ = −g₂`, `B g₂ = −g₁ − g₂`), `brandt_golden_poly_gold1` (`(B² + B − 1) g₁ = 0`),
`frob_minus_space` (the plane is the odd part of the Frobenius swap), `golden_in_AL_plus`. What it lacked is that the plane
is the whole kernel of `B² + B − 1`, so that everything commuting with `B` keeps it.

* **`certificate`**: `C (B² + B − 1) = 88 (1 − P)` for one whole matrix `C`, with `P w = w₄ g₁ + w₇ g₂`. Computed outside
  Lean by Gaussian elimination over `ℚ`; checked here by the kernel.
* **`kernel`**: so `(B² + B − 1) w = 0` exactly when `w = w₄ g₁ + w₇ g₂`: the golden plane is the whole kernel.
* **`golden_commutant`**: every whole matrix `T` with `TB = BT` acts on the plane as `m + nB`, `m, n` whole numbers.
* **`golden_traces`**: so on the two eigenvectors of `B`, with eigenvalues `−φ` and `φ⁻¹`, `T` has the eigenvalues `a + bφ` and
  `a + b(1 − φ)` for whole numbers `a`, `b`: every trace is in `ℤ[φ]`, and the swap `φ ↦ 1 − φ` exchanges the two waves.
* **`two_and_three`**: `B₂` itself is `a + bφ` with `(a, b) = (0, −1)`; `B₃(167)` commutes with `B₂` and has `(a, b) = (−1, 1)`:
  `a₃ = φ − 1 = φ⁻¹` on the wave where `a₂ = −φ`.

**What it teaches.** On this plane the step at 2 decides every other step: commuting with it forces `m + nφ`. `φ` is not a
property of number theory at large; it is the field of this one pair of waves, and the 12 other cusp dimensions at 167 have
their own field.

**Triviality check.** `golden_commutant` is linear algebra once `kernel` holds; `kernel` is a finite computation. Not proved
here: that the Brandt matrix `B_p(167)` commutes with `B₂(167)` for every prime `p` (the Hecke algebra is commutative,
Eichler); for `p = 3` it is checked (`two_and_three`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneRule

open Matrix RH.Connect.BrandtGolden

/-- `B² + B − 1` at 167. -/
def goldPoly : Matrix (Fin 15) (Fin 15) ℤ := brandt167 * brandt167 + brandt167 - 1

/-- `P w = w₄ g₁ + w₇ g₂`. -/
def goldProj : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => (if j = 4 then gold1 i else 0) + (if j = 7 then gold2 i else 0)

/-- The certificate, from Gaussian elimination over `ℚ`. -/
def goldCert : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-44, 66, 12, 76, -14, -44, 0, -40, 0, -42, -30, -18, 24, 0, 62;
    33, -33, -21, -12, 19, 0, 0, -7, 0, 24, 3, 15, -9, 11, -15;
    6, -21, 6, 18, -13, -10, 0, 0, 0, -11, 27, 13, 0, 12, -19;
    38, -12, 18, -108, -4, 76, 0, 74, 0, 26, 12, -16, -18, -34, -44;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -22, 0, -10, 76, 8, -44, 0, -18, 0, 2, -8, 4, 2, -22, 40;
    -7, 19, -13, -4, -9, 8, 0, 9, 0, -12, 55, 3, -1, 19, -51;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -20, -7, 0, 74, 9, -18, 0, -74, 0, -15, -63, 11, 18, 70, 31;
    -21, 24, -11, 26, -12, 2, 0, -15, 0, -57, -4, 22, 31, -9, 32;
    -15, 3, 27, 12, 55, -8, 0, -63, 0, -4, -57, -13, 7, 3, 61;
    -27, 45, 39, -48, 9, 12, 0, 33, 0, 66, -39, -31, -33, -21, 3;
    12, -9, 0, -18, -1, 2, 0, 18, 0, 31, 7, -11, -2, 2, -23;
    0, 11, 12, -34, 19, -22, 0, 70, 0, -9, 3, -7, 2, -66, 29;
    31, -15, -19, -44, -51, 40, 0, 31, 0, 32, 61, 1, -23, 29, -65]

/-- **The certificate**: `C (B² + B − 1) = 88 (1 − P)`. -/
theorem certificate : goldCert * goldPoly = (88 : ℤ) • (1 - goldProj) := by decide +kernel

theorem goldPoly_gold1 : goldPoly *ᵥ gold1 = 0 := by decide +kernel

theorem goldPoly_gold2 : goldPoly *ᵥ gold2 = 0 := by decide +kernel

theorem brandt_gold1 : brandt167 *ᵥ gold1 = -gold2 := by decide +kernel

theorem brandt_gold2 : brandt167 *ᵥ gold2 = -gold1 - gold2 := by decide +kernel

theorem goldProj_mulVec (w : Fin 15 → ℤ) : goldProj *ᵥ w = w 4 • gold1 + w 7 • gold2 := by
  ext i
  simp only [goldProj, mulVec, dotProduct, of_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The golden plane is the whole kernel of `B² + B − 1`.** -/
theorem kernel {w : Fin 15 → ℤ} (h : goldPoly *ᵥ w = 0) : w = w 4 • gold1 + w 7 • gold2 := by
  have h1 : goldCert *ᵥ (goldPoly *ᵥ w) = 0 := by rw [h, mulVec_zero]
  rw [mulVec_mulVec, certificate, smul_mulVec, sub_mulVec, one_mulVec, goldProj_mulVec] at h1
  have h2 : w - (w 4 • gold1 + w 7 • gold2) = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
  exact sub_eq_zero.1 h2

/-- **Everything that commutes with the step at 2 is `m + nB` on the golden plane.** -/
theorem golden_commutant (T : Matrix (Fin 15) (Fin 15) ℤ) (hT : T * brandt167 = brandt167 * T) :
    ∃ m n : ℤ, T *ᵥ gold1 = m • gold1 + n • (brandt167 *ᵥ gold1) ∧ T *ᵥ gold2 = m • gold2 + n • (brandt167 *ᵥ gold2) := by
  -- `T` commutes with `B² + B − 1`
  have hM : T * goldPoly = goldPoly * T := by
    simp only [goldPoly, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul]
    rw [← mul_assoc, hT, mul_assoc, hT, ← mul_assoc]
  -- so it keeps the kernel
  have k1 : goldPoly *ᵥ (T *ᵥ gold1) = 0 := by rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, goldPoly_gold1, mulVec_zero]
  have k2 : goldPoly *ᵥ (T *ᵥ gold2) = 0 := by rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, goldPoly_gold2, mulVec_zero]
  set a := (T *ᵥ gold1) 4
  set c := (T *ᵥ gold1) 7
  have e1 : T *ᵥ gold1 = a • gold1 + c • gold2 := kernel k1
  -- commuting with `B` on `g₁` fixes `T g₂`
  have e2 : T *ᵥ gold2 = c • gold1 + (a + c) • gold2 := by
    have h := congrArg (· *ᵥ gold1) hT
    rw [← mulVec_mulVec, ← mulVec_mulVec, brandt_gold1, e1, mulVec_neg, mulVec_add, mulVec_smul, mulVec_smul,
      brandt_gold1, brandt_gold2] at h
    have h' : T *ᵥ gold2 = -(a • -gold2 + c • (-gold1 - gold2)) := by rw [← h, neg_neg]
    rw [h']
    ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  refine ⟨a, -c, ?_, ?_⟩
  · rw [e1, brandt_gold1]; ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [e2, brandt_gold2]; ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- A whole vector read in `ℝ`. -/
abbrev toR (v : Fin 15 → ℤ) : Fin 15 → ℝ := fun i => (v i : ℝ)

/-- A whole matrix read in `ℝ`. -/
abbrev matR (A : Matrix (Fin 15) (Fin 15) ℤ) : Matrix (Fin 15) (Fin 15) ℝ := A.map (Int.cast : ℤ → ℝ)

theorem matR_mulVec (A : Matrix (Fin 15) (Fin 15) ℤ) (v : Fin 15 → ℤ) : matR A *ᵥ toR v = toR (A *ᵥ v) := by
  ext i
  show ∑ j, (A i j : ℝ) * (v j : ℝ) = ((∑ j, A i j * v j : ℤ) : ℝ)
  push_cast; rfl

/-- The eigenvector `g₁ − λ g₂` of `B` for a root `λ` of `λ² + λ − 1`. -/
def wave (lam : ℝ) : Fin 15 → ℝ := toR gold1 - lam • toR gold2

theorem brandt_wave {lam : ℝ} (h : lam ^ 2 + lam - 1 = 0) : matR brandt167 *ᵥ wave lam = lam • wave lam := by
  rw [wave, mulVec_sub, mulVec_smul, matR_mulVec, matR_mulVec, brandt_gold1, brandt_gold2]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, toR, Int.cast_neg, Int.cast_sub]
  linear_combination (gold2 i : ℝ) * h

/-- **Every trace is in `ℤ[φ]`.** For every whole matrix `T` that commutes with `B₂(167)` there are whole numbers `a`, `b` with
`T` acting by `a + bφ` on the wave where `B₂` is `−φ`, and by `a + b(1 − φ)` on the wave where `B₂` is `φ⁻¹ = φ − 1`. -/
theorem golden_traces (T : Matrix (Fin 15) (Fin 15) ℤ) (hT : T * brandt167 = brandt167 * T) :
    ∃ a b : ℤ, matR T *ᵥ wave (-Real.goldenRatio) = ((a : ℝ) + b * Real.goldenRatio) • wave (-Real.goldenRatio) ∧
      matR T *ᵥ wave (Real.goldenRatio - 1) = ((a : ℝ) + b * (1 - Real.goldenRatio)) • wave (Real.goldenRatio - 1) := by
  obtain ⟨m, n, h1, h2⟩ := golden_commutant T hT
  have act : ∀ lam : ℝ, lam ^ 2 + lam - 1 = 0 → matR T *ᵥ wave lam = ((m : ℝ) + n * lam) • wave lam := by
    intro lam hl
    have hb := brandt_wave hl
    have e : matR T *ᵥ wave lam = (m : ℝ) • wave lam + (n : ℝ) • (matR brandt167 *ᵥ wave lam) := by
      rw [wave, mulVec_sub, mulVec_smul, matR_mulVec, matR_mulVec, h1, h2, mulVec_sub, mulVec_smul, matR_mulVec, matR_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, toR, Int.cast_add, Int.cast_mul]
      ring
    rw [e, hb, smul_smul, ← add_smul]
  have p1 : (-Real.goldenRatio) ^ 2 + -Real.goldenRatio - 1 = 0 := by nlinarith [phi_sq]
  have p2 : (Real.goldenRatio - 1) ^ 2 + (Real.goldenRatio - 1) - 1 = 0 := by nlinarith [phi_sq]
  refine ⟨m, -n, ?_, ?_⟩
  · rw [act _ p1]; congr 1; push_cast; ring
  · rw [act _ p2]; congr 1; push_cast; ring

/-- **The steps at 2 and 3.** `B₂` acts on the plane with `(m, n) = (0, 1)`, so `a₂ = −φ`; `B₃(167)` commutes with `B₂` and acts as
`−1 − B₂`, so `a₃ = −1 + φ = φ⁻¹` on the same wave. -/
theorem two_and_three :
    RH.Thesis.Framework.Brandt.B3_167 * brandt167 = brandt167 * RH.Thesis.Framework.Brandt.B3_167 ∧
      RH.Thesis.Framework.Brandt.B3_167 *ᵥ gold1 = (-1 : ℤ) • gold1 + (-1 : ℤ) • (brandt167 *ᵥ gold1) ∧
      RH.Thesis.Framework.Brandt.B3_167 *ᵥ gold2 = (-1 : ℤ) • gold2 + (-1 : ℤ) • (brandt167 *ᵥ gold2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end RH.OneRule
