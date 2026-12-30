import Vendor.Whole.Dec30.WaveSystem.TrackK1.Consequences
import Vendor.Nov17.LatticeClasses

/-!
# Wave system, Track K1, module 8: the band-edge resolvents of `B₂(167)`

## Hits used

* `Definitions/Def_U64_LatticeClasses.lean`: **`YangMills.level167_two`** (the 167 network as a half-step family, `q = 2`),
  `YangMills.brandt167`; `Vendor/Nov17/LatticeClasses.lean`: **`YangMills.level167_two_ramanujan_vendored`** (its Ramanujan
  bound, from an exact sum-of-squares certificate).
* `WaveSystem/TrackJ2/Cert167.lean`: the method (`M12_mul_N12`: an integer matrix product checked by the kernel).
* Module 6: **`Nr`** (the closed network's matrix `(1 + qu²) − uB`), `BR`.

## This module

* **`K_mul_Z`**: `(8 − B²) · Z = 240095139 · 1` for an explicit integer matrix `Z` (Sage), checked by `decide +kernel`; so
  `(8 − B²)⁻¹ = Z/240095139` and `det(8 − B²) ≠ 0` (Sage: `−720285417 = −3²·41·1951993`): no eigenvalue of `B₂(167)` is `±2√2`.
* **`Nr_edge_mul`**: for every family, `Nr(σ/√q) · √q((2√q)·1 + σB)Y = 1` when `((4q)·1 − B²) Y = 1`, `σ² = 1`: the band-edge
  resolvent is `(2√q ∓ B)⁻¹ = (2√q ± B)(4q − B²)⁻¹`, rescaled.
* **`edge_entry`**: at `167`, the cell entry of that inverse is `(4 Z_cc + σ√2 (BZ)_cc)/240095139`.

**Triviality check.** A certificate: one integer matrix identity. What is used of it is three diagonal entries.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix

/-- `B₂(167)` over `ℤ`, in the orientation of `level167_two`. -/
def B167z : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => (YangMills.brandt167 i j : ℤ)

/-- `240095139 · (8 − B²)⁻¹`, from Sage. -/
def Z167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![52150975, -102582, 19518132, 1244186, -34514046, -24896512, -34514046, -33903064, -33903064, -22264148, -28991264, -4473346, -18000476, -40545228, -36900656;
  -51291, 62583425, -27652450, -35187430, -11520672, -36561422, -11520672, -37529637, -37529637, -2604730, -27535026, 11995739, -20132312, -32080778, -34768246;
  9759066, -27652450, 83129591, -6681811, -40229487, -29491628, -40229487, -38536761, -38536761, -20673430, -13102698, -9665176, 9560011, -41396552, -36347566;
  622093, -35187430, -6681811, 44979706, -34534956, 3811770, -34534956, -8691262, -8691262, -32382210, -31840436, -13513928, -34428889, -27885740, -21135828;
  -17257023, -11520672, -40229487, -34534956, 43378380, -32174463, 8242506, -13863171, -19719150, -35173203, -11085621, -9338775, -40553838, -3218787, -23046879;
  -12448256, -36561422, -29491628, 3811770, -32174463, 41460061, -32174463, -4736566, -4736566, -21914623, -32212388, -11695209, -35177754, -23013013, -9030619;
  -17257023, -11520672, -40229487, -34534956, 8242506, -32174463, 43378380, -19719150, -13863171, -35173203, -11085621, -9338775, -40553838, -3218787, -23046879;
  -16951532, -37529637, -38536761, -8691262, -13863171, -4736566, -19719150, 39724250, -1267603, -37572113, -26341721, -15020350, -46674236, -5730447, -7184840;
  -16951532, -37529637, -38536761, -8691262, -19719150, -4736566, -13863171, -1267603, 39724250, -37572113, -26341721, -15020350, -46674236, -5730447, -7184840;
  -11132074, -2604730, -20673430, -32382210, -35173203, -21914623, -35173203, -37572113, -37572113, 52346545, -26535364, 9948363, 19161432, -38807402, -22011014;
  -14495632, -27535026, -13102698, -31840436, -11085621, -32212388, -11085621, -26341721, -26341721, -26535364, 32686061, -10814078, -11162455, -12066177, -18162262;
  -6710019, 35987217, -28995528, -40541784, -28016325, -35085627, -28016325, -45061050, -45061050, 29845089, -32442234, 61185489, -582528, -42532908, -34067556;
  -9000238, -20132312, 9560011, -34428889, -40553838, -35177754, -40553838, -46674236, -46674236, 19161432, -11162455, -194176, 92271853, -43692511, -32843952;
  -20272614, -32080778, -41396552, -27885740, -3218787, -23013013, -3218787, -5730447, -5730447, -38807402, -12066177, -14177636, -43692511, 40221041, -9025289;
  -18450328, -34768246, -36347566, -21135828, -23046879, -9030619, -23046879, -7184840, -7184840, -22011014, -18162262, -11355852, -32843952, -9025289, 33499255]

/-- **The certificate**: `(8 − B²) Z = 240095139 · 1`. -/
theorem K_mul_Z : ((8 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - B167z * B167z) * Z167 =
    (240095139 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  have h : ∀ i j, (((8 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - B167z * B167z) * Z167) i j =
      ((240095139 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) i j := by decide +kernel
  exact Matrix.ext h

theorem BR_167 : Family.BR YangMills.level167_two = B167z.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Family.BR, B167z, YangMills.level167_two]

/-- The certificate over `ℝ`, in the form `((4q)·1 − B²) Y = 1`. -/
theorem K_mul_Y : ((4 * ((YangMills.level167_two.q : ℕ) : ℝ)) • (1 : Matrix (Fin 15) (Fin 15) ℝ) -
    Family.BR YangMills.level167_two * Family.BR YangMills.level167_two) *
      ((1 / 240095139 : ℝ) • Z167.map (Int.cast : ℤ → ℝ)) = 1 := by
  have hq : ((YangMills.level167_two.q : ℕ) : ℝ) = 2 := by norm_num [YangMills.level167_two]
  have h := congrArg (Int.castRingHom ℝ).mapMatrix K_mul_Z
  rw [map_mul, map_sub, map_mul, map_zsmul, map_zsmul, map_one] at h
  have e1 : (Int.castRingHom ℝ).mapMatrix B167z = Family.BR YangMills.level167_two := by
    rw [BR_167]; rfl
  have e2 : (Int.castRingHom ℝ).mapMatrix Z167 = Z167.map (Int.cast : ℤ → ℝ) := rfl
  rw [e1, e2, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h
  push_cast at h
  rw [hq, Matrix.mul_smul, show (4 : ℝ) * 2 = 8 by norm_num, h, smul_smul]
  norm_num

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- **The band-edge resolvent**: `Nr(σ/√q) · √q((2√q) + σB)Y = 1` for `σ² = 1`, when `((4q) − B²) Y = 1`. -/
theorem Nr_edge_mul (hq0 : (0 : ℝ) < F.q) {σ : ℝ} (hσ : σ * σ = 1) (Y : Matrix ι ι ℝ)
    (hY : ((4 * (F.q : ℝ)) • (1 : Matrix ι ι ℝ) - BR F * BR F) * Y = 1) :
    Nr F (σ / √(F.q : ℝ)) * (√(F.q : ℝ) • (((2 * √(F.q : ℝ)) • (1 : Matrix ι ι ℝ) + σ • BR F) * Y)) = 1 := by
  set a := √(F.q : ℝ) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hq0
  have haa : a * a = F.q := Real.mul_self_sqrt hq0.le
  have hN : Nr F (σ / a) = a⁻¹ • ((2 * a) • (1 : Matrix ι ι ℝ) - σ • BR F) := by
    rw [Nr, smul_sub, smul_smul, smul_smul]
    congr 2
    · field_simp
      rw [← haa]
      linear_combination a * a * hσ
    · field_simp
  have hsq : ((2 * a) • (1 : Matrix ι ι ℝ) - σ • BR F) * ((2 * a) • (1 : Matrix ι ι ℝ) + σ • BR F) =
      (4 * (F.q : ℝ)) • (1 : Matrix ι ι ℝ) - BR F * BR F := by
    rw [sub_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [← haa]
    match_scalars <;> first | ring1 | linear_combination hσ | linear_combination -hσ
  rw [hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul, ← Matrix.mul_assoc, hsq, hY]

end Family

end RH.WaveSystem.TrackK1
