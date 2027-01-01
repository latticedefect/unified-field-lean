import Mathlib
import Vendor.Whole.Nov07.Gross23
import Vendor.Nov01.E8Arithmetic
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ThesisCh4.GoldenCore

/-!
# Thesis chapter 4 (September text): the cascade 23, 67, 107, 167 against the lepton levels 197, 263, 349

From `docs/thesis_ch4_substrate_september_2026-09-25.md`, on the tree's level certificates `RH.FillM8.c23 … c263` and
`RH.ThesisCh4.c349`:

* **§4.1.3b, rung walk counts (item 8).** `σ_k = tr B₂(p)^k` for `k = 1, 2, 3` are `(2, 12, 23)`, `(1, 23, 13)`, `(1, 33, 13)` and
  `(4, 50, 34)` at 23, 67, 107 and 167 (`rung_walks`); `det B₂(23) = −3` (`det_23`; `det B₂(167) = −27` is `det_B`).
* **§4.1.3b, the golden factor on the cascade (item 5).** At each of 23, 67, 107, 167 the constants are the eigenvalue `3`
  and `B² + B − I` has an integer null vector (`cascade_golden`), so `T² + T − 1` divides the characteristic polynomial.
* **§4.1.3b, no golden sector at the lepton levels (item 9).** At 197, 263, 349 the matrix `B² + B − I` has an integer
  left inverse up to `319`, `142351`, `120076` (`lepton_cert_*`); hence neither `φ⁻¹` nor `−φ` is an eigenvalue there
  (`lepton_no_golden`), by one level-free lemma (`no_golden_of_cert`).
* **The seam, Fricke fixed points as class numbers (items 17, 104).** The Fricke permutation fixes `3, 2, 6, 11, 5, 13, 7`
  cells at the seven levels (`fricke_fixed`), and this is `H(4p)/2` at every one of them, with `H` the tree's Hurwitz class
  number `RH.Gross23.hurwitz12 / 12` (`fricke_fixed_hurwitz`); `h(−167) = 11` (`class_167`).
* **The φ algebra of the golden sector (items 44, 122, 135, 137).** For any `M` with `M² + M = 1` in any ring,
  `(3 − M)² + (4 + M)² = 27` and `(3 − M)² + (8 + M)² = 75 + 8M` (`norm_sum_27`, `norm_sum_ward`); on the golden block
  `T₂ + T₃ = −1` and `T₂T₃ = −1` (`golden_T2_T3`); the Fibonacci hopping is `−M_g` (`fibonacci_hopping`).
* **§4.1.9, the folded Coxeter factors (item 132).** `q₊q₋ = Φ₃₀` over `ℝ` with `q₊ = x⁴ − φ⁻¹(x³ + x² + x) + 1`,
  `q₋ = x⁴ + φ(x³ + x² + x) + 1` (`folded_coxeter`), Mathlib's `cyclotomic 30` through the tree's
  `cyclotomic_thirty_vendored`.
* **§4.2, the deformed tetrahedron (item 52).** `det((t² − t + 1)I + tJ) = (1 + t³)²`, and at `t = −1` the Gram matrix has
  the null vector `𝟏` and the doublet `3` (`tetra_det`, `tetra_flat`).
* **§4.3, (3, 4, 5) (item 68).** The only right triangle with integer sides whose doubled area equals its perimeter
  (`three_four_five`).
* **§4.3.7 and §4.5, small exact counts (items 69, 70, 72, 73, 142).** `x² − x − 1` has no root mod 2, 3, 7, 13, a double root
  mod 5 and a root mod 11 (`inert_primes`); the H₄ exponents under `m ↦ 7m mod 30` (`h4_exponents`); the convergents of
  `log₂ 167` with denominators `1, 2, 3, 5, 8, 13` (`log2_167_convergents`).
-/

namespace RH.ThesisCh4.Cascade

open Matrix Polynomial RH.FillM8

/-- The certificate's Brandt matrix as a `Matrix`. -/
def Bm {n : ℕ} (c : BrandtCert n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of c.B

/-! ## 1. Rung walk counts (item 8) -/

/-- **`σ_k = tr B^k`, `k = 1, 2, 3`, on the cascade.** `(2, 12, 23)`, `(1, 23, 13)`, `(1, 33, 13)`, `(4, 50, 34)` at 23, 67, 107,
167: the closed walks of length one, two and three on each isogeny graph. -/
theorem rung_walks :
    ((Bm c23).trace, (Bm c23 ^ 2).trace, (Bm c23 ^ 3).trace) = (2, 12, 23) ∧
    ((Bm c67).trace, (Bm c67 ^ 2).trace, (Bm c67 ^ 3).trace) = (1, 23, 13) ∧
    ((Bm c107).trace, (Bm c107 ^ 2).trace, (Bm c107 ^ 3).trace) = (1, 33, 13) ∧
    ((Bm c167).trace, (Bm c167 ^ 2).trace, (Bm c167 ^ 3).trace) = (4, 50, 34) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `det B₂(23) = −3`, the first entry of the chapter's determinant row `−3, −6, −24, −27`. -/
theorem det_23 : (Bm c23).det = -3 := by
  rw [Matrix.det_fin_three]; decide

/-! ## 2. The golden factor on the cascade (item 5) -/

def w23 : Fin 3 → ℤ := ![3, -2, 0]
def w67 : Fin 6 → ℤ := ![-8, 6, 0, -1, -1, 0]
def w107 : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
def w167 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]

/-- **The golden factor at every cascade level.** At 23, 67, 107, 167 the constants carry the eigenvalue `3` (degree three,
the photon) and `B² + B − I` kills a nonzero integer vector, so the two eigenvalues `φ⁻¹, −φ` of `T² + T − 1` are present:
the cascade is the run of levels that carries the golden pair. -/
theorem cascade_golden :
    (Bm c23 *ᵥ (fun _ => 1) = fun _ => 3) ∧ (Bm c23 * Bm c23 + Bm c23 - 1) *ᵥ w23 = 0 ∧ w23 ≠ 0 ∧
    (Bm c67 *ᵥ (fun _ => 1) = fun _ => 3) ∧ (Bm c67 * Bm c67 + Bm c67 - 1) *ᵥ w67 = 0 ∧ w67 ≠ 0 ∧
    (Bm c107 *ᵥ (fun _ => 1) = fun _ => 3) ∧ (Bm c107 * Bm c107 + Bm c107 - 1) *ᵥ w107 = 0 ∧ w107 ≠ 0 ∧
    (Bm c167 *ᵥ (fun _ => 1) = fun _ => 3) ∧ (Bm c167 * Bm c167 + Bm c167 - 1) *ᵥ w167 = 0 ∧ w167 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 3. No golden sector at the lepton levels (item 9) -/

/-- **Level-free.** If `N(B² + B − I) = d·I` over `ℤ` with `d ≠ 0`, then no root `t` of `t² + t − 1` is an eigenvalue of
`B` over `ℝ`. -/
theorem no_golden_of_cert {n : ℕ} (B N : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h : N * (B * B + B - 1) = d • (1 : Matrix (Fin n) (Fin n) ℤ)) (t : ℝ) (ht : t ^ 2 + t - 1 = 0)
    (v : Fin n → ℝ) (hv : (Int.castRingHom ℝ).mapMatrix B *ᵥ v = t • v) : v = 0 := by
  set f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix with hf
  have hA : (f B * f B + f B - 1) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, Matrix.one_mulVec,
      smul_smul]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination (v i) * ht
  have hN : f N * (f B * f B + f B - 1) = (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have := congrArg f h
    rw [map_mul, map_sub, map_add, map_mul, map_one, map_zsmul, map_one] at this
    rw [this, ← Int.cast_smul_eq_zsmul ℝ]
  have h0 : ((d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = 0 := by
    rw [← hN, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hd)

/-- The integer left inverse of `B² + B − I` at 197, up to `319`. -/
def N197 : Matrix (Fin 17) (Fin 17) ℤ := !![602, 255, 684, -108, -438, -537, -306, 783, -570, 189, -42, -42, 189, -570, 783, -306, -537; 85, 222, -20, -64, 24, -141, -75, 145, -196, 112, 46, 46, 112, -196, 145, -75, -141; 228, -20, 134, 46, -97, -108, 24, 145, -218, 79, -53, -53, 79, -218, 145, 24, -108; -36, -64, 46, 211, 200, 101, 13, -174, 68, -130, -42, -42, -130, 68, -174, 13, 101; -146, 24, -97, 200, 244, 2, 35, -174, 134, -31, -64, -64, -31, 134, -174, 35, 2; -179, -141, -108, 101, 2, 387, -86, -174, 90, -97, 57, -262, -97, 409, -174, 233, 68; -102, -75, 24, 13, 35, -86, 409, -174, 299, -262, -119, 200, 57, -20, -174, -229, 233; 261, 145, 145, -174, -174, -174, -174, 464, -174, 145, -174, 145, 145, -493, 464, -174, -174; -190, -196, -218, 68, 134, 90, 299, -174, 288, -119, -9, -9, -119, 288, -493, -20, 409; 63, 112, 79, -130, -31, -97, -262, 145, -119, 68, 233, -86, 68, -119, 145, 57, -97; -14, 46, -53, -42, -64, 57, -119, -174, -9, 233, 90, 90, -86, -9, 145, 200, -262; -14, 46, -53, -42, -64, -262, 200, 145, -9, -86, 90, 90, 233, -9, -174, -119, 57; 63, 112, 79, -130, -31, -97, 57, 145, -119, 68, -86, 233, 68, -119, 145, -262, -97; -190, -196, -218, 68, 134, 409, -20, -493, 288, -119, -9, -9, -119, 288, -174, 299, 90; 261, 145, 145, -174, -174, -174, -174, 464, -493, 145, 145, -174, 145, -174, 464, -174, -174; -102, -75, 24, 13, 35, 233, -229, -174, -20, 57, 200, -119, -262, 299, -174, 409, -86; -179, -141, -108, 101, 2, 68, 233, -174, 409, -97, -262, 57, -97, 90, -174, -86, 387]

theorem lepton_cert_197 : N197 * (Bm c197 * Bm c197 + Bm c197 - 1) = (319 : ℤ) • (1 : Matrix (Fin 17) (Fin 17) ℤ) := by
  decide +kernel

/-- The integer left inverse of `B² + B − I` at 263, up to `142351`. -/
def N263 : Matrix (Fin 23) (Fin 23) ℤ := !![-27532, -18576, -40389, -64644, 57027, -23559, 158964, -71211, -142656, -8313, 32160, -7389, -34515, 22905, 19869, 24456, 25182, 9375, 9375, 25182, 24456, 19869, 22905; -6192, 71558, 75628, -61982, -5002, 17141, -54172, -12086, 128736, 62967, -60251, -33470, 62472, -53336, 39834, 13566, -52038, -34229, -34229, -52038, 13566, 39834, -53336; -13463, 75628, -70518, -73015, 16206, 59040, -64908, 30506, 41550, 24005, 50409, -34196, -23625, -283, 28262, -31886, 13896, -12328, -12328, 13896, -31886, 28262, -283; -21548, -61982, -73015, 19165, 7054, -3341, 98024, -9138, -134648, -20611, 13878, 125007, -82750, 79599, 7857, -72520, 62230, 1257, 1257, 62230, -72520, 7857, 79599; 19009, -5002, 16206, 7054, 19264, 13841, -52280, 17746, 68258, 3325, -2743, -27508, -6949, -31765, -11800, 2907, -11151, 23169, 23169, -11151, 2907, -11800, -31765; -7853, 17141, 59040, -3341, 13841, -10975, -15276, 8627, -22118, -40906, -20112, -16838, 29021, -514, -18587, 19550, -22547, 33443, 33443, -22547, 19550, -18587, -514; 52988, -54172, -64908, 98024, -52280, -15276, 476, 41814, -101890, -60750, 41554, 65904, -32513, 69831, -41280, -32777, 46401, 4810, 4810, 46401, -32777, -41280, 69831; -23737, -12086, 30506, -9138, 17746, 8627, 41814, -14836, 6867, -39663, -2985, -12394, 51340, -23306, 9111, 17383, -12031, -5717, -5717, -12031, 17383, 9111, -23306; -47552, 128736, 41550, -134648, 68258, -22118, -101890, 6867, 65013, 64232, -17626, -94454, 90225, -9765, 64243, 39075, -65271, -45108, -45108, -65271, 39075, 64243, -9765; -2771, 62967, 24005, -20611, 3325, -40906, -60750, -39663, 64232, -20996, -5284, -11162, 106857, -14121, -5761, 12554, -20391, 4568, 4568, -20391, 12554, -5761, -14121; 21440, -120502, 100818, 27756, -5486, -40224, 83108, -5970, -35252, -10568, -19067, 8484, -22096, -17630, 1114, 34686, -31688, 28768, 28768, -31688, 34686, 1114, -17630; -2463, -33470, -34196, 125007, -27508, -16838, 65904, -12394, -94454, -11162, 4242, 66828, -26463, 41132, -52434, -811, 40131, -23064, -23064, 40131, -811, -52434, 41132; -11505, 62472, -23625, -82750, -6949, 29021, -32513, 51340, 90225, 106857, -11048, -26463, -57725, -45581, 26425, -5002, -28410, 15370, 15370, -28410, -5002, 26425, -45581; 7635, -53336, -283, 79599, -31765, -514, 69831, -23306, -9765, -14121, -8815, 41132, -45581, -130105, -108292, -22107, 31474, -54557, 87794, 31474, -22107, 34059, 154597; 6623, 39834, 28262, 7857, -11800, -18587, -41280, 9111, 64243, -5761, 557, -52434, 26425, -108292, -76953, 103150, -25033, 15898, 15898, -25033, -39201, 65398, 34059; 8152, 13566, -31886, -72520, 2907, 19550, -32777, 17383, 39075, 12554, 17343, -811, -5002, -22107, 103150, -59793, -80462, 740, 740, 61889, 82558, -39201, -22107; 8394, -52038, 13896, 62230, -11151, -22547, 46401, -12031, -65271, -20391, -15844, 40131, -28410, 31474, -25033, -80462, -32909, -635, -635, 109442, 61889, -25033, 31474; 3125, -34229, -12328, 1257, 23169, 33443, 4810, -5717, -45108, 4568, 14384, -23064, 15370, -54557, 15898, 740, -635, -15991, -15991, -635, 740, 15898, 87794; 3125, -34229, -12328, 1257, 23169, 33443, 4810, -5717, -45108, 4568, 14384, -23064, 15370, 87794, 15898, 740, -635, -15991, -15991, -635, 740, 15898, -54557; 8394, -52038, 13896, 62230, -11151, -22547, 46401, -12031, -65271, -20391, -15844, 40131, -28410, 31474, -25033, 61889, 109442, -635, -635, -32909, -80462, -25033, 31474; 8152, 13566, -31886, -72520, 2907, 19550, -32777, 17383, 39075, 12554, 17343, -811, -5002, -22107, -39201, 82558, 61889, 740, 740, -80462, -59793, 103150, -22107; 6623, 39834, 28262, 7857, -11800, -18587, -41280, 9111, 64243, -5761, 557, -52434, 26425, 34059, 65398, -39201, -25033, 15898, 15898, -25033, 103150, -76953, -108292; 7635, -53336, -283, 79599, -31765, -514, 69831, -23306, -9765, -14121, -8815, 41132, -45581, 154597, 34059, -22107, 31474, 87794, -54557, 31474, -22107, -108292, -130105]

theorem lepton_cert_263 : N263 * (Bm c263 * Bm c263 + Bm c263 - 1) = (142351 : ℤ) • (1 : Matrix (Fin 23) (Fin 23) ℤ) := by
  decide +kernel

/-- The integer left inverse of `B² + B − I` at 349, up to `120076`. -/
def N349 : Matrix (Fin 29) (Fin 29) ℤ := !![-2828, 3354, 3640, -7250, -4049, 19359, -5996, -40679, -4049, -4566, 3640, -2828, -8097, -17447, 7633, 7930, -20560, 8645, -20978, 7930, 21394, 42591, -52405, -5996, 19898, 23022, 39060, 8645, -8097; 3354, 10416, -13828, -5116, 28346, -2388, 17896, -2388, 28346, 16752, -13828, 3354, -16446, -8966, -29030, -17260, 5532, -17832, 17874, -17260, -4016, -8966, -29030, 17896, 21196, 42712, 17874, -17832, -16446; 3640, -13828, 7798, -12068, -37885, 7182, 27334, 7182, 22153, 15388, -52240, 3640, 62435, 13540, 21086, 31998, -16336, -34013, 549, -28040, 6346, 13540, -38952, 27334, 22538, -18338, 549, 26025, -57641; -7250, -5116, -12068, 30964, -32990, 35342, 28192, 35342, -32990, -6568, -12068, -7250, -17722, -44452, 20184, 3728, 3508, -13652, 4432, 3728, 18204, -44452, 20184, 28192, -10088, 52524, 4432, -13652, -17722; -4049, 28346, -37885, -32990, 39709, -58444, -16270, 1594, 39709, -17216, 22153, -4049, -4258, 101221, -14664, 19315, -10330, 18842, -35916, -40723, -11298, 41183, -14664, -16270, 48806, -69642, -35916, 18842, 55780; 19359, -2388, 7182, 35342, -58444, 39005, 35738, 39005, 1594, 23550, 7182, -40679, -9164, -31076, 36882, -29382, 56418, -5457, -33771, -29382, 28588, -91114, -23156, 35738, -44562, 92300, 26267, -5457, -69202; -5996, 17896, 27334, 28192, -16270, 35738, 9536, 35738, -16270, -3312, 27334, -5996, -89816, -38138, 9008, -11210, 9228, -17634, -4566, -11210, 12836, -38138, 9008, 9536, -36532, 66560, -4566, -17634, 30260; -40679, -2388, 7182, 35342, 1594, 39005, 35738, 39005, -58444, 23550, 7182, 19359, -69202, -91114, -23156, -29382, 56418, -5457, 26267, -29382, 28588, -31076, 36882, 35738, -44562, 92300, -33771, -5457, -9164; -4049, 28346, 22153, -32990, 39709, 1594, -16270, -58444, 39709, -17216, -37885, -4049, 55780, 41183, -14664, -40723, -10330, 18842, -35916, 19315, -11298, 101221, -14664, -16270, 48806, -69642, -35916, 18842, -4258; -4566, 16752, 15388, -6568, -17216, 23550, -3312, 23550, -17216, -10132, 15388, -4566, -25620, -45684, 19436, -5072, 19964, -8482, -1134, -5072, 4608, -45684, 19436, -3312, 30216, 61500, -1134, -8482, -25620; 3640, -13828, -52240, -12068, 22153, 7182, 27334, 7182, -37885, 15388, 7798, 3640, -57641, 13540, -38952, -28040, -16336, 26025, 549, 31998, 6346, 13540, 21086, 27334, 22538, -18338, 549, -34013, 62435; -2828, 3354, 3640, -7250, -4049, -40679, -5996, 19359, -4049, -4566, 3640, -2828, -8097, 42591, -52405, 7930, -20560, 8645, 39060, 7930, 21394, -17447, 7633, -5996, 19898, 23022, -20978, 8645, -8097; -8097, -16446, 62435, -17722, -4258, -9164, -89816, -69202, 55780, -25620, -57641, -8097, 73105, -265, 28786, 14871, -5622, -13069, 8403, 14871, -5556, 59773, -31252, 30260, 6720, -50700, 8403, 46969, 13067; -17447, -8966, 13540, -44452, 101221, -31076, -38138, -91114, 41183, -45684, 13540, 42591, -265, 90639, -23233, -9098, -1926, 17148, -14037, -9098, -48742, 90639, -23233, -38138, 69068, -86890, -14037, 17148, 59773; 7633, -29030, 21086, 20184, -14664, 36882, 9008, -23156, -14664, 19436, -38952, -52405, 28786, -23233, 53437, -7668, -7602, -32473, 16136, 52370, 24012, -23233, -6601, 9008, -39546, 13716, 16136, 27565, -31252; 7930, -17260, 31998, 3728, 19315, -29382, -11210, -29382, -40723, -5072, -28040, 7930, 14871, -9098, -7668, -9626, 15872, 53481, 10845, 50412, -18338, -9098, 52370, -11210, -17370, -33518, 10845, -6557, 14871; -20560, 5532, -16336, 3508, -10330, 56418, 9228, 56418, -10330, 19964, -16336, -20560, -5622, -1926, -7602, 15872, 14420, -38798, -27512, 15872, 39368, -1926, -7602, 9228, -3268, 25728, -27512, -38798, -5622; 8645, -17832, -34013, -13652, 18842, -5457, -17634, -5457, 18842, -8482, 26025, 8645, -13069, 17148, -32473, 53481, -38798, -1981, 42580, -6557, -22452, 17148, 27565, -17634, 16004, -36048, -17458, -1981, 46969; -20978, 17874, 549, 4432, -35916, -33771, -4566, 26267, -35916, -1134, 549, 39060, 8403, -14037, 16136, 10845, -27512, 42580, 55538, 10845, 1132, -14037, 16136, -4566, -14466, -18976, -4500, -17458, 8403; 7930, -17260, -28040, 3728, -40723, -29382, -11210, -29382, 19315, -5072, 31998, 7930, 14871, -9098, 52370, 50412, 15872, -6557, 10845, -9626, -18338, -9098, -7668, -11210, -17370, -33518, 10845, 53481, 14871; 21394, -4016, 6346, 18204, -11298, 28588, 12836, 28588, -11298, 4608, 6346, 21394, -5556, -48742, 24012, -18338, 39368, -22452, 1132, -18338, 3024, -48742, 24012, 12836, -32704, 6588, 1132, -22452, -5556; 42591, -8966, 13540, -44452, 41183, -91114, -38138, -31076, 101221, -45684, 13540, -17447, 59773, 90639, -23233, -9098, -1926, 17148, -14037, -9098, -48742, 90639, -23233, -38138, 69068, -86890, -14037, 17148, -265; -52405, -29030, -38952, 20184, -14664, -23156, 9008, 36882, -14664, 19436, 21086, 7633, -31252, -23233, -6601, 52370, -7602, 27565, 16136, -7668, 24012, -23233, 53437, 9008, -39546, 13716, 16136, -32473, 28786; -5996, 17896, 27334, 28192, -16270, 35738, 9536, 35738, -16270, -3312, 27334, -5996, 30260, -38138, 9008, -11210, 9228, -17634, -4566, -11210, 12836, -38138, 9008, 9536, -36532, 66560, -4566, -17634, -89816; 19898, 21196, 22538, -10088, 48806, -44562, -36532, -44562, 48806, 30216, 22538, 19898, 6720, 69068, -39546, -17370, -3268, 16004, -14466, -17370, -32704, 69068, -39546, -36532, 15696, -71248, -14466, 16004, 6720; 23022, 42712, -18338, 52524, -69642, 92300, 66560, 92300, -69642, 61500, -18338, 23022, -50700, -86890, 13716, -33518, 25728, -36048, -18976, -33518, 6588, -86890, 13716, 66560, -71248, 130140, -18976, -36048, -50700; 39060, 17874, 549, 4432, -35916, 26267, -4566, -33771, -35916, -1134, 549, -20978, 8403, -14037, 16136, 10845, -27512, -17458, -4500, 10845, 1132, -14037, 16136, -4566, -14466, -18976, 55538, 42580, 8403; 8645, -17832, 26025, -13652, 18842, -5457, -17634, -5457, 18842, -8482, -34013, 8645, 46969, 17148, 27565, -6557, -38798, -1981, -17458, 53481, -22452, 17148, -32473, -17634, 16004, -36048, 42580, -1981, -13069; -8097, -16446, -57641, -17722, 55780, -69202, 30260, -9164, -4258, -25620, 62435, -8097, 13067, 59773, -31252, 14871, -5622, 46969, 8403, 14871, -5556, -265, 28786, -89816, 6720, -50700, 8403, -13069, 73105]

theorem lepton_cert_349 : N349 * (Bm c349 * Bm c349 + Bm c349 - 1) = (120076 : ℤ) • (1 : Matrix (Fin 29) (Fin 29) ℤ) := by
  decide +kernel


/-- **No golden sector at 197, 263, 349.** Neither root of `t² + t − 1` (`φ⁻¹ = gp`, `−φ = gm`) is an eigenvalue of `B₂(p)`
at the three lepton levels: the golden pair that runs through the cascade 23 → 167 stops at 167. -/
theorem lepton_no_golden (t : ℝ) (ht : t ^ 2 + t - 1 = 0) :
    (∀ v, (Int.castRingHom ℝ).mapMatrix (Bm c197) *ᵥ v = t • v → v = 0) ∧
    (∀ v, (Int.castRingHom ℝ).mapMatrix (Bm c263) *ᵥ v = t • v → v = 0) ∧
    (∀ v, (Int.castRingHom ℝ).mapMatrix (Bm c349) *ᵥ v = t • v → v = 0) :=
  ⟨fun v hv => no_golden_of_cert _ _ _ (by norm_num) lepton_cert_197 t ht v hv,
   fun v hv => no_golden_of_cert _ _ _ (by norm_num) lepton_cert_263 t ht v hv,
   fun v hv => no_golden_of_cert _ _ _ (by norm_num) lepton_cert_349 t ht v hv⟩

/-! ## 4. Fricke fixed points as class numbers (items 17, 49, 104) -/

/-- The number of cells the Fricke permutation fixes: `tr W`. -/
def fixCount {n : ℕ} (c : BrandtCert n) : ℕ := (Finset.univ.filter fun i => c.fr i = i).card

/-- **`tr W_p = 3, 2, 6, 11, 5, 13, 7`** at 23, 67, 107, 167, 197, 263, 349. -/
theorem fricke_fixed :
    (fixCount c23, fixCount c67, fixCount c107, fixCount c167, fixCount c197, fixCount c263, fixCount c349) =
      (3, 2, 6, 11, 5, 13, 7) := by decide +kernel

/-- **`tr W_p = H(4p)/2` at all seven levels** (`H = hurwitz12/12`, the Hurwitz class number). The Fricke-fixed cells
are the supersingular `j` in `𝔽_p`, the curves whose Frobenius squares to `−p`; they are counted by the orders containing
`√−p`, which is `H(4p)/2`. The 23, 67, 107, 167 cascade and the 197, 263, 349 lepton levels obey the one formula. -/
theorem fricke_fixed_hurwitz :
    24 * fixCount c23 = RH.Gross23.hurwitz12 (4 * 23) ∧ 24 * fixCount c67 = RH.Gross23.hurwitz12 (4 * 67) ∧
    24 * fixCount c107 = RH.Gross23.hurwitz12 (4 * 107) ∧ 24 * fixCount c167 = RH.Gross23.hurwitz12 (4 * 167) ∧
    24 * fixCount c197 = RH.Gross23.hurwitz12 (4 * 197) ∧ 24 * fixCount c263 = RH.Gross23.hurwitz12 (4 * 263) ∧
    24 * fixCount c349 = RH.Gross23.hurwitz12 (4 * 349) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`h(−167) = 11`, `h(−788) = 10`, `h(−263) = 13`, `h(−1396) = 14`** (item 49), as `12·H(D)`: each of these discriminants
has no form with extra automorphisms and no non-primitive form, so `12 H(D) = 12 h(D)`. With `fricke_fixed`:
`tr W₁₆₇ = h(−167)`, `tr W₁₉₇ = h(−788)/2`, `tr W₂₆₃ = h(−263)`, `tr W₃₄₉ = h(−1396)/2`. -/
theorem class_numbers :
    RH.Gross23.hurwitz12 167 = 12 * 11 ∧ RH.Gross23.hurwitz12 788 = 12 * 10 ∧
    RH.Gross23.hurwitz12 263 = 12 * 13 ∧ RH.Gross23.hurwitz12 1396 = 12 * 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 5. The φ algebra of the golden sector (items 44, 122, 135, 137) -/

/-- **`(3 − M)² + (4 + M)² = 27`** whenever `M² + M = 1`, in any ring: the golden sector's two energies `3 − M` (the
Laplacian `3I − B`) and `4 + M` (the shifted `T₄ = −1 − B`, item 44) are a Pythagorean pair of norm `27 = 3³`. -/
theorem norm_sum_27 {R : Type*} [Ring R] (M : R) (h : M * M + M = 1) :
    (3 - M) * (3 - M) + (4 + M) * (4 + M) = 27 := by
  have h0 : M * M + M - 1 = 0 := sub_eq_zero.mpr h
  have e : (3 - M) * (3 - M) + (4 + M) * (4 + M) - 27 = 2 * (M * M + M - 1) := by
    rw [show (3:R) = 3 * 1 by simp, show (4:R) = 4 * 1 by simp, show (27:R) = 27 * 1 by simp]; noncomm_ring
  rw [h0, mul_zero] at e; exact sub_eq_zero.mp e

/-- **The Ward-correct form `(3 − M)² + (8 + M)² = 75 + 8M`**, which is not a scalar: the chapter's correction of the
`27`. -/
theorem norm_sum_ward {R : Type*} [Ring R] (M : R) (h : M * M + M = 1) :
    (3 - M) * (3 - M) + (8 + M) * (8 + M) = 75 + 8 * M := by
  have h0 : M * M + M - 1 = 0 := sub_eq_zero.mpr h
  have e : (3 - M) * (3 - M) + (8 + M) * (8 + M) - (75 + 8 * M) = 2 * (M * M + M - 1) := by
    rw [show (3:R) = 3 * 1 by simp, show (8:R) = 8 * 1 by simp, show (75:R) = 75 * 1 by simp]; noncomm_ring
  rw [h0, mul_zero] at e; exact sub_eq_zero.mp e

open RH.Connect.BrandtGolden in
/-- On the golden block `M_g`: `M_g² + M_g = I`, so both identities hold there. -/
theorem goldBlock_golden : goldBlock * goldBlock + goldBlock = 1 := by decide

open RH.Connect.BrandtGolden in
/-- **`T₂ + T₃ = −1` and `T₂T₃ = −1` on the golden plane at 167** (item 122), with `T₃ = −1 − T₂` (`b3_on_golden`): `a₃`
is the Galois conjugate of `a₂`, and their product is the norm `−1` of the unit `φ`. -/
theorem golden_T2_T3 : goldBlock + (-1 - goldBlock) = -1 ∧ goldBlock * (-1 - goldBlock) = -1 := by
  constructor <;> decide

open RH.Connect.BrandtGolden in
/-- **The Fibonacci hopping `T = [[0, 1], [1, 1]] = −M_g`** (item 137): `T² = T + I`, eigenvalues `φ` and `−1/φ`; the hopping
the active cells induce is the golden block with the sign of time reversed. -/
theorem fibonacci_hopping : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = -goldBlock ∧
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = !![0, 1; 1, 1] + 1 := by
  constructor <;> decide

/-! ## 6. The folded Coxeter factors (item 132) -/

open Real

/-- **`q₊ q₋ = Φ₃₀`** over `ℝ` (§4.1.9): `Φ₃₀` splits over `ℚ(√5)` into the two quartics on which the folded Coxeter element
acts, `q₊ = x⁴ − φ⁻¹(x³ + x² + x) + 1` on the `1/φ` plane and `q₋ = x⁴ + φ(x³ + x² + x) + 1` on the `−φ` plane. -/
theorem folded_coxeter :
    (X ^ 4 - C (goldenRatio⁻¹) * (X ^ 3 + X ^ 2 + X) + 1) * (X ^ 4 + C goldenRatio * (X ^ 3 + X ^ 2 + X) + 1) =
      (cyclotomic 30 ℤ).map (Int.castRingHom ℝ) := by
  rw [RH.Connect.E8Arithmetic.cyclotomic_thirty_vendored]
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
    rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]
  have hC : C goldenRatio * C goldenRatio - C goldenRatio - 1 = (0 : ℝ[X]) := by
    have h0 : goldenRatio * goldenRatio - goldenRatio - 1 = 0 := by nlinarith [goldenRatio_sq]
    rw [← C_mul, ← C_sub, ← C_1, ← C_sub, h0, C_0]
  rw [hinv, C_sub, C_1]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  linear_combination (-(X ^ 3 + X ^ 2 + X) ^ 2) * hC

/-! ## 7. The deformed tetrahedron (item 52) -/

/-- The deformed tetrahedron's Gram matrix `(t² − t + 1)I + tJ`. -/
def tetra (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (if i = j then t ^ 2 - t + 1 else 0) + t

/-- **`det G_T(t) = (1 + t³)²`** (§4.2): the tetrahedron degenerates only at `t = −1`, where the three edge vectors
fall into a plane. -/
theorem tetra_det (t : ℝ) : (tetra t).det = (1 + t ^ 3) ^ 2 := by
  rw [Matrix.det_fin_three]; simp [tetra]; ring

/-- **At `t = −1` the Gram spectrum is `(0, 3, 3)`**: `𝟏` is null and the transverse plane carries the doublet `3`, the
`A₂` plane of the colours. -/
theorem tetra_flat :
    tetra (-1) *ᵥ ![1, 1, 1] = 0 ∧ tetra (-1) *ᵥ ![1, -1, 0] = (3 : ℝ) • ![1, -1, 0] ∧
      tetra (-1) *ᵥ ![1, 0, -1] = (3 : ℝ) • ![1, 0, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [tetra, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-! ## 8. (3, 4, 5) (item 68) -/

/-- **(3, 4, 5) is the only right triangle with integer sides whose doubled area equals its perimeter** (§4.3): from
`ab = a + b + c` and `a² + b² = c²`, `ab(ab − 2a − 2b + 2) = 0`, i.e. `(a − 2)(b − 2) = 2`. -/
theorem three_four_five (a b c : ℤ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hp : a ^ 2 + b ^ 2 = c ^ 2)
    (hap : a * b = a + b + c) : a = 3 ∧ b = 4 ∧ c = 5 := by
  have hc' : c = a * b - a - b := by linarith
  subst hc'
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hkey : (a * b) * ((a - 2) * (b - 2) - 2) = 0 := by linear_combination -hp
  have h2 : (a - 2) * (b - 2) = 2 := by
    rcases mul_eq_zero.mp hkey with h | h
    · exact absurd h (mul_pos ha hb).ne'
    · linarith
  have ha3 : a ≤ 3 := by nlinarith
  interval_cases a <;> omega

/-! ## 9. Small exact counts (items 69, 70, 72, 73, 142) -/

/-- **`2, 3, 7, 13` are inert in `ℚ(√5)`, `5` ramifies, `11` splits** (§4.3.7, §4.5): `x² − x − 1` has no root mod
`2, 3, 7, 13`, the double root `3` mod `5`, and the root `4` mod `11`. -/
theorem inert_primes :
    (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0) ∧ (∀ x : ZMod 3, x ^ 2 - x - 1 ≠ 0) ∧ (∀ x : ZMod 7, x ^ 2 - x - 1 ≠ 0) ∧
    (∀ x : ZMod 13, x ^ 2 - x - 1 ≠ 0) ∧ ((3 : ZMod 5) ^ 2 - 3 - 1 = 0 ∧ (2 * 3 - 1 : ZMod 5) = 0) ∧
    (4 : ZMod 11) ^ 2 - 4 - 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **E₈ and H₄ share `h = 30`, and `m ↦ 7m mod 30` carries the H₄ exponents `{1, 11, 19, 29}` to `{7, 17, 13, 23}`**
(§4.5): together the eight E₈ exponents, the Galois twist of `ℚ(ζ₃₀)⁺` that swaps the two shells. -/
theorem h4_exponents :
    (({1, 11, 19, 29} : Finset ℕ).image fun m => 7 * m % 30) = {7, 17, 13, 23} ∧
    ({1, 11, 19, 29} ∪ {7, 17, 13, 23} : Finset ℕ) = {1, 7, 11, 13, 17, 19, 23, 29} := by
  constructor <;> decide

/-- **The tower's counts** (§4.4, item 70, 72): `4320 = 240·18`, `196560 = 240·819 = 240·7·9·13`; `dim SU(n) = n² − 1` is
`8, 48, 120` at `n = 3, 7, 11` and `15, 63, 143` at `n + 1`. -/
theorem tower_counts :
    4320 = 240 * 18 ∧ 196560 = 240 * (7 * 9 * 13) ∧ (3 ^ 2 - 1, 7 ^ 2 - 1, 11 ^ 2 - 1) = (8, 48, 120) ∧
      (4 ^ 2 - 1, 8 ^ 2 - 1, 12 ^ 2 - 1) = (15, 63, 143) := by decide

/-- **The convergents of `log₂ 167`** (§4.3.7, item 142): `7, 15/2, 22/3, 37/5, 59/8, 96/13`, alternately above and below
(`2^p` against `167^q`), consecutive ones unimodular. The denominators are the Fibonacci numbers `1, 2, 3, 5, 8, 13`: the
partial quotients after the first two are all `1`, the slowest approach a number can make, so the vacuum prime is as far
from the octave as the golden ratio is from the rationals. -/
theorem log2_167_convergents :
    2 ^ 7 < 167 ∧ 167 ^ 2 < 2 ^ 15 ∧ 2 ^ 22 < 167 ^ 3 ∧ 167 ^ 5 < 2 ^ 37 ∧ 2 ^ 59 < 167 ^ 8 ∧ 167 ^ 13 < 2 ^ 96 ∧
    (15 * 1 - 7 * 2 : ℤ) = 1 ∧ (22 * 2 - 15 * 3 : ℤ) = -1 ∧ (37 * 3 - 22 * 5 : ℤ) = 1 ∧ (59 * 5 - 37 * 8 : ℤ) = -1 ∧
    (96 * 8 - 59 * 13 : ℤ) = 1 := by norm_num

end RH.ThesisCh4.Cascade
