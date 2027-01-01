import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh4.GoldenCore

/-!
# Thesis chapter 4 (September text): the 167 network's exact data

* **The Fricke split by the two polynomials** (Tom 12-31: "two polynomials orbit a and b, the Frobenius Fricke involution").
  The Fricke permutation `W = (4 6)(7 8)` is `+1` on the image of `B² + B − 1` (the photon and orbit-b) and `−1` on the image of
  `(B − 3)Q_b(B)` (orbit-a): `fricke_plus`, `fricke_minus`. With `charpoly_eq` these images have dimensions 13 and 2, so
  `15 = 13 + 2` is read off the factors of the characteristic polynomial.
* `det_B : det B₂(167) = −27`, from the characteristic polynomial.
* §4.5.6 point 5: `H = 3I − B` has `H𝟏 = 0`, `Tr H = 41`, `Tr H² = 161` (`H_photon`, `H_traces`).
* §4.1.8b: `T₄ = B² − 2I` has `T₄𝟏 = 7𝟏` and acts on the golden plane as `−I − B` (`T4_photon`, `T4_golden`).
* §4.6.6: the mass vector `w = (3, 6, …, 6, 2, 6, 6, 6)` is the stationary measure: `wB = 3w` (`stationary`).
* §4.6.8: the Miller planes `P0 = {1, 4, 7, 10}`, `P1 = {2, 3, 5, 13}`, `P2 = {6, 8, 9, 14}` of the core are independent sets
  with inter-plane edge counts `6, 5, 5` (`miller_independent`, `miller_edges`).
* §4.6.7: **the core's characteristic polynomial is `(T² + T − 1)Q₁₀(T)`** and `det(core) = 21` (`core_charpoly`, `core_det`),
  by the same Krylov argument as `charpoly_eq` (cyclic vector `e₃`, certificate `912`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

noncomputable section

namespace RH.ThesisCh4

open Polynomial Matrix

local notation "Bc" => RH.Connect.BrandtCharpoly.brandt167

/-- The Fricke permutation `(4 6)(7 8)` as a matrix. -/
def Wmat : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if RH.Connect.BrandtGolden.frob167 i = j then 1 else 0

/-- **`W = +1` on the photon and orbit-b**: `W(B² + B − 1) = B² + B − 1`. -/
theorem fricke_plus : Wmat * (Bc * Bc + Bc - 1) = Bc * Bc + Bc - 1 := by decide +kernel

/-- **`W = −1` on orbit-a**: `W((B − 3)Q_b(B)) = −(B − 3)Q_b(B)`. -/
theorem fricke_minus :
    Wmat * ((Bc - 3 • 1) * RH.Connect.BrandtCharpoly.evalMat RH.Connect.BrandtCharpoly.qbCoeffs Bc) =
      -((Bc - 3 • 1) * RH.Connect.BrandtCharpoly.evalMat RH.Connect.BrandtCharpoly.qbCoeffs Bc) := by decide +kernel

/-- **`det B₂(167) = −27`.** -/
theorem det_B : Matrix.det Bc = -27 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, charpoly_eq]
  simp [cpZ, coeff_X_pow, coeff_X, coeff_one]

theorem H_photon : (3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - Bc) *ᵥ (fun _ => 1) = 0 := by decide +kernel

theorem H_traces : (3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - Bc).trace = 41 ∧
    ((3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - Bc) ^ 2).trace = 161 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem T4_photon : (Bc * Bc - 2 • 1) *ᵥ (fun _ => (1 : ℤ)) = fun _ => 7 := by decide +kernel

theorem T4_golden : (Bc * Bc - 2 • 1) *ᵥ RH.Connect.BrandtGolden.gold1 =
      -RH.Connect.BrandtGolden.gold1 - Bc *ᵥ RH.Connect.BrandtGolden.gold1 ∧
    (Bc * Bc - 2 • 1) *ᵥ RH.Connect.BrandtGolden.gold2 =
      -RH.Connect.BrandtGolden.gold2 - Bc *ᵥ RH.Connect.BrandtGolden.gold2 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **The mass vector is the stationary measure**: `wB = 3w`. -/
theorem stationary : RH.Connect.BrandtGolden.mass167 ᵥ* Bc = 3 • RH.Connect.BrandtGolden.mass167 := by decide +kernel

def plane : Fin 15 → Fin 4 := ![3, 0, 1, 1, 0, 1, 2, 0, 2, 2, 0, 3, 3, 1, 2]

/-- **The three Miller planes are independent sets of the core**: no edge joins two distinct vertices of one plane (plane
label 3 marks the shed cells). The one diagonal entry inside a plane is the loop at vertex 14, in `P2`. -/
theorem miller_independent :
    (Finset.univ.filter fun e : Fin 15 × Fin 15 =>
      e.1 ≠ e.2 ∧ plane e.1 ≠ 3 ∧ plane e.1 = plane e.2 ∧ Bc e.1 e.2 ≠ 0) = ∅ := by
  decide +kernel

/-- The number of edges between Miller planes `i` and `j`. -/
def edgesBetween (i j : Fin 4) : ℕ :=
  (Finset.univ.filter fun e : Fin 15 × Fin 15 =>
    e.1 < e.2 ∧ ((plane e.1 = i ∧ plane e.2 = j) ∨ (plane e.1 = j ∧ plane e.2 = i)) ∧ Bc e.1 e.2 ≠ 0).card

/-- **The inter-plane edge counts are `6, 5, 5`.** -/
theorem miller_edges : edgesBetween 0 1 = 6 ∧ edgesBetween 0 2 = 5 ∧ edgesBetween 1 2 = 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The core's characteristic polynomial -/

def cpCore : ℤ[X] :=
  (X ^ 2 + X - 1) * (X ^ 10 - 2 * X ^ 9 - 13 * X ^ 8 + 23 * X ^ 7 + 56 * X ^ 6 - 83 * X ^ 5 - 100 * X ^ 4 + 105 * X ^ 3
    + 78 * X ^ 2 - 38 * X - 21)

def cpCoreExp : ℤ[X] :=
  X ^ 12 - X ^ 11 - 16 * X ^ 10 + 12 * X ^ 9 + 92 * X ^ 8 - 50 * X ^ 7 - 239 * X ^ 6 + 88 * X ^ 5 + 283 * X ^ 4
    - 65 * X ^ 3 - 137 * X ^ 2 + 17 * X + 21

theorem cpCore_exp : cpCore = cpCoreExp := by unfold cpCore cpCoreExp; ring

theorem cpCore_natDegree : cpCoreExp.natDegree = 12 := by unfold cpCoreExp; compute_degree!

theorem cpCore_monic : cpCoreExp.Monic := by unfold cpCoreExp; monicity!

theorem aeval_cpCore : aeval core cpCoreExp = 0 := by
  simp only [cpCoreExp, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  decide +kernel

def ckrylov : Matrix (Fin 12) (Fin 12) ℤ := !![0, 0, 1, 0, 7, 2, 47, 29, 330, 323, 2425, 3239; 0, 0, 0, 1, 1, 8, 12, 60, 114, 464, 1017, 3697; 0, 1, 0, 6, 1, 39, 17, 270, 209, 1961, 2222, 14769; 1, 0, 3, 0, 17, 6, 114, 86, 822, 939, 6189, 9244; 0, 1, 0, 6, 1, 41, 20, 296, 254, 2211, 2707, 16947; 0, 0, 2, 1, 15, 9, 109, 94, 809, 960, 6155, 9299; 0, 0, 1, 3, 7, 29, 57, 243, 497, 1983, 4370, 16168; 0, 1, 0, 5, 4, 34, 49, 256, 476, 2017, 4315, 16257; 0, 0, 0, 1, 1, 10, 13, 85, 134, 694, 1272, 5620; 0, 0, 1, 0, 9, 5, 73, 74, 580, 808, 4603, 7878; 0, 0, 1, 1, 10, 14, 85, 147, 698, 1393, 5698, 12584; 0, 0, 0, 2, 3, 22, 41, 199, 420, 1698, 3899, 14200]
def ckrylovAdj : Matrix (Fin 12) (Fin 12) ℤ := !![-45420, 19044, -49788, 912, 15056, -2112, 32212, 34732, 69612, 27072, -12376, -68036; -79536, 62952, -133260, 0, 66304, -7992, 62804, 67868, 118164, 43992, -11276, -143932; 164208, -73536, 194568, 0, -60656, 6672, -125464, -133912, -259080, -109152, 57976, 255224; 314388, -236604, 495972, 0, -245552, 24480, -235948, -250420, -462804, -165216, 37816, 547724; -130488, 53760, -153684, 0, 37936, -1800, 106268, 115748, 219900, 104904, -77084, -198916; -325092, 242844, -502164, 0, 256000, -23952, 233804, 246164, 480228, 170304, -31112, -561628; 30312, -8064, 32868, 0, 496, -1896, -28636, -33364, -62796, -36552, 38668, 43316; 133836, -101460, 204972, 0, -107920, 10032, -92948, -97052, -199500, -71136, 10184, 231268; -156, -2004, 1152, 0, -3888, 888, 1728, 2736, 4680, 4536, -7884, 936; -23640, 18288, -36012, 0, 19520, -1848, 15940, 16492, 35460, 12744, -1348, -40940; -396, 420, -636, 0, 560, -96, 148, 76, 252, -96, 536, -740; 1464, -1152, 2220, 0, -1232, 120, -964, -988, -2196, -792, 52, 2540]
def e3c : Fin 12 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

theorem ckrylov_col : ∀ j : Fin 12, (fun i => ckrylov i j) = core ^ (j : ℕ) *ᵥ e3c := by decide +kernel

theorem ckrylov_left_inv : ckrylovAdj * ckrylov = (912 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide +kernel

theorem core_aeval_e3 (r : ℤ[X]) (hr : r.natDegree < 12) :
    aeval core r *ᵥ e3c = ckrylov *ᵥ fun j => r.coeff j := by
  rw [aeval_eq_sum_range' hr]
  have h1 : (∑ j ∈ Finset.range 12, r.coeff j • core ^ j) *ᵥ e3c
      = ∑ j ∈ Finset.range 12, r.coeff j • (core ^ j *ᵥ e3c) := by
    induction (Finset.range 12) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih, Matrix.smul_mulVec]
  rw [h1, Finset.sum_range (fun j => r.coeff j • (core ^ j *ᵥ e3c))]
  simp only [← ckrylov_col]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **The core's characteristic polynomial is `(T² + T − 1)Q₁₀(T)`**: the golden factor survives the surgery. -/
theorem core_charpoly : core.charpoly = cpCore := by
  rw [cpCore_exp]
  set r := core.charpoly - cpCoreExp with hr
  have hmon := Matrix.charpoly_monic core
  have hdeg : core.charpoly.natDegree = 12 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hrdeg : r.natDegree < 12 := by
    by_cases h0 : r = 0
    · rw [h0]; simp
    · have := Polynomial.degree_sub_lt (p := core.charpoly) (q := cpCoreExp)
        (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.degree_eq_natDegree cpCore_monic.ne_zero,
          hdeg, cpCore_natDegree]) hmon.ne_zero (by rw [hmon.leadingCoeff, cpCore_monic.leadingCoeff])
      rw [← hr, Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
      exact_mod_cast this
  have haev : aeval core r = 0 := by
    rw [hr, map_sub, Matrix.aeval_self_charpoly, aeval_cpCore, sub_zero]
  have hc : (fun j : Fin 12 => r.coeff j) = 0 := by
    have h := core_aeval_e3 r hrdeg
    rw [haev, Matrix.zero_mulVec] at h
    have h2 := congrArg (fun w => ckrylovAdj *ᵥ w) h.symm
    simp only [Matrix.mulVec_mulVec, ckrylov_left_inv, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    funext i
    have := congrFun h2 i
    simp at this
    exact this
  have hr0 : r = 0 := by
    ext n
    by_cases hn : n < 12
    · simpa using congrFun hc ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  exact sub_eq_zero.1 hr0

/-- **`det(core) = 21`.** -/
theorem core_det : core.det = 21 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, core_charpoly, cpCore_exp]
  simp [cpCoreExp, coeff_X_pow, coeff_X, coeff_one]

end RH.ThesisCh4
