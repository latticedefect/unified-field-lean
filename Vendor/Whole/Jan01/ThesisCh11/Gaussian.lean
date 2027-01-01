import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh4.GoldenCore
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text), §11.6.8f: the Gaussian model of the squared kernel on the 12-core

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c`, "Boundary covariance of the golden kinetic sector"
(correspondence notebook 170). Work list `dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 154, 206, 207, 210–215.

On the tree's `B₂(167)`, `H = 3I − B`, core `C = {1, …, 10, 13, 14}` (the tree's `coreIdx`) and shed `S = {0, 11, 12}`:

* `H_CS H_SC = 2|1⟩⟨1| + 3|2⟩⟨2| + |9⟩⟨9|` in the original core labels (`boundary_penalty`).
* **The golden sector is protected**: it lives on `C`, and `H_SC` and `(H²)_SC` kill it (`golden_protected`).
* The golden `H`-eigenvalues `z = 3 − λ` satisfy `z² − 7z + 11 = 0`: sum `7`, product `11`, squares sum `27`, product `121`
  (`shifted_minpoly`, `golden_shifted`); the projected covariance trace `(2ε + 27)/(ε² + 27ε + 121) → 27/121` (`golden_covariance`).
* **The zero-regulator variances of `O = φ₁ − φ₂`**: cut before squaring `1278781/279936`, pin the shed `1538903/599887`
  (`cut_variance`, `pin_variance`), with `Π_C = (6/83)I`, from exact inverses `K⁻¹ = Adj/d` (`cut_inverse`, `pin_inverse`).
* The fold `w = 1 − 1/√5` has `w² − 2w + 4/5 = 0`, `Tr² − 2N = 12/5` (`fold_minpoly`).
* `σ₂(v) = (B²)_{vv} ∈ {3, 4, 5}` (`local_walks`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11.Gaussian

open Matrix

local notation "Bm" => RH.Connect.BrandtGolden.brandt167

/-- `H = 3I − B₂(167)`. -/
def H : Matrix (Fin 15) (Fin 15) ℤ := 3 • 1 - Bm

/-- The shed cells `{0, 11, 12}`. -/
def shedIdx : Fin 3 → Fin 15 := ![0, 11, 12]

local notation "cIdx" => RH.ThesisCh4.coreIdx

/-- **The boundary penalty** `H_CS H_SC = 2|1⟩⟨1| + 3|2⟩⟨2| + |9⟩⟨9|` (core positions 0, 1, 8 are the cells 1, 2, 9). -/
theorem boundary_penalty :
    H.submatrix cIdx shedIdx * H.submatrix shedIdx cIdx = Matrix.diagonal ![2, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] ∧
      cIdx 0 = 1 ∧ cIdx 1 = 2 ∧ cIdx 8 = 9 := by
  refine ⟨by decide +kernel, by decide, by decide, by decide⟩

/-- **The golden sector is protected**: `e₄ − e₆`, `e₇ − e₈` vanish on the shed, and `H_SC`, `(H²)_SC` annihilate their core parts. -/
theorem golden_protected :
    (∀ k, RH.Connect.BrandtGolden.gold1 (shedIdx k) = 0) ∧ (∀ k, RH.Connect.BrandtGolden.gold2 (shedIdx k) = 0) ∧
      H.submatrix shedIdx cIdx *ᵥ (RH.Connect.BrandtGolden.gold1 ∘ cIdx) = 0 ∧
      H.submatrix shedIdx cIdx *ᵥ (RH.Connect.BrandtGolden.gold2 ∘ cIdx) = 0 ∧
      (H * H).submatrix shedIdx cIdx *ᵥ (RH.Connect.BrandtGolden.gold1 ∘ cIdx) = 0 ∧
      (H * H).submatrix shedIdx cIdx *ᵥ (RH.Connect.BrandtGolden.gold2 ∘ cIdx) = 0 := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`σ₂(v) = (B²)_{vv}`** is `3, 4, 5, 3, …, 3, 5, 3, 3`: the values `{3, 4, 5}`, with `4` at cell 1 and `5` at cells 2, 12. -/
theorem local_walks : (fun v => (Bm * Bm) v v) = ![3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3] := by decide +kernel

/-! ## The golden shifted energies -/

/-- **`z = 3 − λ` with `λ² + λ − 1 = 0` has `z² − 7z + 11 = 0`**: the trace `7` and norm `11` are forced. -/
theorem shifted_minpoly {K : Type*} [CommRing K] (lam : K) (h : lam ^ 2 + lam - 1 = 0) :
    (3 - lam) ^ 2 - 7 * (3 - lam) + 11 = 0 := by linear_combination h

/-- **On the tree's golden pair** `gp = 1/φ`, `gm = −φ`: `z₁ + z₂ = 7`, `z₁z₂ = 11`, `z₁² + z₂² = 27`, `z₁²z₂² = 121`. -/
theorem golden_shifted :
    (3 - RH.ThesisCh4.gp) + (3 - RH.ThesisCh4.gm) = 7 ∧ (3 - RH.ThesisCh4.gp) * (3 - RH.ThesisCh4.gm) = 11 ∧
      (3 - RH.ThesisCh4.gp) ^ 2 + (3 - RH.ThesisCh4.gm) ^ 2 = 27 ∧
      (3 - RH.ThesisCh4.gp) ^ 2 * (3 - RH.ThesisCh4.gm) ^ 2 = 121 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [RH.ThesisCh4.gp, RH.ThesisCh4.gm]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · ring_nf; linarith [h5]
  · ring_nf; linarith [h5]
  · have e : ((3 - (-1 + Real.sqrt 5) / 2) * (3 - (-1 - Real.sqrt 5) / 2)) = 11 := by ring_nf; linarith [h5]
    rw [← mul_pow, e]; norm_num

/-- **The projected covariance trace**: with `a + b = 27`, `ab = 121` (the squared golden energies), `1/(ε + a) + 1/(ε + b) =
(2ε + 27)/(ε² + 27ε + 121)`, and this tends to `27/121` as `ε → 0`. -/
theorem golden_covariance {a b ε : ℝ} (hab : a + b = 27) (hab' : a * b = 121) (ha : ε + a ≠ 0) (hb : ε + b ≠ 0) :
    1 / (ε + a) + 1 / (ε + b) = (2 * ε + 27) / (ε ^ 2 + 27 * ε + 121) ∧
      Filter.Tendsto (fun e : ℝ => (2 * e + 27) / (e ^ 2 + 27 * e + 121)) (nhds 0) (nhds (27 / 121)) := by
  constructor
  · have e1 : ε ^ 2 + 27 * ε + 121 = (ε + a) * (ε + b) := by rw [← hab, ← hab']; ring
    rw [e1, div_add_div _ _ ha hb]
    congr 1; linarith
  · have hn : Filter.Tendsto (fun e : ℝ => 2 * e + 27) (nhds 0) (nhds (2 * 0 + 27)) :=
      ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
    have hd : Filter.Tendsto (fun e : ℝ => e ^ 2 + 27 * e + 121) (nhds 0) (nhds (0 ^ 2 + 27 * 0 + 121)) :=
      (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const).tendsto 0
    convert hn.div hd (by norm_num) using 2
    all_goals norm_num

/-- **The fold's parallel norm** `w = 1 − 1/√5`: `w² − 2w + 4/5 = 0`, so `Tr w = 2`, `N w = 4/5`, `Tr² − 2N = 12/5`. -/
theorem fold_minpoly : (1 - 1 / Real.sqrt 5) ^ 2 - 2 * (1 - 1 / Real.sqrt 5) + 4 / 5 = 0 ∧ (2 : ℚ) ^ 2 - 2 * (4 / 5) = 12 / 5 := by
  refine ⟨?_, by norm_num⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  linarith [h5]

/-! ## The variances -/

/-- The cut kernel `H_CC²` and the pinned kernel `(H²)_CC`. -/
def Kcut : Matrix (Fin 12) (Fin 12) ℤ := H.submatrix cIdx cIdx * H.submatrix cIdx cIdx
def Kpin : Matrix (Fin 12) (Fin 12) ℤ := (H * H).submatrix cIdx cIdx

def KcutAdj : Matrix (Fin 12) (Fin 12) ℤ := !![86874975, 58864806, 172827567, 204160275, 196638915, 204160275, 222549855, 222549855, 77017347, 163013499, 221415843, 200565123; 58864806, 47632860, 116259462, 138605742, 135155790, 138605742, 151699878, 151699878, 58629582, 115553790, 152091918, 140173902; 172827567, 116259462, 378936063, 453410595, 436178259, 453410595, 496426095, 496426095, 163248723, 358667595, 493572915, 444820563; 204160275, 138605742, 453410595, 557259255, 534424935, 550120887, 608960211, 611899539, 198954855, 440617023, 608128455, 548247975; 196638915, 135155790, 436178259, 534424935, 523875671, 534424935, 587943235, 587943235, 196126359, 433699695, 587752055, 535228375; 204160275, 138605742, 453410595, 550120887, 534424935, 557259255, 611899539, 608960211, 198954855, 440617023, 608128455, 548247975; 222549855, 151699878, 496426095, 608960211, 587943235, 611899539, 689978591, 685779551, 219847683, 489260475, 687782755, 616944515; 222549855, 151699878, 496426095, 611899539, 587943235, 608960211, 685779551, 689978591, 219847683, 489260475, 687782755, 616944515; 77017347, 58629582, 163248723, 198954855, 196126359, 198954855, 219847683, 219847683, 86169303, 170945775, 222157815, 207254487; 163013499, 115553790, 358667595, 440617023, 433699695, 440617023, 489260475, 489260475, 170945775, 373996359, 494857935, 460184175; 221415843, 152091918, 493572915, 608128455, 587752055, 608128455, 687782755, 687782755, 222157815, 494857935, 696791447, 628795255; 200565123, 140173902, 444820563, 548247975, 535228375, 548247975, 616944515, 616944515, 207254487, 460184175, 628795255, 586555607]
def KpinAdj : Matrix (Fin 12) (Fin 12) ℤ := !![167006862, 69824502, 317984733, 359596512, 331560207, 359596512, 384218802, 384218802, 89850123, 245614149, 371391471, 315863361; 69824502, 93789036, 116794161, 137557035, 137467374, 137557035, 149688858, 149688858, 80666586, 126382806, 152007702, 145740144; 317984733, 116794161, 1036419813, 1257233076, 1168689390, 1257233076, 1378385778, 1378385778, 271016163, 862467309, 1340869002, 1136700741; 359596512, 137557035, 1257233076, 1708958250, 1570326384, 1617175539, 1855791105, 1893583986, 367852221, 1181660832, 1841239092, 1571157654; 331560207, 137467374, 1168689390, 1570326384, 1582343257, 1570326384, 1753425641, 1753425641, 386005125, 1212159366, 1745035138, 1551795476; 359596512, 137557035, 1257233076, 1617175539, 1570326384, 1708958250, 1893583986, 1855791105, 367852221, 1181660832, 1841239092, 1571157654; 384218802, 149688858, 1378385778, 1855791105, 1753425641, 1893583986, 2329191856, 2275202026, 424228299, 1376652816, 2295355964, 1929666013; 384218802, 149688858, 1378385778, 1893583986, 1753425641, 1855791105, 2275202026, 2329191856, 424228299, 1376652816, 2295355964, 1929666013; 89850123, 80666586, 271016163, 367852221, 386005125, 367852221, 424228299, 424228299, 206340453, 376795089, 446692917, 446106309; 245614149, 126382806, 862467309, 1181660832, 1212159366, 1181660832, 1376652816, 1376652816, 376795089, 1102628835, 1439529498, 1394755263; 371391471, 152007702, 1340869002, 1841239092, 1745035138, 1841239092, 2295355964, 2295355964, 446692917, 1439529498, 2403936403, 2072481587; 315863361, 145740144, 1136700741, 1571157654, 1551795476, 1571157654, 1929666013, 1929666013, 446106309, 1394755263, 2072481587, 2022037897]

/-- The source `O = φ₁ − φ₂` (core positions 0, 1). -/
def o : Fin 12 → ℤ := ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem cut_adj : Kcut * KcutAdj = (50808384 : ℤ) • 1 ∧ o ⬝ᵥ (KcutAdj *ᵥ o) = 16778223 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem pin_adj : Kpin * KpinAdj = (653276943 : ℤ) • 1 ∧ o ⬝ᵥ (KpinAdj *ᵥ o) = 121146894 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem inverse_of_adj (K M : Matrix (Fin 12) (Fin 12) ℤ) (d : ℤ) (hd : (d : ℚ) ≠ 0) (h : K * M = d • 1) :
    (K.map (Int.castRingHom ℚ))⁻¹ = (1 / (d : ℚ)) • M.map (Int.castRingHom ℚ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, ← Matrix.map_mul, h, smul_one_eq_diagonal]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [hd]

/-- **`K_cut⁻¹ = Adj/50808384`** over `ℚ`. -/
theorem cut_inverse : (Kcut.map (Int.castRingHom ℚ))⁻¹ = (1 / (50808384 : ℚ)) • KcutAdj.map (Int.castRingHom ℚ) := by
  have := inverse_of_adj Kcut KcutAdj 50808384 (by norm_num) cut_adj.1
  simpa using this

/-- **`K_pin⁻¹ = Adj/653276943`** over `ℚ`. -/
theorem pin_inverse : (Kpin.map (Int.castRingHom ℚ))⁻¹ = (1 / (653276943 : ℚ)) • KpinAdj.map (Int.castRingHom ℚ) := by
  have := inverse_of_adj Kpin KpinAdj 653276943 (by norm_num) pin_adj.1
  simpa using this

theorem cast_quad (M : Matrix (Fin 12) (Fin 12) ℤ) (v : Fin 12 → ℤ) :
    ((Int.castRingHom ℚ) ∘ v) ⬝ᵥ (M.map (Int.castRingHom ℚ) *ᵥ ((Int.castRingHom ℚ) ∘ v)) = ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℚ) := by
  have h : M.map (Int.castRingHom ℚ) *ᵥ ((Int.castRingHom ℚ) ∘ v) = (Int.castRingHom ℚ) ∘ (M *ᵥ v) :=
    funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) M v i).symm
  rw [h, ← RingHom.map_dotProduct]
  simp

/-- **The cut variance**: with `Π_C = (6/83)I`, `⟨O²⟩ = (83/6)·oᵀK_cut⁻¹o = 1278781/279936`. -/
theorem cut_variance :
    (83 / 6 : ℚ) * (((Int.castRingHom ℚ) ∘ o) ⬝ᵥ ((Kcut.map (Int.castRingHom ℚ))⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ o))) =
      1278781 / 279936 := by
  rw [cut_inverse, smul_mulVec, dotProduct_smul, smul_eq_mul, cast_quad, cut_adj.2]
  norm_num

/-- **The pinned variance**: `⟨O²⟩ = (83/6)·oᵀK_pin⁻¹o = 1538903/599887`. -/
theorem pin_variance :
    (83 / 6 : ℚ) * (((Int.castRingHom ℚ) ∘ o) ⬝ᵥ ((Kpin.map (Int.castRingHom ℚ))⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ o))) =
      1538903 / 599887 := by
  rw [pin_inverse, smul_mulVec, dotProduct_smul, smul_eq_mul, cast_quad, pin_adj.2]
  norm_num

end RH.ThesisCh11.Gaussian
