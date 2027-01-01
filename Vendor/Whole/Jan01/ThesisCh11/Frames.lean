import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.Substrate
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text), §11.5.2f–h and §11.6.3: the frames

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c`, receipts 188–191 and §11.6.3. Work list
`dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 101–107, 112–114, 133–135, 140–143.

* **The magic-angle transverse frame** (§11.5.2f). `tᵢ = Q₁₁₁eᵢ` (integer form `3tᵢ`): `∑ tᵢ = 0`, `|tᵢ|² = 2/3`, `tᵢ·tⱼ = −1/3`
  (120°), and the tight frame `∑ tᵢtᵢᵀ = Q₁₁₁` (`transverse_frame`). For any tight frame `∑ cᵢcᵢᵀ = I₂` and operators
  `Oᵢ = (cᵢ)₁Z + (cᵢ)₂X`, `∑ Δ_{Oᵢ}ᵀΔ_{Oᵢ} = Δ_ZᵀΔ_Z + Δ_XᵀΔ_X` (`frame_generates`, with `delta_linear`): the three spin/colour
  projections generate both golden mismatch channels.
* **`S₃` fixes the coupling** (§11.5.2g): a 3 × 3 coupling invariant under every permutation is `κI + η𝟏𝟏ᵀ` (`s3_coupling`). The
  polar factor `S = G^{1/2}` of `G = [[2, −1], [−1, 2]]` is explicit, `S² = G`, `det S = √3` (`polar_factor`); `XXᵀ = G⁻¹` and
  `Y = SX` has `YYᵀ = I`, `YᵀY = XᵀGX` with diagonal `2/3` (`polar_columns`).
* **The `A₂` hexagon** (§11.5.2h): `⅙∑_{i≠j}(eⱼ − eᵢ)(eⱼ − eᵢ)ᵀ = Q₁₁₁` (`hexagon_frame`), the colour Laplacian
  `I − P_colour = (3/2)Q₁₁₁` (`colour_laplacian`, on the tree's `Pcol`), and the winding energies `2 − 2cos(πk/3) = 0, 1, 3, 4`
  with `E(6 − k) = E(k)` (`hexagon_energies`).
* **The FCC frame** (§11.6.3): the tree's `∑ vvᵀ = 8I` on the twelve `(±1, ±1, 0)` (`fcc_tight_frame`, i.e. `∑ n̂n̂ᵀ = 4I`), with
  `∑ v = 0` (`fcc_first_moment`) and the transverse `∑(|v|²I − vvᵀ) = 16I`, i.e. `∑(I − n̂n̂ᵀ) = 8I` (`fcc_transverse`).
* The integer cancellation `dσ₁/Z_A = 1`, the Laplacian coefficient `σ₁/(2Z_A) = 1/6`, the transverse `8/24 = 1/3`, the ratio
  `8/4 = q`, `28 = σ₁b` (`cancellation`); `Cl(1,3)` grades `1, 4, 6, 4, 1`, `16 = 2⁴`, `12 = 4 + 6 + 2` (`clifford_grades`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11.Frames

open Matrix Real
open scoped Kronecker

/-! ## The magic-angle transverse frame -/

/-- `3tᵢ = 3eᵢ − (1, 1, 1)`. -/
def T3 (i : Fin 3) : Fin 3 → ℤ := fun k => if k = i then 2 else -1

/-- The all-ones matrix `𝟏𝟏ᵀ`. -/
def J3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ => 1

/-- **The transverse tight frame** (integer form): `∑ 3tᵢ = 0`, `|3tᵢ|² = 6`, `3tᵢ·3tⱼ = −3`, and `∑ (3tᵢ)(3tᵢ)ᵀ = 3(3I − J)`,
i.e. `|tᵢ|² = 2/3`, `tᵢ·tⱼ = −1/3` (120°) and `∑ tᵢtᵢᵀ = I − J/3 = Q₁₁₁`. -/
theorem transverse_frame : (∑ i, T3 i = 0) ∧ (∀ i, T3 i ⬝ᵥ T3 i = 6) ∧ (∀ i j, i ≠ j → T3 i ⬝ᵥ T3 j = -3) ∧
    ∑ i, vecMulVec (T3 i) (T3 i) = 3 • (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - J3) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The gluing residual is linear in the operator: `Δ_{aZ + bX} = aΔ_Z + bΔ_X`. -/
theorem delta_linear {α : Type*} [CommRing α] {m : Type*} [Fintype m] [DecidableEq m] (Z X : Matrix m m α) (a b : α) :
    (a • Z + b • X) ⊗ₖ (1 : Matrix m m α) - (1 : Matrix m m α) ⊗ₖ (a • Z + b • X)ᵀ =
      a • (Z ⊗ₖ (1 : Matrix m m α) - (1 : Matrix m m α) ⊗ₖ Zᵀ) + b • (X ⊗ₖ (1 : Matrix m m α) - (1 : Matrix m m α) ⊗ₖ Xᵀ) := by
  simp only [transpose_add, transpose_smul, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul]
  module

/-- **A tight frame generates both channels**: if `∑ aᵢ² = ∑ bᵢ² = 1` and `∑ aᵢbᵢ = 0`, then
`∑ (aᵢM + bᵢN)ᵀ(aᵢM + bᵢN) = MᵀM + NᵀN`; with `M = Δ_Z`, `N = Δ_X` and `delta_linear` this is `∑ ½Δ_{Oᵢ}ᵀΔ_{Oᵢ} = H_sync`. -/
theorem frame_generates {α : Type*} [CommRing α] {m : Type*} [Fintype m] (M N : Matrix m m α) (a b : Fin 3 → α)
    (haa : ∑ i, a i ^ 2 = 1) (hbb : ∑ i, b i ^ 2 = 1) (hab : ∑ i, a i * b i = 0) :
    ∑ i, (a i • M + b i • N)ᵀ * (a i • M + b i • N) = Mᵀ * M + Nᵀ * N := by
  have key : ∀ i, (a i • M + b i • N)ᵀ * (a i • M + b i • N) =
      (a i ^ 2) • (Mᵀ * M) + (a i * b i) • (Mᵀ * N + Nᵀ * M) + (b i ^ 2) • (Nᵀ * N) := by
    intro i
    simp only [transpose_add, transpose_smul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    module
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul, ← Finset.sum_smul, haa, hbb, hab]
  simp

/-! ## `S₃` and the polar map -/

/-- **`S₃` forces equal stiffness**: a coupling with `PᵀCP = C` for every permutation is `κI + η𝟏𝟏ᵀ`. -/
theorem s3_coupling (C : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ σ : Equiv.Perm (Fin 3), C.submatrix σ σ = C) :
    C = (C 0 0 - C 0 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C 0 1 • Matrix.of (fun _ _ => (1 : ℝ)) := by
  have e : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), C (σ i) (σ j) = C i j := fun σ i j => by
    have := congrFun (congrFun (h σ) i) j; simpa [submatrix] using this
  have c11 := e (Equiv.swap 0 1) 0 0
  have c22 := e (Equiv.swap 0 2) 0 0
  have c10 := e (Equiv.swap 0 1) 0 1
  have c02 := e (Equiv.swap 1 2) 0 1
  have c21 := e (Equiv.swap 0 2) 0 1
  have c12 := e (Equiv.swap 0 1) 0 2
  have c20 := e (Equiv.swap 0 2) 0 2
  simp [Equiv.swap_apply_def] at c11 c22 c10 c02 c21 c12 c20
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> linarith

/-- The Gram matrix of `u = (1, −1, 0)`, `v = (0, 1, −1)`. -/
def G : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

/-- The positive polar factor `S = G^{1/2}`. -/
noncomputable def S : Matrix (Fin 2) (Fin 2) ℝ := !![(1 + √3) / 2, (1 - √3) / 2; (1 - √3) / 2, (1 + √3) / 2]

/-- **The polar factor**: `S² = G`, `Sᵀ = S`, `det S = √3 > 0`. -/
theorem polar_factor : S * S = G ∧ Sᵀ = S ∧ S.det = √3 ∧ 0 < √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, by positivity⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [h3]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · rw [Matrix.det_fin_two]; simp [S]; ring

/-- The projected geometric coordinate columns. -/
noncomputable def Xc : Matrix (Fin 2) (Fin 3) ℝ := !![2 / 3, -1 / 3, -1 / 3; 1 / 3, 1 / 3, -2 / 3]

/-- **The normalised columns**: `G(XXᵀ) = I`, `Y = SX` has `YYᵀ = I`, and `YᵀY = XᵀGX` with diagonal `2/3`. -/
theorem polar_columns : G * (Xc * Xcᵀ) = 1 ∧ (S * Xc) * (S * Xc)ᵀ = 1 ∧ (S * Xc)ᵀ * (S * Xc) = Xcᵀ * G * Xc ∧
    ∀ i, (Xcᵀ * G * Xc) i i = 2 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hSS, hST, -, -⟩ := polar_factor
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Xc, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.vecMul, dotProduct] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Xc, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring_nf <;> linarith [h3]
  · rw [transpose_mul, hST, Matrix.mul_assoc, ← Matrix.mul_assoc S S, hSS, ← Matrix.mul_assoc]
  · intro i
    fin_cases i <;>
      simp [G, Xc, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.vecMul, dotProduct] <;> norm_num

/-! ## The `A₂` hexagon and the colour walk -/

/-- The directed colour change `eⱼ − eᵢ`. -/
def dv (i j : Fin 3) : Fin 3 → ℤ := Pi.single j 1 - Pi.single i 1

/-- **The hexagon frame**: `∑_{i≠j}(eⱼ − eᵢ)(eⱼ − eᵢ)ᵀ = 6Q₁₁₁ = 2(3I − J)`; each of the six directed changes has `|eⱼ − eᵢ|² = 2`. -/
theorem hexagon_frame :
    ∑ p ∈ (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2), vecMulVec (dv p.1 p.2) (dv p.1 p.2) =
      2 • (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - J3) ∧
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).card = 6 ∧
    ∀ i j : Fin 3, i ≠ j → dv i j ⬝ᵥ dv i j = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **The colour Laplacian** `I − P_colour = (3/2)Q₁₁₁`, on the tree's 50/50 hop `Pcol`. -/
theorem colour_laplacian :
    1 - RH.ThesisCh4.Pcol = (3 / 2 : ℝ) • (1 - (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 => (1 : ℝ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RH.ThesisCh4.Pcol, Matrix.one_apply] <;> norm_num

/-- **The winding energies** `E_k = 2 − 2cos(πk/3)`: `0, 1, 3, 4` at `k = 0, 1, 2, 3`, and `E_{6−k} = E_k`. -/
theorem hexagon_energies :
    2 - 2 * cos (π * 0 / 3) = 0 ∧ 2 - 2 * cos (π * 1 / 3) = 1 ∧ 2 - 2 * cos (π * 2 / 3) = 3 ∧
      2 - 2 * cos (π * 3 / 3) = 4 ∧ ∀ k : ℝ, cos (π * (6 - k) / 3) = cos (π * k / 3) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [show π * 1 / 3 = π / 3 by ring, Real.cos_pi_div_three]; norm_num
  · rw [show π * 2 / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [show π * 3 / 3 = π by ring, Real.cos_pi]; norm_num
  · intro k
    rw [show π * (6 - k) / 3 = 2 * π - π * k / 3 by ring, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring

/-! ## The FCC frame -/

/-- The FCC nearest-neighbour shell `{v ∈ {−1, 0, 1}³ : |v|² = 2}`: the tree's `RH.Thesis.Framework.Substrate.fccShell`, the same
definition (the tree's file is not imported here, to keep this module's load small). The tree proves on it the tight frame
`∑ vᵢvⱼ = 8δᵢⱼ` (`RH.Thesis.Framework.Substrate.fcc_tight_frame`), i.e. `∑ n̂n̂ᵀ = 4I₃ = σ₁I₃`. -/
def fccShell : Finset (Fin 3 → ℤ) :=
  (Finset.univ.image fun f : Fin 3 → Fin 3 => fun i => ((f i : ℕ) : ℤ) - 1).filter fun v => v ⬝ᵥ v = 2

/-- **The first moment vanishes**: `∑ v = 0` over the twelve FCC neighbours (centrosymmetric). -/
theorem fcc_first_moment : ∑ v ∈ fccShell, v = 0 := by decide +kernel

/-- **The transverse frame**: `∑ (|v|² δᵢⱼ − vᵢvⱼ) = 16 δᵢⱼ` on the twelve `(±1, ±1, 0)`, i.e. `∑ (I − n̂n̂ᵀ) = 8I₃ = rank(E₈) I₃`;
with the tree's `fcc_tight_frame` the longitudinal `4` and transverse `8` add to `Z_A = 12`. -/
theorem fcc_transverse : fccShell.card = 12 ∧
    ∀ i j : Fin 3, ∑ v ∈ fccShell, ((if i = j then v ⬝ᵥ v else 0) - v i * v j) = if i = j then 16 else 0 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **The cancellation** `dσ₁/Z_A = 3·4/12 = 1`; the Schrödinger coefficient `σ₁/(2Z_A) = 1/(2d) = 1/6`; the Maxwell coefficient
`rank E₈/(2Z_A) = 1/3`; the ratio `(Z_A − σ₁)/σ₁ = 2 = q`; the first Legendre gap `28 = σ₁b`. -/
theorem cancellation : (3 : ℚ) * 4 / 12 = 1 ∧ (4 : ℚ) / (2 * 12) = 1 / (2 * 3) ∧ (1 : ℚ) / (2 * 3) = 1 / 6 ∧
    (8 : ℚ) / (2 * 12) = 1 / 3 ∧ ((12 : ℚ) - 4) / 4 = 2 ∧ (28 : ℕ) = 4 * 7 := by norm_num

/-- **The Clifford grades of `Cl(1,3)`**: `C(4, k) = 1, 4, 6, 4, 1`, total `16 = 2⁴`; and `Z_A = 12 = 4 + 6 + 2`. -/
theorem clifford_grades : (List.range 5).map (Nat.choose 4) = [1, 4, 6, 4, 1] ∧
    ∑ k ∈ Finset.range 5, Nat.choose 4 k = 2 ^ 4 ∧ (12 : ℕ) = 4 + 6 + 2 := by
  refine ⟨by decide, by decide, by decide⟩

end RH.ThesisCh11.Frames
