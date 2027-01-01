import Mathlib
import Vendor.Whole.Nov20.LevelJoin.HeckeTwoTrace
import Vendor.Whole.Dec30.OneRule.GoldenPlane
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167

/-!
# Thesis chapter 4 (September text): five items Tom marked "very very important" (12-31)

Each with the chapter's physical reading next to the mathematics; the reading is the chapter's identification, the mathematics is
proved here.

1. **The seven-level Fricke trace sums** (§4.1.3b). On the tree's level certificates (`RH.FillM8.c23 … c263`, with their
   Frobenius `fr`, the Atkin–Lehner involution acting on the supersingular cells) and a new certificate `c349` built here from the
   2-isogeny network (`c349_good`), the trace of `T₂` splits by the sign of `fr` level by level (`fricke_traces`): the sums over
   `23, 67, 107, 167, 197, 263, 349` are `28` on `+1` and `−14` on `−1`, total `14 = genus X₀(167)` (`fricke_sums`).
   *Reading (chapter):* the `+1` sector is time-symmetric, the `−1` sector carries the reversible time-odd modes, and the total
   is `dim G₂`. **The chapter prints 42 and −28.** Its own note says the signs depend on the convention for `W`; with the
   Frobenius convention of the tree's certificates the split is 28/−14, with the same total 14. Which convention gives 42/−28 is
   left to Tom (`dag/plans/2026-12-31_thesis_ch4_lean_todo.md`, item 145).
2. **The exact golden eigenvectors over `ℚ(√5)`** (seam (xi)). `v_{1/φ} = e₄ − e₆ − (1/φ)(e₇ − e₈)` and
   `v_{−φ} = e₄ − e₆ + φ(e₇ − e₈)` are eigenvectors of `B₂(167)` with eigenvalues `1/φ` and `−φ` (`golden_eigenvectors`, from the
   tree's `RH.OneRule.brandt_wave`); they are zero on the CM cells `0, 11, 12, 14` and carry `±1/φ`, `∓φ` on cells `7, 8`
   (`golden_vector_entries`). *Reading:* the time-odd pair lives on four cells, away from every CM cosmology, and its `±φ`
   weights sit on the ends of the one triangle edge the Ricci flow kills.
3. **The `q = 7` channel stress** (§4.5.2b). `T = (aaᵀ + bbᵀ)/9` with `a = e₂ + e₅ + e₁₀ + e₁₃ + e₁₄`, `b = e₁ + e₃ + e₁₃ + e₁₄`:
   trace `1`, diagonal `(0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2)/9`, positive, invariant under the Fricke `(4 6)(7 8)`
   (`channel_stress`). *Reading:* a normalized stress on the fifteen cells for the gravity channel, unchanged by the sheet flip;
   the chapter's test shows it is not a pointwise Einstein source on the undeformed graph.
4. **The colour Markov chain on the Miller planes** (§4.6.8). From the inter-plane edge counts `6, 5, 5`
   (`Spectrum167.miller_edges`): `T = [[0, 6/11, 5/11], [6/11, 0, 5/11], [1/2, 1/2, 0]]` has stationary law `(11, 11, 10)/32`
   and eigenvalues `1, −6/11, −5/11` (`colour_chain`), so its gap is `1 − (−5/11) = 16/11 = 1.4545…` and the mixing time
   `11/16 = β₀/σ₁²`, the chapter's numbers exactly. *Reading:* colour equilibrates faster than the full vacuum; the coarse
   second law needs only the colouring.
5. **The eigenvalue bound `|λ| ≤ 3`** (§4.5.6, Ward and Gershgorin). Every eigenvalue of `B₂(167)` has `|λ| ≤ 3`, with equality
   only for the photon `λ = 3` (`eigenvalue_bound`), from `charpoly_roots` and the placed roots. *Reading:* the photon saturates the
   walk budget (the lattice light speed); `H = 3I − B ⪰ 0` on the spectrum, the positivity the Krein quantization needs.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

noncomputable section

namespace RH.ThesisCh4

open Matrix Polynomial RH.FillM8

/-! ## 1. The seven-level Fricke trace sums -/

def c349 : RH.FillM8.BrandtCert 29 := ⟨RH.FillM8.mkMat 29 [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![11, 1, 10, 3, 8, 7, 23, 5, 4, 9, 2, 0, 28, 21, 22, 19, 16, 27, 26, 15, 20, 13, 14, 6, 24, 25, 18, 17, 12]⟩

/-- `c349` is a good Brandt certificate in the tree's sense (`RH.FillM8.BrandtCert.Good`): 29 cells, mass `(349 − 1)/2`,
row sums `3`, detailed balance, `fr` an involution preserving mass and `B`. -/
theorem c349_good : c349.Good 349 := by decide +kernel

/-- `Σ_i B_{i, fr(i)} = tr(B W)` for the Frobenius permutation `W`. -/
def trBW {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, c.B i (c.fr i)

/-- **Level by level**: `(tr T₂, tr(T₂W))` at 23, 67, 107, 167, 197, 263, 349. The `±1` traces are `(tr ± tr(T₂W))/2`. -/
theorem fricke_traces :
    (RH.LevelJoin.HeckeTwo.trB c23, trBW c23) = (2, 2) ∧ (RH.LevelJoin.HeckeTwo.trB c67, trBW c67) = (1, 7) ∧
    (RH.LevelJoin.HeckeTwo.trB c107, trBW c107) = (1, 3) ∧ (RH.LevelJoin.HeckeTwo.trB c167, trBW c167) = (4, 6) ∧
    (RH.LevelJoin.HeckeTwo.trB c197, trBW c197) = (1, 5) ∧ (RH.LevelJoin.HeckeTwo.trB c263, trBW c263) = (2, 6) ∧
    (RH.LevelJoin.HeckeTwo.trB c349, trBW c349) = (3, 13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The sums over the seven levels**: `Σ tr T₂ = 14`, `Σ tr(T₂W) = 42`, so `Σ tr(T₂|W = +1) = 28` and
`Σ tr(T₂|W = −1) = −14`. -/
theorem fricke_sums :
    (2 + 1 + 1 + 4 + 1 + 2 + 3 : ℤ) = 14 ∧ (2 + 7 + 3 + 6 + 5 + 6 + 13 : ℤ) = 42 ∧ (14 + 42 : ℤ) / 2 = 28 ∧
      (14 - 42 : ℤ) / 2 = -14 := by norm_num

/-! ## 2. The exact golden eigenvectors -/

open RH.OneRule RH.Connect.BrandtGolden Real

/-- **The golden eigenvectors over `ℚ(√5)`**: `wave(1/φ)` has eigenvalue `1/φ` and `wave(−φ)` eigenvalue `−φ`. -/
theorem golden_eigenvectors :
    matR brandt167 *ᵥ wave goldenRatio⁻¹ = goldenRatio⁻¹ • wave goldenRatio⁻¹ ∧
      matR brandt167 *ᵥ wave (-goldenRatio) = (-goldenRatio) • wave (-goldenRatio) := by
  constructor
  · apply brandt_wave
    rw [inv_goldenRatio, goldenConj]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  · apply brandt_wave
    rw [neg_sq, goldenRatio_sq]; ring

/-- **The entries**: zero on the CM cells `0, 11, 12, 14`; `1, −1` on cells `4, 6`; `−λ, λ` on cells `7, 8`. -/
theorem golden_vector_entries (lam : ℝ) :
    wave lam 0 = 0 ∧ wave lam 11 = 0 ∧ wave lam 12 = 0 ∧ wave lam 14 = 0 ∧ wave lam 4 = 1 ∧ wave lam 6 = -1 ∧
      wave lam 7 = -lam ∧ wave lam 8 = lam := by
  simp [wave, toR, gold1, gold2]

/-! ## 3. The `q = 7` channel stress -/

def chA : Fin 15 → ℤ := ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1]
def chB : Fin 15 → ℤ := ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- Nine times the channel stress, `aaᵀ + bbᵀ`. -/
def stress9 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.vecMulVec chA chA + Matrix.vecMulVec chB chB

/-- **The channel stress**: trace `9/9 = 1`, the diagonal `(0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2)/9`, positive, and
invariant under the Fricke `(4 6)(7 8)`. -/
theorem channel_stress :
    stress9.trace = 9 ∧ (fun i => stress9 i i) = ![0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2] ∧
      (∀ v : Fin 15 → ℤ, 0 ≤ v ⬝ᵥ (stress9 *ᵥ v)) ∧
      (Finset.univ.filter fun e : Fin 15 × Fin 15 => stress9 (frob167 e.1) (frob167 e.2) ≠ stress9 e.1 e.2) = ∅ := by
  refine ⟨by decide +kernel, by decide +kernel, fun v => ?_, by decide +kernel⟩
  have : v ⬝ᵥ (stress9 *ᵥ v) = (chA ⬝ᵥ v) ^ 2 + (chB ⬝ᵥ v) ^ 2 := by
    simp only [stress9, Matrix.add_mulVec, dotProduct_add, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v]
    rw [add_dotProduct, op_smul_eq_smul, op_smul_eq_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [this]; positivity

/-! ## 4. The colour Markov chain -/

/-- The colour chain from the inter-plane edges `6, 5, 5`. -/
def colourT : Matrix (Fin 3) (Fin 3) ℚ := !![0, 6/11, 5/11; 6/11, 0, 5/11; 1/2, 1/2, 0]

/-- **Stationary law `(11, 11, 10)/32`, eigenvalues `1, −6/11, −5/11`**: gap `16/11`, mixing time `11/16`. -/
theorem colour_chain :
    ![11/32, 11/32, 10/32] ᵥ* colourT = ![11/32, 11/32, 10/32] ∧
      colourT *ᵥ ![1, 1, 1] = ![1, 1, 1] ∧ colourT *ᵥ ![1, -1, 0] = (-6/11 : ℚ) • ![1, -1, 0] ∧
      colourT *ᵥ ![5, 5, -11] = (-5/11 : ℚ) • ![5, 5, -11] ∧ (1 : ℚ) - (-5/11) = 16/11 ∧ (1 : ℚ) / (16/11) = 11/16 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;>
    (ext i; fin_cases i <;> simp [colourT, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)

/-! ## 5. The eigenvalue bound -/

/-- **Every eigenvalue of `B₂(167)` has `|λ| ≤ 3`, with equality only at the photon `λ = 3`.** -/
theorem eigenvalue_bound : ∀ t ∈ BR.charpoly.roots, |t| ≤ 3 ∧ (|t| = 3 → t = 3) := by
  obtain ⟨x, -, hx, -, -, -, -, h3⟩ := qb_roots_eq
  have s5 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s0 := Real.sqrt_nonneg 5
  intro t ht
  rw [charpoly_roots, hx] at ht
  simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at ht
  rcases ht with (rfl | rfl | rfl) | ⟨i, rfl⟩
  · norm_num
  · have : |gp| < 3 := by unfold gp; rw [abs_lt]; constructor <;> linarith
    exact ⟨this.le, fun h => by linarith⟩
  · have : |gm| < 3 := by unfold gm; rw [abs_lt]; constructor <;> linarith
    exact ⟨this.le, fun h => by linarith⟩
  · exact ⟨(h3 i).le, fun h => by linarith [h3 i]⟩

end RH.ThesisCh4
