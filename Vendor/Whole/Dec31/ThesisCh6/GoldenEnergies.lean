import Mathlib
import Vendor.Nov01.E8Arithmetic
import Vendor.Whole.Dec31.ThesisCh6.Quick
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text), §6.4.5, receipt 177: the golden squares select the corner table — given the two depth values

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`). These energies are candidate selection rules for the
corner table (§6.4.2); they do not use α. Items 99, 100, 106 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`.

**The two golden operators, as the chapter builds them (receipt 177).**
* **The explicit fold** `R` (4 × 8, entries `0, ±1, φ, φ², 1/φ`; `F`, with `φ² = φ + 1`, `1/φ = φ − 1` written out):
  `M_R = √5·RᵀR/(5 + √5) − φI` equals `((φ − 1)/2)RᵀR − φI` (the scalar `√5/(5 + √5) = (φ − 1)/2`, `chapter_fold`) and is the
  **rational** matrix `MR` (`fold_op`); `RRᵀ = (5 + √5)I` (`fold_rows`). This is the chapter's own `R`, not Moxness's `foldMat`
  (`ThesisCh4.FoldShells` has that one).
* **The Coxeter element** `C = s₁ ⋯ s₈`, the product of the reflections in the chapter's eight simple roots (`Cox`, `cox_eq`), is
  orthogonal, `C³⁰ = 1` (`cox_orthogonal`), and `M_C = C⁶ + C⁻⁶ = C⁶ + (Cᵀ)⁶` is the rational matrix `MC` (`golden_cox`).
  **Joined to the tree's `coxE8`**: the matrix `S` (columns: a basis of E₈ roots) has `SᵀS = cartanE8` and `C·S = S·coxE8`
  (`cox_conj_tree`), so `M_C·S = S·goldE8`, the tree's golden operator (`RH.Connect.E8Arithmetic.goldE8`, `= coxE8⁶ + coxE8²⁴`):
  `M_C` is `goldE8` written in orthonormal coordinates.
* Both are symmetric with `M² + M − I = 0` (`golden_fold`, `golden_cox`), so `(3I − M)² = 10I − 7M`, `(4I + M)² = 17I + 7M`, their
  sum `27I`, and the Ward pair `(3I − M)² + (8I + M)² = 75I + 8M` (`squares`).

**The energies as quadratic forms on the corner family** `c = c* + k(a, b)` (`ThesisCh6.Digits.corner_kernel`; `c*` at
`(a, b) = (0, 0)`), each an exact polynomial in `(a, b)` (`energy_*`). Then on the 40 consistent slot placements
(`Quick.place_iff`, `place_counts`):
* **Item 99.** `|(3I − M)c|²` has `c*` as its unique minimum: `233722` (fold), next `313570`; `394092` (Coxeter), next `450000`
  (`fold_square_selects`, `cox_square_selects`). The fold's mixed energy `|(3I − M)c|² + t|(4I + M)c|²` selects `c*` exactly for
  `0 < t < 919/82` (`fold_mixed_selects`, sharp: `fold_mixed_sharp`); for Coxeter both squares select `c*` separately, so every
  `t > 0` does (`cox_mixed_selects`).
* **Item 106.** The Ward-corrected pair `75I + 8M` still selects `c*` in both realisations: `1842092` (next `2132072`) and
  `1658812` (next `1972216`) (`ward_selects`).
* **Item 100, the corner-only control.** Dropping the two depth values leaves the 7,645 balanced vectors
  (`DigitStructure.balanced_iff`, `balanced_count`); on them **neither energy is minimised at `c*`**: `(a, b) = (4, −23)` is balanced
  with fold energy `200420 < 233722`, `(16, −24)` with Coxeter energy `367676 < 394092`, `(12, −30)` with the Coxeter conjugate
  square `213588 < 264816`, and the tree's `smaller_norm` has `(12, −27)` with `|c|² = 21650 < 24404` (`corner_only_control`).

**Plainly.** Given the six corner values and the two depth values `−97, −26` in unprescribed slots, each golden square (fold
and Coxeter) and each Ward pair selects `c*` and its slots `(5, 8)`, without α. Given the corners alone, none of them does. The
depth values are what selects.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh6.GoldenEnergies

open Matrix RH.AlphaDigits RH.ThesisCh6.Digits RH.ThesisCh6.DigitStructure RH.ThesisCh6.Quick

local notation "φ" => Real.goldenRatio

/-! ## The explicit fold -/

/-- The chapter's fold `R` (receipt 177), with `φ² = φ + 1` and `1/φ = φ − 1`. -/
noncomputable def F : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, φ, 0, -1, φ, 0, 0, 0; φ, 0, 1, φ, 0, -1, 0, 0; 0, 1, φ, 0, -1, φ, 0, 0; 0, 0, 0, 0, 0, 0, φ + 1, φ - 1]

theorem F_entries : φ ^ 2 = φ + 1 ∧ 1 / φ = φ - 1 := by
  refine ⟨Real.goldenRatio_sq, ?_⟩
  rw [one_div, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

/-- The fold operator, rational. -/
def MR : Matrix (Fin 8) (Fin 8) ℚ :=
  !![-1/2, 1/2, 1/2, 1/2, 1/2, -1/2, 0, 0; 1/2, -1/2, 1/2, -1/2, 1/2, 1/2, 0, 0;
     1/2, 1/2, -1/2, 1/2, -1/2, 1/2, 0, 0; 1/2, -1/2, 1/2, -1/2, -1/2, -1/2, 0, 0;
     1/2, 1/2, -1/2, -1/2, -1/2, -1/2, 0, 0; -1/2, 1/2, 1/2, -1/2, -1/2, -1/2, 0, 0;
     0, 0, 0, 0, 0, 0, 1/2, 1/2; 0, 0, 0, 0, 0, 0, 1/2, -3/2]

theorem sqrt5_facts : Real.sqrt 5 ^ 2 = 5 ∧ Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 ∧ Real.sqrt 5 ^ 4 = 25 := by
  have h2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨h2, by rw [pow_succ, h2], by rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, h2]; norm_num⟩

theorem fold_op : ((φ - 1) / 2) • (Fᵀ * F) - φ • (1 : Matrix (Fin 8) (Fin 8) ℝ) = MR.map (Rat.cast) := by
  obtain ⟨h2, h3, h4⟩ := sqrt5_facts
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F, MR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [h2, h3, h4] <;> ring_nf

theorem fold_rows : F * Fᵀ = (5 + Real.sqrt 5) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  obtain ⟨h2, h3, h4⟩ := sqrt5_facts
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring_nf <;>
    simp only [h2, h3, h4] <;> ring_nf

/-- **The chapter's definition** `M_R = √5·RᵀR/(5 + √5) − φI` is `((φ − 1)/2)RᵀR − φI`, hence `MR`. -/
theorem chapter_fold :
    Real.sqrt 5 • ((5 + Real.sqrt 5)⁻¹ • (Fᵀ * F)) - φ • (1 : Matrix (Fin 8) (Fin 8) ℝ) = MR.map (Rat.cast) := by
  rw [← fold_op, smul_smul]
  congr 2
  have h2 := sqrt5_facts.1
  have hp : 0 < 5 + Real.sqrt 5 := by positivity
  field_simp
  nlinarith

theorem golden_fold : MR * MR + MR = 1 ∧ MRᵀ = MR := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! ## The Coxeter element -/

/-- The reflection in a vector of squared length 2. -/
def refl (v : Fin 8 → ℚ) : Matrix (Fin 8) (Fin 8) ℚ := 1 - Matrix.vecMulVec v v

/-- The chapter's simple roots (receipt 177). -/
def sroot : Fin 8 → Fin 8 → ℚ :=
  ![![1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2], ![1, 1, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0, 0, 0], ![0, 0, 0, -1, 1, 0, 0, 0], ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0]]

/-- `C = s₁ s₂ ⋯ s₈`. -/
def Cox : Matrix (Fin 8) (Fin 8) ℚ :=
  refl (sroot 0) * refl (sroot 1) * refl (sroot 2) * refl (sroot 3) * refl (sroot 4) * refl (sroot 5) *
    refl (sroot 6) * refl (sroot 7)

theorem cox_eq : Cox = !![-3/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, -1/4; -1/4, -1/4, -1/4, -1/4, -1/4, -1/4, -3/4, 1/4; -1/4, 3/4, -1/4, -1/4, -1/4, -1/4, 1/4, 1/4; -1/4, -1/4, 3/4, -1/4, -1/4, -1/4, 1/4, 1/4; -1/4, -1/4, -1/4, 3/4, -1/4, -1/4, 1/4, 1/4; -1/4, -1/4, -1/4, -1/4, 3/4, -1/4, 1/4, 1/4; -1/4, -1/4, -1/4, -1/4, -1/4, 3/4, 1/4, 1/4; 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, -1/4, 3/4] := by decide +kernel

theorem cox_orthogonal : Coxᵀ * Cox = 1 ∧ Cox ^ 30 = 1 := by
  rw [cox_eq]; refine ⟨?_, ?_⟩ <;> decide +kernel

def MC : Matrix (Fin 8) (Fin 8) ℚ := !![-1/2, -1/2, 1/2, 0, -1/2, 1/2, -1/2, 0; -1/2, -1/2, 1/2, 0, 1/2, -1/2, -1/2, 0; 1/2, 1/2, -1/2, 0, 1/2, 1/2, -1/2, 0; 0, 0, 0, -3/2, 0, 0, 0, 1/2; -1/2, 1/2, 1/2, 0, -1/2, 1/2, 1/2, 0; 1/2, -1/2, 1/2, 0, 1/2, -1/2, 1/2, 0; -1/2, -1/2, -1/2, 0, 1/2, 1/2, -1/2, 0; 0, 0, 0, 1/2, 0, 0, 0, 1/2]

/-- **`M_C = C⁶ + C⁻⁶`** (`C⁻¹ = Cᵀ`), symmetric, with `M_C² + M_C = I`. -/
theorem golden_cox : Cox ^ 6 + Coxᵀ ^ 6 = MC ∧ MC * MC + MC = 1 ∧ MCᵀ = MC := by
  rw [cox_eq]; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Columns: a basis of E₈ roots with Gram matrix the tree's `cartanE8`. -/
def S : Matrix (Fin 8) (Fin 8) ℚ := !![-1, 0, 1/2, 0, 0, 0, 1/2, -1; 0, -1, 1/2, 0, 0, 0, 1/2, 0; -1, 0, 1/2, 0, 0, 0, -1/2, 1; 0, -1, -1/2, 1, 0, 0, -1/2, 0; 0, 0, 1/2, -1, 1, 0, -1/2, 0; 0, 0, 1/2, 0, -1, 1, -1/2, 0; 0, 0, 1/2, 0, 0, -1, 1/2, 0; 0, 0, -1/2, 0, 0, 0, 1/2, 0]

/-- **Joined to the tree's Coxeter element**: `SᵀS = cartanE8`, `C·S = S·coxE8`, `M_C·S = S·goldE8`. -/
theorem cox_conj_tree :
    Sᵀ * S = RH.Connect.E8Arithmetic.cartanE8.map (Int.cast) ∧
      Cox * S = S * RH.Connect.E8Arithmetic.coxE8.map (Int.cast) ∧
      MC * S = S * RH.Connect.E8Arithmetic.goldE8.map (Int.cast) := by
  rw [cox_eq]; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The squares**: `(3 − M)² = 10 − 7M`, `(4 + M)² = 17 + 7M`, sum `27`, and the Ward pair `75 + 8M`, for both operators. -/
theorem squares :
    (3 - MR) * (3 - MR) = 10 - 7 • MR ∧ (4 + MR) * (4 + MR) = 17 + 7 • MR ∧
      (3 - MR) * (3 - MR) + (4 + MR) * (4 + MR) = 27 ∧ (3 - MR) * (3 - MR) + (8 + MR) * (8 + MR) = 75 + 8 • MR ∧
    (3 - MC) * (3 - MC) = 10 - 7 • MC ∧ (4 + MC) * (4 + MC) = 17 + 7 • MC ∧
      (3 - MC) * (3 - MC) + (4 + MC) * (4 + MC) = 27 ∧ (3 - MC) * (3 - MC) + (8 + MC) * (8 + MC) = 75 + 8 • MC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The energies on the corner family -/

/-- The quadratic form `vᵀ(xI + yM)v` on the corner solution `c* + k(a, b)`. -/
def en (M : Matrix (Fin 8) (Fin 8) ℚ) (x y : ℚ) (a b : ℤ) : ℚ :=
  ∑ i, ∑ j, ((x • (1 : Matrix (Fin 8) (Fin 8) ℚ) + y • M) i j) * ((digits + kerVec a b) i : ℚ) * ((digits + kerVec a b) j : ℚ)

theorem energy_fold_square (a b : ℤ) : en MR 10 (-7) a b =
    74 * a ^ 2 + 66 * a * b + 74 * b ^ 2 + 958 * a + 3104 * b + 233722 := by
  simp [en, MR, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

theorem energy_fold_conj (a b : ℤ) : en MR 17 7 a b =
    88 * a ^ 2 + 150 * a * b + 88 * b ^ 2 + 986 * a + 3160 * b + 425186 := by
  simp [en, MR, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

theorem energy_fold_ward (a b : ℤ) : en MR 75 8 a b =
    434 * a ^ 2 + 616 * a * b + 434 * b ^ 2 + 5128 * a + 16504 * b + 1842092 := by
  simp [en, MR, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

theorem energy_cox_square (a b : ℤ) : en MC 10 (-7) a b =
    46 * a ^ 2 + 52 * a * b + 60 * b ^ 2 - 260 * a + 2026 * b + 394092 := by
  simp [en, MC, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

theorem energy_cox_conj (a b : ℤ) : en MC 17 7 a b =
    116 * a ^ 2 + 164 * a * b + 102 * b ^ 2 + 2204 * a + 4238 * b + 264816 := by
  simp [en, MC, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

theorem energy_cox_ward (a b : ℤ) : en MC 75 8 a b =
    466 * a ^ 2 + 632 * a * b + 450 * b ^ 2 + 6520 * a + 17736 * b + 1658812 := by
  simp [en, MC, digits, kerVec, Fin.sum_univ_eight, Matrix.one_apply]; ring

/-- An integer quadratic `A a² + B ab + C b² + D a + E b + K` on a placement solution (`0` if none). -/
def qv (A B C D E K : ℤ) : Option (ℤ × ℤ) → ℤ
  | none => 0
  | some (a, b) => A * a ^ 2 + B * a * b + C * b ^ 2 + D * a + E * b + K

abbrev fold1 := qv 74 66 74 958 3104 233722
abbrev fold2 := qv 88 150 88 986 3160 425186
abbrev foldW := qv 434 616 434 5128 16504 1842092
abbrev cox1 := qv 46 52 60 (-260) 2026 394092
abbrev cox2 := qv 116 164 102 2204 4238 264816
abbrev coxW := qv 466 632 450 6520 17736 1658812

/-- **Item 99, the fold**: on the 40 placements `|(3I − M_R)c|²` is least at `(5, 8)`, `233722`, the next `313570` at `(5, 4)`. -/
theorem fold_square_selects :
    fold1 (placeSol 4 7) = 233722 ∧ fold1 (placeSol 4 3) = 313570 ∧
      ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) → 313570 ≤ fold1 (placeSol p.1 p.2) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Item 99, Coxeter**: `394092` at `(5, 8)`, next `450000`. -/
theorem cox_square_selects :
    cox1 (placeSol 4 7) = 394092 ∧ cox1 (placeSol 4 3) = 450000 ∧
      ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) → 450000 ≤ cox1 (placeSol p.1 p.2) := by
  refine ⟨by decide, by decide, by decide⟩

/-- The integer criterion for the fold's mixed energy: every other placement has `Δ₁ > 0` and `82Δ₁ + 919Δ₂ ≥ 0`. -/
theorem fold_mixed_criterion :
    ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) →
      0 < fold1 (placeSol p.1 p.2) - 233722 ∧
        0 ≤ 82 * (fold1 (placeSol p.1 p.2) - 233722) + 919 * (fold2 (placeSol p.1 p.2) - 425186) := by
  decide

/-- **The mixed energy selects `c*` for `0 < t < 919/82`.** -/
theorem fold_mixed_selects (t : ℚ) (ht0 : 0 < t) (ht : t < 919 / 82) :
    ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) →
      (233722 : ℚ) + t * 425186 < fold1 (placeSol p.1 p.2) + t * fold2 (placeSol p.1 p.2) := by
  intro p hp hs hne
  obtain ⟨h1, h2⟩ := fold_mixed_criterion p hp hs hne
  have h1' : (0 : ℚ) < (fold1 (placeSol p.1 p.2) : ℚ) - 233722 := by exact_mod_cast h1
  have h2' : (0 : ℚ) ≤ 82 * ((fold1 (placeSol p.1 p.2) : ℚ) - 233722) +
      919 * ((fold2 (placeSol p.1 p.2) : ℚ) - 425186) := by exact_mod_cast h2
  by_cases hd : (0 : ℚ) ≤ (fold2 (placeSol p.1 p.2) : ℚ) - 425186
  · nlinarith
  · push_neg at hd
    nlinarith

/-- **Sharp**: at `(8, 5)` (0-indexed `(7, 4)`) `82Δ₁ + 919Δ₂ = 0`, so at `t = 919/82` the two tie. -/
theorem fold_mixed_sharp :
    82 * (fold1 (placeSol 7 4) - 233722) + 919 * (fold2 (placeSol 7 4) - 425186) = 0 := by decide

/-- **Coxeter**: both squares separately put `c*` strictly first, so every positive weight does. -/
theorem cox_mixed_selects :
    ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) →
      394092 < cox1 (placeSol p.1 p.2) ∧ 264816 < cox2 (placeSol p.1 p.2) := by
  decide

/-- **Item 106, the Ward pair** `75I + 8M` still selects `c*` in both realisations. -/
theorem ward_selects :
    foldW (placeSol 4 7) = 1842092 ∧ coxW (placeSol 4 7) = 1658812 ∧
      ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) →
        2132072 ≤ foldW (placeSol p.1 p.2) ∧ 1972216 ≤ coxW (placeSol p.1 p.2) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Item 100, the corner-only control**: on the balanced corner vectors neither energy is least at `c*`. -/
theorem corner_only_control :
    Balanced (digits + kerVec 4 (-23)) ∧ en MR 10 (-7) 4 (-23) = 200420 ∧ en MR 10 (-7) 0 0 = 233722 ∧
    Balanced (digits + kerVec 16 (-24)) ∧ en MC 10 (-7) 16 (-24) = 367676 ∧ en MC 10 (-7) 0 0 = 394092 ∧
    Balanced (digits + kerVec 12 (-30)) ∧ en MC 17 7 12 (-30) = 213588 ∧ en MC 17 7 0 0 = 264816 ∧
    Balanced (digits + kerVec 12 (-27)) ∧ ∑ k, (digits + kerVec 12 (-27)) k ^ 2 = 21650 := by
  refine ⟨(balanced_iff _ _).mpr (by norm_num), by rw [energy_fold_square]; norm_num,
    by rw [energy_fold_square]; norm_num, (balanced_iff _ _).mpr (by norm_num), by rw [energy_cox_square]; norm_num,
    by rw [energy_cox_square]; norm_num, (balanced_iff _ _).mpr (by norm_num), by rw [energy_cox_conj]; norm_num,
    by rw [energy_cox_conj]; norm_num, smaller_norm.1, smaller_norm.2.1⟩

end RH.ThesisCh6.GoldenEnergies

#print axioms RH.ThesisCh6.GoldenEnergies.fold_op
#print axioms RH.ThesisCh6.GoldenEnergies.fold_rows
#print axioms RH.ThesisCh6.GoldenEnergies.chapter_fold
#print axioms RH.ThesisCh6.GoldenEnergies.golden_fold
#print axioms RH.ThesisCh6.GoldenEnergies.cox_orthogonal
#print axioms RH.ThesisCh6.GoldenEnergies.golden_cox
#print axioms RH.ThesisCh6.GoldenEnergies.cox_conj_tree
#print axioms RH.ThesisCh6.GoldenEnergies.squares
#print axioms RH.ThesisCh6.GoldenEnergies.energy_fold_square
#print axioms RH.ThesisCh6.GoldenEnergies.energy_cox_square
#print axioms RH.ThesisCh6.GoldenEnergies.fold_square_selects
#print axioms RH.ThesisCh6.GoldenEnergies.cox_square_selects
#print axioms RH.ThesisCh6.GoldenEnergies.fold_mixed_selects
#print axioms RH.ThesisCh6.GoldenEnergies.fold_mixed_sharp
#print axioms RH.ThesisCh6.GoldenEnergies.cox_mixed_selects
#print axioms RH.ThesisCh6.GoldenEnergies.ward_selects
#print axioms RH.ThesisCh6.GoldenEnergies.corner_only_control
