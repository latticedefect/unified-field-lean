import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text), §11.5.1 and §11.6.8e: the path integral's traces

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c` (25 September 2026). Work list
`dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 17, 18, 64–66, 71, 72, 181, 197–199, 201.

* **Two sequences of one operator.** The Ihara histories `N_m` (the coefficients of `−u d/du log det(I − uB + 2u²I)`) are the
  traces of `s_m = B s_{m−1} − 2 s_{m−2}`, `s₀ = 2I`, `s₁ = B`, because each pencil `1 − λu + 2u²` is `(1 − αu)(1 − βu)` with
  `α + β = λ`, `αβ = 2`. At 167 they are `4, −10, 10, −2, 24, 68, 144, 158` (`pencil_traces`). The spectral-action walk counts are the
  traces of `p_m = B p_{m−1} − 2 p_{m−2}`, `p₀ = I`: `15, 4, 20, 18, 38, 60, 144, 264` (`chebyshev_traces`).
* **The relation, corrected.** With the tailless walks `A₁ = B`, `A₂ = B² − 3I`, `A_m = B A_{m−1} − 2A_{m−2}`, one has
  `A_m = s_m + p_{m−2}` for every `m ≥ 2` in any ring (`tailless_split`). The chapter writes `Tr A_m = N_m + H[m = 2] + Tr p_{m−2}`:
  the term `H[m = 2]` counts `Tr p₀ = 15` twice (at `m = 2`: `Tr A₂ = 5 = −10 + 15`, `tailless_two`).
* `π₂ = (N₂ − N₁)/2 = −7` from the pencil, and `e − 7` with the prefactor `(1 − u²)^e` (`pencil_pi_two`); out-degrees sum to the odd
  `45` (`out_degree_sum`).
* `det(I − B) = 94 = (−2)·1·(−47)` from the characteristic polynomial (`det_one_sub`), and on the lepton domain `0 ≤ u < 1/3` every
  factor `1 − uλ` is positive (`factors_pos`).
* The change of variable `u = t/(1 + 2t²)`: `det((1 + 2t²)I − tB) = (1 + 2t²)^n det(I − uB)` (`change_of_variable`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11

open Matrix

local notation "B" => RH.Connect.BrandtGolden.brandt167

/-! ## The two recursions, in any ring -/

section Rec

variable {R : Type*} [Ring R] (x : R)

/-- `s₀ = 2`, `s₁ = x`, `s_{m+2} = x s_{m+1} − 2 s_m`: the Satake power sums `α^m + β^m`. -/
def sSeq : ℕ → R
  | 0 => 2
  | 1 => x
  | (m + 2) => x * sSeq (m + 1) - 2 * sSeq m

/-- `p₀ = 1`, `p₁ = x`, `p_{m+2} = x p_{m+1} − 2 p_m`: the non-backtracking walk polynomials. -/
def pSeq : ℕ → R
  | 0 => 1
  | 1 => x
  | (m + 2) => x * pSeq (m + 1) - 2 * pSeq m

/-- The tailless recursion: `A₀ = 0` (unused), `A₁ = x`, `A₂ = x² − 3`, `A_{m+3} = x A_{m+2} − 2 A_{m+1}`. -/
def aSeq : ℕ → R
  | 0 => 0
  | 1 => x
  | 2 => x * x - 3
  | (m + 3) => x * aSeq (m + 2) - 2 * aSeq (m + 1)

theorem sSeq_step (m : ℕ) : sSeq x (m + 2) = x * sSeq x (m + 1) - 2 * sSeq x m := rfl
theorem pSeq_step (m : ℕ) : pSeq x (m + 2) = x * pSeq x (m + 1) - 2 * pSeq x m := rfl
theorem aSeq_step (m : ℕ) : aSeq x (m + 3) = x * aSeq x (m + 2) - 2 * aSeq x (m + 1) := rfl

/-- **`A_{m+2} = s_{m+2} + p_m` for every `m`** (the corrected relation of §11.6.8e). -/
theorem tailless_split : ∀ m : ℕ, aSeq x (m + 2) = sSeq x (m + 2) + pSeq x m
  | 0 => by
    show x * x - 3 = (x * x - 2 * 2) + 1
    rw [sub_add]; norm_num
  | 1 => by
    show x * (x * x - 3) - 2 * x = (x * (x * x - 2 * 2) - 2 * x) + x
    noncomm_ring
  | (m + 2) => by
    have h1 : aSeq x (m + 3) = sSeq x (m + 3) + pSeq x (m + 1) := tailless_split (m + 1)
    have h0 : aSeq x (m + 2) = sSeq x (m + 2) + pSeq x m := tailless_split m
    calc aSeq x (m + 2 + 2) = x * aSeq x (m + 3) - 2 * aSeq x (m + 2) := aSeq_step x (m + 1)
      _ = x * (sSeq x (m + 3) + pSeq x (m + 1)) - 2 * (sSeq x (m + 2) + pSeq x m) := by rw [h1, h0]
      _ = (x * sSeq x (m + 3) - 2 * sSeq x (m + 2)) + (x * pSeq x (m + 1) - 2 * pSeq x m) := by noncomm_ring
      _ = sSeq x (m + 2 + 2) + pSeq x (m + 2) := by rw [sSeq_step x (m + 2), pSeq_step x m]

end Rec

/-! ## The traces at 167 -/

def S2 : Matrix (Fin 15) (Fin 15) ℤ := !![-1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0; 1, 0, 1, -1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, -1, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 2, 0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 2, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0; 0, 0, 0, 1, 1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 1; 0, 0, 0, 1, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, 1; 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 2, 0, 1; 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 1; 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, -1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, -1, 1; 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, -1]
def S3 : Matrix (Fin 15) (Fin 15) ℤ := !![-1, -2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0; -1, 2, 2, 0, 0, 2, 0, 1, 1, 0, 1, 0, 1, 0, 0; 1, 2, 0, 0, 1, 1, 1, 0, 0, 1, 0, -1, 2, 0, 1; 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 2, 0; 1, 0, 1, 0, 0, 0, 1, 3, -1, 1, 0, 0, 0, 1, 2; 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 1, 3, 1; 1, 0, 1, 0, 1, 0, 0, -1, 3, 1, 0, 0, 0, 1, 2; 0, 1, 0, 1, 3, 1, -1, 2, -1, 0, 2, 0, 0, -1, 2; 0, 1, 0, 1, -1, 1, 3, -1, 2, 0, 2, 0, 0, -1, 2; 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, -1, 0, 1, 1, 1; 0, 1, 0, 2, 0, -1, 0, 2, 2, -1, 1, 1, 2, 1, -1; 3, 0, -3, 3, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0; 0, 1, 2, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1; 0, 0, 0, 2, 1, 3, 1, -1, -1, 1, 1, 0, 0, 3, -1; 0, 0, 1, 0, 2, 1, 2, 2, 2, 1, -1, 0, 1, -1, -1]
def S4 : Matrix (Fin 15) (Fin 15) ℤ := !![-1, -2, 2, -2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 0, 0; -1, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1; 1, 2, -2, 2, 1, 2, 1, 1, 1, 2, 1, 0, 3, 1, 1; -1, 2, 2, 2, 1, -2, 1, 1, 1, 2, 1, 0, 1, 2, 4; 1, 1, 1, 1, 1, 1, -1, -1, 4, 1, 1, 1, 1, 2, 3; 2, 1, 2, -2, 1, 1, 1, 2, 2, -1, 1, 1, 2, 3, 1; 1, 1, 1, 1, -1, 1, 1, 4, -1, 1, 1, 1, 1, 2, 3; 1, 1, 1, 1, -1, 2, 4, -1, 2, 2, 3, 0, 0, 1, 1; 1, 1, 1, 1, 4, 2, -1, 2, -1, 2, 3, 0, 0, 1, 1; 1, 2, 2, 2, 1, -1, 1, 2, 2, 3, 3, -1, 0, 1, -1; 1, 2, 1, 1, 1, 1, 1, 3, 3, 3, -1, 0, 1, 1, -1; 3, 0, 0, 0, 3, 3, 3, 0, 0, -3, 0, -1, 6, 0, 3; 1, 2, 3, 1, 1, 2, 1, 0, 0, 0, 1, 2, -1, 1, 3; 0, 2, 1, 2, 2, 3, 2, 1, 1, 1, 1, 0, 1, -1, 1; 0, 1, 1, 4, 3, 1, 3, 1, 1, -1, -1, 1, 3, 1, -1]
def S5 : Matrix (Fin 15) (Fin 15) ℤ := !![-1, 2, 2, -2, 0, 6, 0, 4, 4, 2, 6, -2, 6, 4, 2; 1, -2, -2, 2, 4, 0, 4, 2, 2, 6, 2, 2, 4, 3, 5; 1, -2, 4, 4, 3, 1, 3, 3, 3, 0, 5, 0, 4, 3, 1; -1, 2, 4, 4, 1, 3, 1, 2, 2, 2, 0, 0, 4, 2, 7; 0, 4, 3, 1, 6, 1, -1, -1, 4, 1, 5, 1, 3, 4, 2; 3, 0, 1, 3, 1, 3, 1, 4, 4, 5, 3, 2, 1, -1, 3; 0, 4, 3, 1, -1, 1, 6, 4, -1, 1, 5, 1, 3, 4, 2; 2, 2, 3, 2, -1, 4, 4, 3, 1, 4, 1, 1, 2, 4, 1; 2, 2, 3, 2, 4, 4, -1, 1, 3, 4, 1, 1, 2, 4, 1; 1, 6, 0, 2, 1, 5, 1, 4, 4, 1, 3, 2, 1, 1, 1; 3, 2, 5, 0, 5, 3, 5, 1, 1, 3, 1, -1, 1, 3, 1; -3, 6, 0, 0, 3, 6, 3, 3, 3, 6, -3, 0, 3, 3, 3; 3, 4, 4, 4, 3, 1, 3, 2, 2, 1, 1, 1, -2, 3, 3; 2, 3, 3, 2, 4, -1, 4, 4, 4, 1, 3, 1, 3, -3, 3; 1, 5, 1, 7, 2, 3, 2, 1, 1, 1, 1, 1, 3, 3, 1]
def S6 : Matrix (Fin 15) (Fin 15) ℤ := !![3, 2, -6, 6, 4, -2, 4, 4, 4, 10, 6, -2, 10, 10, 12; 1, 2, 6, 2, 2, 8, 2, 7, 7, 0, 7, -2, 10, 5, 8; -3, 6, 2, 0, 6, 7, 6, 7, 7, 9, 0, 4, 2, 5, 7; 3, 2, 0, 0, 7, 6, 7, 3, 3, 4, 10, 4, 8, 7, 1; 2, 2, 6, 7, 4, 8, 3, 9, 1, 9, 2, 1, 5, 1, 5; -1, 8, 7, 6, 8, 3, 8, 0, 0, 7, 9, -1, 3, 5, 3; 2, 2, 6, 7, 3, 8, 4, 1, 9, 9, 2, 1, 5, 1, 5; 2, 7, 7, 3, 9, 0, 1, 11, 2, 2, 3, 3, 8, 3, 4; 2, 7, 7, 3, 1, 0, 9, 2, 11, 2, 3, 3, 8, 3, 4; 5, 0, 9, 4, 9, 7, 9, 2, 2, -2, 1, 2, 3, 7, 7; 3, 7, 0, 10, 2, 9, 2, 3, 3, 1, 9, 5, 3, 1, 7; -3, -6, 12, 12, 3, -3, 3, 9, 9, 6, 15, 2, 0, 9, -3; 5, 10, 2, 8, 5, 3, 5, 8, 8, 3, 3, 0, -1, 5, 1; 5, 5, 5, 7, 1, 5, 1, 3, 3, 7, 1, 3, 5, 13, 1; 6, 8, 7, 1, 5, 3, 5, 4, 4, 7, 7, -1, 1, 1, 7]
def S7 : Matrix (Fin 15) (Fin 15) ℤ := !![7, 2, 2, 14, 8, 2, 8, 10, 10, 6, 8, -2, 18, 12, 24; 1, 14, 0, 2, 9, 11, 9, 10, 10, 11, 12, 2, 12, 16, 10; 1, 0, 19, 10, 8, 10, 8, 12, 12, 4, 13, 2, 5, 15, 10; 7, 2, 10, 8, 7, 18, 7, 13, 13, 14, 11, 0, 12, 3, 4; 4, 9, 8, 7, 4, 7, 26, 7, 6, 11, 12, 4, 13, 7, 4; 1, 11, 10, 18, 7, 19, 7, 5, 5, 9, 7, 3, 11, 5, 11; 4, 9, 8, 7, 26, 7, 4, 6, 7, 11, 12, 4, 13, 7, 4; 5, 10, 12, 13, 7, 5, 6, 0, 21, 10, 4, 5, 14, 9, 8; 5, 10, 12, 13, 6, 5, 7, 21, 0, 10, 4, 5, 14, 9, 8; 3, 11, 4, 14, 11, 9, 11, 10, 10, 11, 6, 5, 2, 9, 13; 4, 12, 13, 11, 12, 7, 12, 4, 4, 6, 15, 2, 5, 7, 15; -3, 6, 6, 0, 12, 9, 12, 15, 15, 15, 6, 12, 0, 9, 15; 9, 12, 5, 12, 13, 11, 13, 14, 14, 2, 5, 0, 5, 11, 3; 6, 16, 15, 3, 7, 5, 7, 9, 9, 9, 7, 3, 11, 13, 9; 12, 10, 10, 4, 4, 11, 4, 8, 8, 13, 15, 5, 3, 9, 13]
def S8 : Matrix (Fin 15) (Fin 15) ℤ := !![3, 26, 14, 6, 18, 28, 18, 22, 22, 8, 20, 6, 22, 24, 20; 13, 0, 19, 28, 19, 14, 19, 21, 21, 24, 18, 4, 15, 20, 22; 7, 19, 6, 16, 20, 15, 20, 21, 21, 19, 24, 11, 10, 24, 24; 3, 28, 16, 16, 25, 13, 25, 17, 17, 25, 16, 2, 22, 16, 16; 9, 19, 20, 25, 12, 26, 15, 21, 16, 15, 18, 6, 27, 15, 13; 14, 14, 15, 13, 26, 15, 26, 17, 17, 14, 21, 12, 25, 11, 17; 9, 19, 20, 25, 15, 26, 12, 16, 21, 15, 18, 6, 27, 15, 13; 11, 21, 21, 17, 21, 17, 16, 14, 12, 26, 17, 6, 22, 23, 13; 11, 21, 21, 17, 16, 17, 21, 12, 14, 26, 17, 6, 22, 23, 13; 4, 24, 19, 25, 15, 14, 15, 26, 26, 16, 31, 0, 9, 19, 14; 10, 18, 24, 16, 18, 21, 18, 17, 17, 31, 10, 3, 10, 21, 23; 9, 12, 33, 6, 18, 36, 18, 18, 18, 0, 9, 2, 15, 27, 36; 11, 15, 10, 22, 27, 25, 27, 22, 22, 9, 10, 5, 14, 21, 17; 12, 20, 24, 16, 15, 11, 15, 23, 23, 19, 21, 9, 21, 1, 27; 10, 22, 24, 16, 13, 17, 13, 13, 13, 14, 23, 12, 17, 27, 23]
def Pm2 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0; 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0; 1, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0; 0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0; 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1; 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1; 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 1; 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1; 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 0; 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]
def Pm3 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0; 1, 2, 4, 2, 0, 2, 0, 1, 1, 0, 1, 0, 1, 0, 0; 1, 4, 0, 0, 1, 1, 1, 0, 0, 3, 0, 1, 2, 0, 1; 1, 2, 0, 0, 2, 0, 2, 1, 1, 1, 2, 1, 0, 2, 0; 1, 0, 1, 2, 0, 2, 1, 3, 1, 1, 0, 0, 0, 1, 2; 0, 2, 1, 0, 2, 0, 2, 1, 1, 0, 1, 0, 1, 3, 1; 1, 0, 1, 2, 1, 2, 0, 1, 3, 1, 0, 0, 0, 1, 2; 0, 1, 0, 1, 3, 1, 1, 2, 1, 0, 2, 0, 0, 1, 2; 0, 1, 0, 1, 1, 1, 3, 1, 2, 0, 2, 0, 0, 1, 2; 1, 0, 3, 1, 1, 0, 1, 0, 0, 2, 1, 0, 3, 1, 1; 0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 1, 2, 1, 1; 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0; 0, 1, 2, 0, 0, 1, 0, 0, 0, 3, 2, 1, 4, 0, 1; 0, 0, 0, 2, 1, 3, 1, 1, 1, 1, 1, 0, 0, 3, 1; 0, 0, 1, 0, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 1]
def Pm4 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 6, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 0, 0; 1, 4, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 2, 1; 3, 2, 4, 4, 1, 2, 1, 1, 1, 2, 3, 0, 5, 1, 1; 1, 2, 4, 4, 1, 2, 1, 3, 3, 2, 1, 0, 1, 2, 4; 1, 3, 1, 1, 3, 1, 3, 1, 4, 1, 3, 1, 1, 4, 3; 2, 1, 2, 2, 1, 3, 1, 4, 4, 1, 1, 1, 2, 3, 3; 1, 3, 1, 1, 3, 1, 3, 4, 1, 1, 3, 1, 1, 4, 3; 1, 1, 1, 3, 1, 4, 4, 1, 4, 2, 3, 0, 0, 3, 3; 1, 1, 1, 3, 4, 4, 1, 4, 1, 2, 3, 0, 0, 3, 3; 1, 4, 2, 2, 1, 1, 1, 2, 2, 5, 3, 1, 4, 1, 1; 1, 2, 3, 1, 3, 1, 3, 3, 3, 3, 1, 0, 3, 3, 1; 3, 6, 0, 0, 3, 3, 3, 0, 0, 3, 0, 1, 6, 0, 3; 1, 2, 5, 1, 1, 2, 1, 0, 0, 4, 3, 2, 5, 1, 3; 0, 2, 1, 2, 4, 3, 4, 3, 3, 1, 3, 0, 1, 1, 3; 0, 1, 1, 4, 3, 3, 3, 3, 3, 1, 1, 1, 3, 3, 1]
def Pm5 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 6, 6, 2, 4, 6, 4, 4, 4, 6, 6, 2, 6, 4, 2; 3, 2, 6, 6, 4, 4, 4, 4, 4, 6, 4, 2, 6, 3, 5; 3, 6, 4, 4, 5, 3, 5, 3, 3, 6, 5, 2, 8, 3, 3; 1, 6, 4, 4, 5, 3, 5, 4, 4, 4, 4, 2, 4, 6, 7; 2, 4, 5, 5, 6, 5, 1, 5, 6, 3, 5, 1, 3, 6, 6; 3, 4, 3, 3, 5, 3, 5, 6, 6, 5, 5, 2, 3, 5, 5; 2, 4, 5, 5, 1, 5, 6, 6, 5, 3, 5, 1, 3, 6, 6; 2, 4, 3, 4, 5, 6, 6, 7, 3, 4, 5, 1, 2, 6, 5; 2, 4, 3, 4, 6, 6, 5, 3, 7, 4, 5, 1, 2, 6, 5; 3, 6, 6, 4, 3, 5, 3, 4, 4, 5, 5, 2, 7, 3, 3; 3, 4, 5, 4, 5, 5, 5, 5, 5, 5, 3, 1, 5, 5, 3; 3, 6, 6, 6, 3, 6, 3, 3, 3, 6, 3, 0, 9, 3, 3; 3, 6, 8, 4, 3, 3, 3, 2, 2, 7, 5, 3, 6, 3, 5; 2, 3, 3, 6, 6, 5, 6, 6, 6, 3, 5, 1, 3, 3, 5; 1, 5, 3, 7, 6, 5, 6, 5, 5, 3, 3, 1, 5, 5, 3]
def Pm6 : Matrix (Fin 15) (Fin 15) ℤ := !![5, 6, 6, 10, 8, 6, 8, 8, 8, 14, 10, 2, 14, 10, 12; 3, 10, 10, 6, 8, 10, 8, 9, 9, 8, 11, 2, 14, 9, 10; 3, 10, 10, 8, 8, 11, 8, 9, 9, 13, 6, 4, 12, 7, 9; 5, 6, 8, 8, 9, 10, 9, 9, 9, 8, 12, 4, 10, 11, 9; 4, 8, 8, 9, 10, 10, 9, 11, 9, 11, 8, 3, 7, 9, 11; 3, 10, 11, 10, 10, 9, 10, 8, 8, 9, 11, 1, 7, 11, 9; 4, 8, 8, 9, 9, 10, 10, 9, 11, 11, 8, 3, 7, 9, 11; 4, 9, 9, 9, 11, 8, 9, 13, 10, 6, 9, 3, 8, 9, 10; 4, 9, 9, 9, 9, 8, 11, 10, 13, 6, 9, 3, 8, 9, 10; 7, 8, 13, 8, 11, 9, 11, 6, 6, 8, 7, 4, 11, 9, 9; 5, 11, 6, 12, 8, 11, 8, 9, 9, 7, 11, 5, 9, 7, 9; 3, 6, 12, 12, 9, 3, 9, 9, 9, 12, 15, 4, 12, 9, 3; 7, 14, 12, 10, 7, 7, 7, 8, 8, 11, 9, 4, 9, 7, 7; 5, 9, 7, 11, 9, 11, 9, 9, 9, 9, 7, 3, 7, 15, 7; 6, 10, 9, 9, 11, 9, 11, 10, 10, 9, 9, 1, 7, 7, 9]
def Pm7 : Matrix (Fin 15) (Fin 15) ℤ := !![9, 14, 14, 18, 16, 14, 16, 18, 18, 18, 20, 2, 30, 20, 28; 7, 18, 12, 14, 17, 19, 17, 18, 18, 23, 20, 6, 24, 22, 20; 7, 12, 27, 18, 18, 16, 18, 18, 18, 16, 23, 6, 21, 21, 16; 9, 14, 18, 16, 17, 24, 17, 21, 21, 22, 19, 4, 20, 15, 18; 8, 17, 18, 17, 16, 17, 28, 17, 18, 17, 22, 6, 19, 19, 16; 7, 19, 16, 24, 17, 25, 17, 17, 17, 19, 17, 7, 17, 15, 21; 8, 17, 18, 17, 28, 17, 16, 18, 17, 17, 22, 6, 19, 19, 16; 9, 18, 18, 21, 17, 17, 18, 14, 27, 18, 14, 7, 18, 21, 18; 9, 18, 18, 21, 18, 17, 17, 27, 14, 18, 14, 7, 18, 21, 18; 9, 23, 16, 22, 17, 19, 17, 18, 18, 21, 16, 9, 16, 15, 19; 10, 20, 23, 19, 22, 17, 22, 14, 14, 16, 21, 4, 15, 17, 21; 3, 18, 18, 12, 18, 21, 18, 21, 21, 27, 12, 12, 18, 15, 21; 15, 24, 21, 20, 19, 17, 19, 18, 18, 16, 15, 6, 17, 17, 13; 10, 22, 21, 15, 19, 15, 19, 21, 21, 15, 17, 5, 17, 19, 19; 14, 20, 16, 18, 16, 21, 16, 18, 18, 19, 21, 7, 13, 19, 19]
def Pm8 : Matrix (Fin 15) (Fin 15) ℤ := !![13, 38, 26, 26, 34, 40, 34, 38, 38, 36, 40, 10, 50, 44, 44; 19, 20, 39, 40, 35, 34, 35, 39, 39, 40, 40, 8, 43, 38, 42; 13, 39, 26, 32, 36, 37, 36, 39, 39, 45, 36, 19, 34, 38, 42; 13, 40, 32, 32, 43, 33, 43, 35, 35, 41, 40, 10, 42, 38, 34; 17, 35, 36, 43, 32, 46, 33, 43, 34, 37, 34, 12, 41, 33, 35; 20, 34, 37, 33, 46, 33, 46, 33, 33, 32, 43, 14, 39, 33, 35; 17, 35, 36, 43, 33, 46, 32, 34, 43, 37, 34, 12, 41, 33, 35; 19, 39, 39, 35, 43, 33, 34, 40, 32, 38, 35, 12, 38, 41, 33; 19, 39, 39, 35, 34, 33, 43, 32, 40, 38, 35, 12, 38, 41, 33; 18, 40, 45, 41, 37, 32, 37, 38, 38, 32, 45, 8, 31, 37, 32; 20, 40, 36, 40, 34, 43, 34, 35, 35, 45, 32, 13, 28, 35, 41; 15, 24, 57, 30, 36, 42, 36, 36, 36, 24, 39, 10, 39, 45, 42; 25, 43, 34, 42, 41, 39, 41, 38, 38, 31, 28, 13, 32, 35, 31; 22, 38, 38, 38, 33, 33, 33, 41, 41, 37, 35, 15, 35, 31, 41; 22, 42, 42, 34, 35, 35, 35, 33, 33, 32, 41, 14, 31, 41, 41]

theorem S2_eq : sSeq B 2 = S2 := by simp only [sSeq]; decide +kernel
theorem S3_eq : sSeq B 3 = S3 := by
  rw [show sSeq B 3 = B * sSeq B 2 - 2 * sSeq B 1 from sSeq_step B 1, S2_eq]; simp only [sSeq]; decide +kernel
theorem S4_eq : sSeq B 4 = S4 := by
  rw [show sSeq B 4 = B * sSeq B 3 - 2 * sSeq B 2 from sSeq_step B 2, S3_eq, S2_eq]; decide +kernel
theorem S5_eq : sSeq B 5 = S5 := by
  rw [show sSeq B 5 = B * sSeq B 4 - 2 * sSeq B 3 from sSeq_step B 3, S4_eq, S3_eq]; decide +kernel
theorem S6_eq : sSeq B 6 = S6 := by
  rw [show sSeq B 6 = B * sSeq B 5 - 2 * sSeq B 4 from sSeq_step B 4, S5_eq, S4_eq]; decide +kernel
theorem S7_eq : sSeq B 7 = S7 := by
  rw [show sSeq B 7 = B * sSeq B 6 - 2 * sSeq B 5 from sSeq_step B 5, S6_eq, S5_eq]; decide +kernel
theorem S8_eq : sSeq B 8 = S8 := by
  rw [show sSeq B 8 = B * sSeq B 7 - 2 * sSeq B 6 from sSeq_step B 6, S7_eq, S6_eq]; decide +kernel

theorem P2_eq : pSeq B 2 = Pm2 := by simp only [pSeq]; decide +kernel
theorem P3_eq : pSeq B 3 = Pm3 := by
  rw [show pSeq B 3 = B * pSeq B 2 - 2 * pSeq B 1 from pSeq_step B 1, P2_eq]; simp only [pSeq]; decide +kernel
theorem P4_eq : pSeq B 4 = Pm4 := by
  rw [show pSeq B 4 = B * pSeq B 3 - 2 * pSeq B 2 from pSeq_step B 2, P3_eq, P2_eq]; decide +kernel
theorem P5_eq : pSeq B 5 = Pm5 := by
  rw [show pSeq B 5 = B * pSeq B 4 - 2 * pSeq B 3 from pSeq_step B 3, P4_eq, P3_eq]; decide +kernel
theorem P6_eq : pSeq B 6 = Pm6 := by
  rw [show pSeq B 6 = B * pSeq B 5 - 2 * pSeq B 4 from pSeq_step B 4, P5_eq, P4_eq]; decide +kernel
theorem P7_eq : pSeq B 7 = Pm7 := by
  rw [show pSeq B 7 = B * pSeq B 6 - 2 * pSeq B 5 from pSeq_step B 5, P6_eq, P5_eq]; decide +kernel
theorem P8_eq : pSeq B 8 = Pm8 := by
  rw [show pSeq B 8 = B * pSeq B 7 - 2 * pSeq B 6 from pSeq_step B 6, P7_eq, P6_eq]; decide +kernel

/-- **The Ihara histories at 167**: `N_m = Tr s_m = 4, −10, 10, −2, 24, 68, 144, 158` for `m = 1, …, 8` (receipt 163). -/
theorem pencil_traces :
    (sSeq B 1).trace = 4 ∧ (sSeq B 2).trace = -10 ∧ (sSeq B 3).trace = 10 ∧ (sSeq B 4).trace = -2 ∧
      (sSeq B 5).trace = 24 ∧ (sSeq B 6).trace = 68 ∧ (sSeq B 7).trace = 144 ∧ (sSeq B 8).trace = 158 := by
  rw [S2_eq, S3_eq, S4_eq, S5_eq, S6_eq, S7_eq, S8_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [sSeq]) <;> decide +kernel

/-- **The spectral-action walk counts at 167**: `Tr p_m = 15, 4, 20, 18, 38, 60, 144, 264` for `m = 0, …, 7`; so
`N_{B1}, …, N_{B6} = 4, 20, 18, 38, 60, 144` (§11.6.8e–f, the chapter's corrected reading). -/
theorem chebyshev_traces :
    (pSeq B 0).trace = 15 ∧ (pSeq B 1).trace = 4 ∧ (pSeq B 2).trace = 20 ∧ (pSeq B 3).trace = 18 ∧
      (pSeq B 4).trace = 38 ∧ (pSeq B 5).trace = 60 ∧ (pSeq B 6).trace = 144 ∧ (pSeq B 7).trace = 264 := by
  rw [P2_eq, P3_eq, P4_eq, P5_eq, P6_eq, P7_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [pSeq]) <;> decide +kernel

/-- **`Tr A₂ = 5 = N₂ + Tr p₀`**, not `N₂ + H + Tr p₀ = 20`: the chapter's `H[m = 2]` is counted twice. -/
theorem tailless_two : (aSeq B 2).trace = 5 ∧ (sSeq B 2).trace + (pSeq B 0).trace = 5 ∧
    (sSeq B 2).trace + 15 + (pSeq B 0).trace = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [aSeq, sSeq, pSeq] <;> decide +kernel

/-- **`Tr A_m = N_m + Tr p_{m−2}`** at every `m ≥ 2`, the trace of `tailless_split`. -/
theorem tailless_traces (m : ℕ) : (aSeq B (m + 2)).trace = (sSeq B (m + 2)).trace + (pSeq B m).trace := by
  rw [tailless_split, trace_add]

/-- **Möbius on the pencil**: `π₂ = (N₂ − N₁)/2 = −7`; with the prefactor `(1 − u²)^e`, which adds `2e` to `N₂`, `π₂ = e − 7`:
`½` at the torsion-free `e = 15/2`, `0` at `e = 7`. -/
theorem pencil_pi_two (e : ℚ) : ((-10 : ℚ) - 4) / 2 = -7 ∧ ((-10 : ℚ) + 2 * e - 4) / 2 = e - 7 ∧
    (15 / 2 : ℚ) - 7 = 1 / 2 ∧ (7 : ℚ) - 7 = 0 := by
  refine ⟨by norm_num, by ring, by norm_num, by norm_num⟩

/-- **The out-degrees sum to `45`**, odd: the level-167 flip multigraph is not an undirected graph. -/
theorem out_degree_sum : ∑ i, ∑ j, B i j = 45 ∧ ¬ (2 ∣ (45 : ℤ)) := by
  refine ⟨by decide +kernel, by decide⟩

/-- **`det(I − B₂(167)) = 94 = (−2)·1·(−47)`**: the Ward factor `1 − 3`, the golden factor `1 + 1 − 1` and `Q_b(1) = −47`. -/
theorem det_one_sub : (1 - RH.Connect.BrandtCharpoly.brandt167).det = 94 ∧ (94 : ℤ) = (1 - 3) * (1 + 1 - 1) * (-47) := by
  refine ⟨?_, by norm_num⟩
  calc (1 - RH.Connect.BrandtCharpoly.brandt167).det
        = (Matrix.scalar (Fin 15) (1 : ℤ) - RH.Connect.BrandtCharpoly.brandt167).det := by simp
    _ = RH.Connect.BrandtCharpoly.brandt167.charpoly.eval 1 := (Matrix.eval_charpoly _ _).symm
    _ = 94 := by
      rw [RH.ThesisCh4.charpoly_eq, RH.ThesisCh4.cpZ_factor]
      simp [RH.ThesisCh4.qbZ]

/-- **On the lepton domain every factor is positive**: for `0 ≤ u < 1/3` and every eigenvalue `t` of `B₂(167)`, `1 − ut > 0`. -/
theorem factors_pos {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1 / 3) :
    ∀ t ∈ RH.ThesisCh4.BR.charpoly.roots, 0 < 1 - u * t := by
  intro t ht
  have h := (RH.ThesisCh4.eigenvalue_bound t ht).1
  have : t ≤ 3 := (abs_le.mp h).2
  nlinarith [mul_le_mul_of_nonneg_left this hu0]

/-- **The change of variable** `u = t/(1 + 2t²)` (§11.5.1): `det((1 + 2t²)I − tB) = (1 + 2t²)^n det(I − uB)`, so
`det(I − uB) = det(I − tB + 2t²I)/(1 + 2t²)^H`: the mass equation's determinant is the path integral over a Jacobian. -/
theorem change_of_variable {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (t : ℝ) :
    ((1 + 2 * t ^ 2) • (1 : Matrix n n ℝ) - t • M).det =
      (1 + 2 * t ^ 2) ^ Fintype.card n * (1 - (t / (1 + 2 * t ^ 2)) • M).det := by
  have hpos : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  rw [← Matrix.det_smul]
  congr 1
  rw [smul_sub, smul_smul, smul_one_eq_diagonal]
  congr 2
  field_simp

end RH.ThesisCh11
