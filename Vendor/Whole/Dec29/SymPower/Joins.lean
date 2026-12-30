import Vendor.Whole.Dec29.SymPower.SymPower
import Vendor.Whole.Dec29.EichlerSelberg.PolyAction

/-!
# `Sym^k` joined to the tree: `h_k`, the weight `−w` action on `V_w`, and `τ`'s weight-`0` `Sym¹⁰`

* `symTraceR_intCast`: `RH.SymPower.symTraceR` at integers is the cast of `RH.LefschetzTau.symTrace`; so
  `trace_symPow_int`: `tr (symPow k g) = symTrace k (tr g) (det g)` for integer `g`.
* **`toMatrix_actLT`**: `RH.EichlerSelberg.actLT w M` (the action `P ↦ Σ p_j (aX + b)^j (cX + d)^{w−j}` on polynomials of
  degree `≤ w`) has matrix `symPow w Mᵀ` in the monomial basis. Hence, over `ℂ`, with no determinant hypothesis:
  **`actLT_mul_all`** (`actLT w (M N) = actLT w N ∘ actLT w M` for all `M, N`; `PolyAction.actLT_mul` needs
  `det M, det N ≠ 0`) and **`trace_actLT_all`** (`tr (actLT w M) = h_w(tr M, det M)` for all `M`; `PolyAction.trace_actLT`
  needs `det M ≠ 0`).
* **`sym10Weight0`** `= twistSymPowGL 10 5`: `g ↦ (det g)⁻⁵ • Sym¹⁰ g`, continuous on `GL₂(ℚ_ℓ)`
  (`continuous_sym10Weight0`); at a Frobenius with trace `a` and determinant `q` its eigenvalues are `αⁱ β^{10−i} / q⁵`
  (`charpoly_sym10Weight0`) and its trace is `h₁₀(a, q) / q⁵` (`trace_sym10Weight0`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SymPower

open Finset

/-! ## `h_k` at integers -/

theorem symTraceR_int (a q : ℤ) : ∀ k, symTraceR k a q = RH.LefschetzTau.symTrace k a q
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by rw [symTraceR, RH.LefschetzTau.symTrace, symTraceR_int a q (k + 1), symTraceR_int a q k]

/-- **`symTraceR` at integers is the cast of `RH.LefschetzTau.symTrace`.** -/
theorem symTraceR_intCast {R : Type*} [CommRing R] (a q : ℤ) (k : ℕ) :
    ((RH.LefschetzTau.symTrace k a q : ℤ) : R) = symTraceR k (a : R) (q : R) := by
  rw [← symTraceR_int, ← eq_intCast (Int.castRingHom R), symTraceR_map]
  simp

/-- The trace of `symPow k g` for an integer matrix is `RH.LefschetzTau.symTrace k (tr g) (det g)`. -/
theorem trace_symPow_int (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) :
    (symPow k g).trace = RH.LefschetzTau.symTrace k g.trace g.det := by
  rw [trace_symPow, symTraceR_int]

/-! ## The weight `−w` action of `RH.EichlerSelberg` is `symPow` of the transpose -/

open RH.EichlerSelberg

/-- **`actLT w M` has matrix `symPow w Mᵀ` in the monomial basis of `V_w`.** -/
theorem toMatrix_actLT (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.toMatrix (monoBasis (w + 1)) (monoBasis (w + 1)) (actLT w M) = symPow w M.transpose := by
  ext i j
  rw [LinearMap.toMatrix_apply, monoBasis_repr, actLT_coe, monoBasis_coe, actL_X_pow w M (Nat.lt_succ_iff.1 j.2),
    symPow_apply_eq_coeff]
  simp [Matrix.transpose_apply]

/-- **The action law on `V_w` for every pair of complex matrices**, no determinant hypothesis. -/
theorem actLT_mul_all (w : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    actLT w (M * N) = actLT w N ∘ₗ actLT w M := by
  apply (LinearMap.toMatrix (monoBasis (w + 1)) (monoBasis (w + 1))).injective
  rw [LinearMap.toMatrix_comp _ (monoBasis (w + 1)), toMatrix_actLT, toMatrix_actLT, toMatrix_actLT,
    Matrix.transpose_mul, map_mul]

/-- **The trace on `V_w` is `h_w(tr M, det M)` for every complex `M`**, no determinant hypothesis. -/
theorem trace_actLT_all (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (t n : ℤ) (ht : M 0 0 + M 1 1 = t)
    (hn : M.det = n) : LinearMap.trace ℂ _ (actLT w M) = (RH.LefschetzTau.symTrace w t n : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (monoBasis (w + 1)), toMatrix_actLT, trace_symPow, Matrix.trace_transpose,
    Matrix.det_transpose, Matrix.trace_fin_two, ht, hn, symTraceR_intCast]

/-! ## `τ`'s weight-`0` `Sym¹⁰` -/

/-- **`Sym¹⁰` twisted to weight `0`**: `g ↦ (det g)⁻⁵ • Sym¹⁰ g`, `GL₂(K) →* GL₁₁(K)`. -/
abbrev sym10Weight0 (K : Type*) [CommRing K] : GL (Fin 2) K →* GL (Fin (10 + 1)) K := twistSymPowGL 10 5

/-- `sym10Weight0` is continuous on `GL₂(ℚ_ℓ)`. -/
theorem continuous_sym10Weight0 (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (sym10Weight0 ℚ_[ℓ]) :=
  continuous_twistSymPowGL 10 5

/-- **The weight-`0` eigenvalues at a Frobenius**: for `tr g = a`, `det g = q` and `α + β = a`, `αβ = q` in `L`, the
eigenvalues of `sym10Weight0 g` are `αⁱ β^{10−i} / q⁵`, `i ≤ 10`. -/
theorem charpoly_sym10Weight0 {K L : Type*} [Field K] [Field L] (φ : K →+* L) (g : GL (Fin 2) K) (a q : ℤ)
    (ht : (g : Matrix (Fin 2) (Fin 2) K).trace = a) (hd : (g : Matrix (Fin 2) (Fin 2) K).det = q) (α β : L)
    (h1 : α + β = a) (h2 : α * β = q) :
    (sym10Weight0 K g : Matrix (Fin (10 + 1)) (Fin (10 + 1)) K).charpoly.map φ =
      ∏ i ∈ range 11, (Polynomial.X - Polynomial.C (α ^ i * β ^ (10 - i) / (q : L) ^ 5)) := by
  rw [charpoly_twistSymPowGL φ 10 5 g α β (by rw [ht, h1, map_intCast]) (by rw [hd, h2, map_intCast]), h2]

/-- **The weight-`0` trace at a Frobenius**: `tr (sym10Weight0 g) = h₁₀(a, q) / q⁵`. -/
theorem trace_sym10Weight0 {K : Type*} [Field K] (g : GL (Fin 2) K) (a q : ℤ)
    (ht : (g : Matrix (Fin 2) (Fin 2) K).trace = a) (hd : (g : Matrix (Fin 2) (Fin 2) K).det = q) :
    (sym10Weight0 K g : Matrix (Fin (10 + 1)) (Fin (10 + 1)) K).trace =
      (RH.LefschetzTau.symTrace 10 a q : K) / (q : K) ^ 5 := by
  rw [trace_twistSymPowGL, ht, hd, symTraceR_intCast, div_eq_mul_inv, inv_pow]

end RH.SymPower
