import Vendor.Whole.Dec29.Sym10Weil.TwistPoly
import Vendor.Whole.Dec29.SymPower.Joins

/-!
# `RH.SymPower.sym10Weight0` has characteristic polynomial `sym10TwistPoly`

Tom, 2026-12-29: "Go after Sym¹⁰".

The weight-0 twist `sym10Weight0 K = twistSymPowGL 10 5 : GL₂(K) →* GL₁₁(K)` of `Vendor/Whole/Dec29/SymPower/` has, at
`g` with trace `a` and determinant `q ≠ 0`, the eigenvalues `αⁱβ^{10−i}/q⁵` (`RH.SymPower.charpoly_sym10Weight0`, over any
field containing roots `α, β` of the characteristic polynomial of `g`). With `α, β` taken in `AlgebraicClosure K`
(`exists_charpoly_eq_mul`) and `map_sym10TwistPoly`, the characteristic polynomial over `K` itself is the rational
polynomial `sym10TwistPoly a q`:

* **`charpoly_sym10Weight0_eq`**.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace RH.Sym10Weil

/-- **The characteristic polynomial of `sym10Weight0 g` is `sym10TwistPoly (tr g) (det g)`**, for `g ∈ GL₂(K)` with integer
trace `a` and natural determinant `q ≠ 0`, `K` of characteristic zero. -/
theorem charpoly_sym10Weight0_eq {K : Type*} [Field K] [CharZero K] (g : GL (Fin 2) K) (a : ℤ) (q : ℕ)
    (ht : (g : Matrix (Fin 2) (Fin 2) K).trace = a) (hd : (g : Matrix (Fin 2) (Fin 2) K).det = q) (hq : q ≠ 0) :
    ((RH.SymPower.sym10Weight0 K g : GL (Fin (10 + 1)) K) : Matrix (Fin (10 + 1)) (Fin (10 + 1)) K).charpoly =
      (sym10TwistPoly a q).map (algebraMap ℚ K) := by
  obtain ⟨α, β, hαβ⟩ := exists_charpoly_eq_mul (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨h1, h0⟩ := add_mul_of_charpoly_eq_mul _ _ α β hαβ
  have hs : α + β = ((a : ℤ) : AlgebraicClosure K) := by rw [h1, ht, map_intCast]
  have hp : α * β = ((q : ℕ) : AlgebraicClosure K) := by rw [h0, hd, map_natCast]
  have hqL : ((q : ℕ) : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hq)
  have hW := RH.SymPower.charpoly_sym10Weight0 (algebraMap K (AlgebraicClosure K)) g a (q : ℤ) ht
    (by rw [hd]; push_cast; rfl) α β hs (by rw [hp]; push_cast; rfl)
  have hT := map_sym10TwistPoly ((algebraMap K (AlgebraicClosure K)).comp (algebraMap ℚ K)) a q α β hs hp hqL
  apply Polynomial.map_injective (algebraMap K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  rw [hW, Polynomial.map_map, hT]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sym10Root, hp]
  push_cast
  rfl

end RH.Sym10Weil
