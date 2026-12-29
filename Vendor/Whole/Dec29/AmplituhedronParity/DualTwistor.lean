import Vendor.Whole.Dec25.PositiveGeometry.PenroseLightCone
import Vendor.Whole.Dec29.AmplituhedronParity.Resign

/-!
# The second parity: the dual twistors `W_a = (Z_{a−1} Z_a Z_{a+1})` and the identity (11.1)

Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, §11, pp. 33-34: "given momentum twistors `Z_a`, we have the parity conjugates `W_a` which are the
planes `(Z_{a−1} Z_a Z_{a+1})`; with an additional factor of `(−1)` for `a = 1` and `a = n`", and

  (11.1)  `⟨W_i W_{i+1} W_j W_{j+1}⟩ = ⟨Z_i Z_{i+1} Z_j Z_{j+1}⟩ ⟨Z_{i−1} Z_i Z_{i+1} Z_{i+2}⟩ ⟨Z_{j−1} Z_j Z_{j+1} Z_{j+2}⟩`,

so `⟨Z_i Z_{i+1} Z_j Z_{j+1}⟩ > 0` for all such brackets gives `⟨W_i W_{i+1} W_j W_{j+1}⟩ > 0`; and "a short computation of these four brackets" turns
the first sequence of the `W` into (11.2), `{⟨1(234)⟩, ⟨1(345)⟩, …, ⟨1(n−2 n−1 n)⟩}`.

The bracket of four twistors is the tree's `RH.PositiveGeometry.br4` (`PenroseLightCone.lean`, over any commutative ring).

**What is proved, over any commutative ring.**
* `dual a b c`: the vector of signed `3 × 3` minors of `a, b, c`, the plane `(a b c)` as a dual twistor; **`dual_dot`**: `dual a b c ⬝ᵥ x = ⟨a b c x⟩`.
* **`pair_bracket`**: two neighbouring planes meet in their common line: `⟨(abc) (bcd) u v⟩ = ⟨abcd⟩ ((b·u)(c·v) − (b·v)(c·u))` for any `u, v`.
  A polynomial identity of degree 8 in 24 variables, checked by `ring`.
* **`parity_bracket`**, the paper's (11.1) for arbitrary vectors: `⟨(abc)(bcd)(efg)(fgh)⟩ = ⟨abcd⟩ ⟨efgh⟩ ⟨bcfg⟩`; from `pair_bracket` and the tree's
  three-term Plücker relation `RH.GrassmannJoin.plucker_three_term`. With `a, …, h = Z_{i−1}, …, Z_{j+2}` it is (11.1) with the paper's sign.
  `parity_bracket_pos`: over `ℝ`, the three brackets positive give the `W` bracket positive.
* **`triple_bracket`**: three consecutive planes meet in their common point: `⟨(xab)(abc)(bcd) X⟩ = −⟨xabc⟩ ⟨abcd⟩ (b·X)`.
* `twistW z n a`: the paper's `W_a` for `n` twistors `z 0, …, z (n − 1)`, cyclic, with the factor `−1` at `a = 0` and `a = n − 1`.
  **`twistW_seq`**: for `2 ≤ j ≤ n − 2`, `⟨W_{n−1} W₀ W₁ W_j⟩ = ⟨z_{n−2} z_{n−1} z₀ z₁⟩ ⟨z_{n−1} z₀ z₁ z₂⟩ ⟨z₀ z_{j−1} z_j z_{j+1}⟩`: the first
  sequence of the `W` (begun at `W_{n−1}`, cyclically the first) is a fixed multiple of the paper's (11.2) sequence `⟨z₀ (z_{j−1} z_j z_{j+1})⟩`.
* **`twistW_flips`**: over `ℝ`, when that multiple is not zero, the two sequences have the same number of flips. So "the `W` have `k` flips" is
  exactly "(11.2) has `k` flips".

**Not here.** (11.2) itself, that the sequence `⟨z₀ (z_{j−1} z_j z_{j+1})⟩` has `k` flips on the amplituhedron: `ParityW.lean` states it, joins it to
the tree's amplituhedron and says which step of the paper's argument does not close.

**Triviality check.** `pair_bracket` and `parity_bracket` are identities of polynomials, true for all vectors; they are not the same expression twice
(the left side has degree 12 in the 32 coordinates through the cofactors, the right side is a product of three brackets). Nothing is assumed; the
positivity corollary has positive hypotheses that hold on the tree's amplituhedron (`bracket_four_pos`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.ArkaniHamedJoin

section Ring

variable {R : Type*} [CommRing R]

/-- **The dual twistor of a plane** `(a b c)`: the signed `3 × 3` minors, so that `dual a b c ⬝ᵥ x = ⟨a b c x⟩` (`dual_dot`). -/
def dual (a b c : Fin 4 → R) : Fin 4 → R := ![
  -(a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1)),
   a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0),
  -(a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0)),
   a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)]

theorem dual0 (a b c : Fin 4 → R) :
    dual a b c 0 = -(a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1)) := rfl
theorem dual1 (a b c : Fin 4 → R) :
    dual a b c 1 = a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0) := rfl
theorem dual2 (a b c : Fin 4 → R) :
    dual a b c 2 = -(a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0)) := rfl
theorem dual3 (a b c : Fin 4 → R) :
    dual a b c 3 = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) := rfl

/-- The bracket of four twistors written out. -/
theorem br4_expand (a b c d : Fin 4 → R) : br4 a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
  - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
  + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
  - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simp [br4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem dot4 (u v : Fin 4 → R) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- **The dual twistor pairs with a twistor by the bracket**: `(a b c) · x = ⟨a b c x⟩`. -/
theorem dual_dot (a b c x : Fin 4 → R) : dual a b c ⬝ᵥ x = br4 a b c x := by
  rw [br4_expand, dot4, dual0, dual1, dual2, dual3]
  ring

theorem dot_dual (x a b c : Fin 4 → R) : x ⬝ᵥ dual a b c = br4 a b c x := by
  rw [dotProduct_comm, dual_dot]

/-- Moving the last twistor to the second place: two transpositions. -/
theorem br4_rot (p q r s : Fin 4 → R) : br4 p q r s = br4 p s q r := by
  rw [br4_expand, br4_expand]
  ring

/-- Exchanging the two pairs: an even permutation. -/
theorem br4_pairswap (p q r s : Fin 4 → R) : br4 p q r s = br4 r s p q := by
  rw [br4_expand, br4_expand]
  ring

/-- A cyclic shift of four: an odd permutation. -/
theorem br4_cycle (p q r s : Fin 4 → R) : br4 q r s p = -br4 p q r s := by
  rw [br4_expand, br4_expand]
  ring

theorem br4_self_four (p q r : Fin 4 → R) : br4 p q r p = 0 := by
  rw [br4_expand]
  ring

theorem br4_neg_neg (p q r s : Fin 4 → R) : br4 (-p) (-q) r s = br4 p q r s := by
  rw [br4_expand, br4_expand]
  simp only [Pi.neg_apply]
  ring

/-- The bracket of the evaluation matrix's columns is `br4`, the tree's minors (`RH.GrassmannJoin.minor`) read on twistors. -/
theorem minor_eval (p q : Fin 4 → R) (u : Fin 2 → Fin 4 → R) :
    minor (Matrix.of fun (i : Fin (2 + 2)) (v : Fin 4 → R) => v i) (Fin.cons p (Fin.cons q u)) = br4 p q (u 0) (u 1) := by
  unfold minor br4
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> rfl

/-- **The three-term Plücker relation on twistors**, from the tree's `plucker_three_term`: `⟨e b f g⟩⟨h c f g⟩ = ⟨e h f g⟩⟨b c f g⟩ + ⟨e c f g⟩⟨h b f g⟩`. -/
theorem plucker_twistor (e h b c f g : Fin 4 → R) :
    br4 e b f g * br4 h c f g = br4 e h f g * br4 b c f g + br4 e c f g * br4 h b f g := by
  have T := plucker_three_term (m := 2) (Matrix.of fun (i : Fin (2 + 2)) (v : Fin 4 → R) => v i) e h b c ![f, g]
  rw [minor_eval, minor_eval, minor_eval, minor_eval, minor_eval, minor_eval] at T
  simpa using T

set_option maxHeartbeats 4000000 in
/-- **Two neighbouring planes meet in their common line**: `⟨(abc)(bcd) u v⟩ = ⟨abcd⟩ ((b·u)(c·v) − (b·v)(c·u))`. -/
theorem pair_bracket (a b c d u v : Fin 4 → R) :
    br4 (dual a b c) (dual b c d) u v = br4 a b c d * ((b ⬝ᵥ u) * (c ⬝ᵥ v) - (b ⬝ᵥ v) * (c ⬝ᵥ u)) := by
  rw [br4_expand, br4_expand a b c d, dot4, dot4, dot4, dot4, dual0, dual1, dual2, dual3, dual0, dual1, dual2, dual3]
  ring

/-- **The identity (11.1)** of arXiv:1704.05069, for any eight twistors:
`⟨(abc)(bcd)(efg)(fgh)⟩ = ⟨abcd⟩ ⟨efgh⟩ ⟨bcfg⟩`. With `a, b, c, d = Z_{i−1}, Z_i, Z_{i+1}, Z_{i+2}` and `e, f, g, h = Z_{j−1}, …, Z_{j+2}` it reads
`⟨W_i W_{i+1} W_j W_{j+1}⟩ = ⟨Z_{i−1} Z_i Z_{i+1} Z_{i+2}⟩ ⟨Z_{j−1} Z_j Z_{j+1} Z_{j+2}⟩ ⟨Z_i Z_{i+1} Z_j Z_{j+1}⟩`. -/
theorem parity_bracket (a b c d e f g h : Fin 4 → R) :
    br4 (dual a b c) (dual b c d) (dual e f g) (dual f g h) = br4 a b c d * br4 e f g h * br4 b c f g := by
  rw [pair_bracket, dot_dual, dot_dual, dot_dual, dot_dual]
  rw [br4_rot e f g b, br4_pairswap f g h c, br4_pairswap f g h b, br4_rot e f g c, br4_rot e f g h]
  linear_combination br4 a b c d * plucker_twistor e h b c f g

/-- **Three consecutive planes meet in their common point**: `⟨(xab)(abc)(bcd) X⟩ = −⟨xabc⟩ ⟨abcd⟩ (b·X)`. -/
theorem triple_bracket (x a b c d X : Fin 4 → R) :
    br4 (dual x a b) (dual a b c) (dual b c d) X = -(br4 x a b c * br4 a b c d * (b ⬝ᵥ X)) := by
  rw [pair_bracket, dot_dual, dot_dual, br4_self_four, br4_cycle a b c d]
  ring

/-- **The paper's `W_a`** for `n` twistors `z 0, …, z (n − 1)`: the plane `(z_{a−1} z_a z_{a+1})`, read cyclically, with the factor `−1` at the two
ends (arXiv:1704.05069, §11: "with an additional factor of `(−1)` for `a = 1` and `a = n`"). -/
def twistW (z : ℕ → Fin 4 → R) (n a : ℕ) : Fin 4 → R :=
  if a = 0 then -dual (z (n - 1)) (z 0) (z 1)
  else if a = n - 1 then -dual (z (n - 2)) (z (n - 1)) (z 0)
  else dual (z (a - 1)) (z a) (z (a + 1))

theorem twistW_mid (z : ℕ → Fin 4 → R) {n a : ℕ} (h0 : a ≠ 0) (h1 : a ≠ n - 1) :
    twistW z n a = dual (z (a - 1)) (z a) (z (a + 1)) := by
  unfold twistW
  rw [if_neg h0, if_neg h1]

/-- **(11.1) for the paper's `W`**, at interior places `1 ≤ i`, `i + 1 < j`, `j + 1 ≤ n − 2`. -/
theorem twistW_bracket (z : ℕ → Fin 4 → R) {n i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hj : j + 2 ≤ n - 1) :
    br4 (twistW z n i) (twistW z n (i + 1)) (twistW z n j) (twistW z n (j + 1)) =
      br4 (z (i - 1)) (z i) (z (i + 1)) (z (i + 2)) * br4 (z (j - 1)) (z j) (z (j + 1)) (z (j + 2)) *
        br4 (z i) (z (i + 1)) (z j) (z (j + 1)) := by
  rw [twistW_mid z (by omega) (by omega), twistW_mid z (by omega) (by omega), twistW_mid z (by omega) (by omega),
    twistW_mid z (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]
  exact parity_bracket _ _ _ _ _ _ _ _

/-- **The first sequence of the `W` is a multiple of (11.2).** For `2 ≤ j ≤ n − 2`:
`⟨W_{n−1} W₀ W₁ W_j⟩ = ⟨z_{n−2} z_{n−1} z₀ z₁⟩ ⟨z_{n−1} z₀ z₁ z₂⟩ ⟨z₀ z_{j−1} z_j z_{j+1}⟩`. -/
theorem twistW_seq (z : ℕ → Fin 4 → R) {n j : ℕ} (hn : 5 ≤ n) (hj1 : 2 ≤ j) (hj2 : j ≤ n - 2) :
    br4 (twistW z n (n - 1)) (twistW z n 0) (twistW z n 1) (twistW z n j) =
      br4 (z (n - 2)) (z (n - 1)) (z 0) (z 1) * br4 (z (n - 1)) (z 0) (z 1) (z 2) * br4 (z 0) (z (j - 1)) (z j) (z (j + 1)) := by
  have e1 : twistW z n (n - 1) = -dual (z (n - 2)) (z (n - 1)) (z 0) := by
    unfold twistW
    rw [if_neg (by omega), if_pos rfl]
  have e0 : twistW z n 0 = -dual (z (n - 1)) (z 0) (z 1) := by
    unfold twistW
    rw [if_pos rfl]
  rw [e1, e0, twistW_mid z (a := 1) (by omega) (by omega), twistW_mid z (by omega) (by omega), br4_neg_neg]
  simp only [Nat.sub_self, show (1 : ℕ) + 1 = 2 from rfl]
  rw [triple_bracket, dot_dual, br4_cycle (z 0)]
  ring

end Ring

/-- Two sequences that agree up to `K` have the same flips up to `K`. -/
theorem nflips_congr {a b : ℕ → ℝ} {K : ℕ} (h : ∀ i ≤ K, a i = b i) : nflips a K = nflips b K := by
  unfold nflips
  refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [h i (by omega), h (i + 1) (by omega)]

/-- **(11.1) gives positivity**: if the three `Z` brackets are positive, so is the `W` bracket. -/
theorem parity_bracket_pos {a b c d e f g h : Fin 4 → ℝ} (h1 : 0 < br4 a b c d) (h2 : 0 < br4 e f g h) (h3 : 0 < br4 b c f g) :
    0 < br4 (dual a b c) (dual b c d) (dual e f g) (dual f g h) := by
  rw [parity_bracket]
  positivity

/-- **The `W` sequence and (11.2) have the same flips**: for `n ≥ 5` twistors with `⟨z_{n−2} z_{n−1} z₀ z₁⟩ ⟨z_{n−1} z₀ z₁ z₂⟩ ≠ 0`, the sequence
`⟨W_{n−1} W₀ W₁ W_{i+2}⟩`, `i = 0, …, n − 4`, has as many sign flips as `⟨z₀ z_{i+1} z_{i+2} z_{i+3}⟩`. -/
theorem twistW_flips (z : ℕ → Fin 4 → ℝ) {n : ℕ} (hn : 5 ≤ n)
    (hκ : br4 (z (n - 2)) (z (n - 1)) (z 0) (z 1) * br4 (z (n - 1)) (z 0) (z 1) (z 2) ≠ 0) :
    nflips (fun i => br4 (twistW z n (n - 1)) (twistW z n 0) (twistW z n 1) (twistW z n (i + 2))) (n - 4) =
      nflips (fun i => br4 (z 0) (z (i + 1)) (z (i + 2)) (z (i + 3))) (n - 4) := by
  rw [← nflips_mul_const (fun i => br4 (z 0) (z (i + 1)) (z (i + 2)) (z (i + 3))) (n - 4) hκ]
  refine nflips_congr fun i hi => ?_
  rw [twistW_seq z hn (by omega) (by omega)]
  simp only [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]

end RH.AmplituhedronParity

end
