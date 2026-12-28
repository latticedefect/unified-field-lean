import Vendor.Whole.Dec27.Collatz.LoopDen
import Vendor.Whole.Dec27.Collatz.LoopBench
import Vendor.Whole.Dec28.CollatzTable.TwoThreeFive
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# The gap is a level: mod `2^K − 3^m` a Collatz composite is a turn about the cusp, trivial exactly for a cycle

Tom, 2026-12-28: "Lean first. Prove the angle reading (cos θ = cosh(Λ/2)) and the X(D) one before any page".

**What was there.** The composite `holo ε K = (3^m S; 0 2^K)` (`RH.Collatz.holo_eq`); a pattern carries a cycle exactly when the
gap `D = 2^K − 3^m` divides `S` (`RH.Collatz.pattern_cycle_iff`); `D` is prime to 2 and to 3 (`gap_not_two`, `gap_not_three`); the
loop point `S/D` has denominator `D/gcd(D, S)`, the index of the eigenlattice (`patLoopPt_den`, `den_div_int`); every cycle other
than `1 → 2 → 1` once round has `D ≥ 7` (`nontrivial_cycle_gap_ge_seven`); the `(2, 3, n)` triangle and its area
(`RH.TriangleFamily.groupArea`).

**In Lean.**
* **`holo_mod_gap`**: modulo `D` the composite is `(3^m S; 0 3^m)`, since `2^K ≡ 3^m`. **`holo_mod_gap_translation`**: `3^m` is a
  unit mod `D`, and the composite is `3^m` times the translation `(1 t; 0 1)`, `t = S·3^{−m}`, which fixes the cusp `∞` of the
  table. **`det_holo_mod_gap`**: its determinant is `3^{2m}`, the Frobenius part, which carries no information about `S`.
* **`cycle_iff_scalar_mod_gap`**: a pattern carries a cycle exactly when its composite is a scalar matrix mod `D`, that is,
  exactly when it is the identity in `PGL₂(ℤ/D)`.
* **`addOrderOf_gap_translation`**: the translation has additive order `D/gcd(D, S)`, the denominator of the loop point: the turn
  about the cusp has the order of the eigenlattice's index, and it is trivial exactly for a cycle.
* **`nontrivial_cycle_scalar`**: every cycle other than `1 → 2 → 1` once round has gap `D ≥ 7` and a composite that is scalar
  mod `D`.
* **`gap_five_translation_order`**, **`gap_five_translation_order'`**: for the `3 + 10` patterns of gap `5`, the translation has
  order exactly `5` (`patGap_not_dvd_five_3_1`, `_5_3`).
* **`card_SL_two`**: `|SL₂(𝔽_p)| = p(p² − 1)`, from Mathlib's order of `GL₂(𝔽_p)`. **`riemann_hurwitz_level`**: for a prime
  `p ≥ 5`, `(|SL₂(𝔽_p)|/2) · groupArea 2 3 p = 4π(g(p) − 1)` with `g(p) = 1 + (p² − 1)(p − 6)/24`; **`genusX_values`**:
  `g(5) = 0`, `g(7) = 3`, `g(11) = 26`, `g(13) = 50`; **`genusX_ge_three`**: `g(p) ≥ 3` for `p ≥ 7`.

**Cited, not in Lean.** That `GL₂(ℤ/D)` acts on the modular curve `X(D)` of level `D` with its level structure, the determinant
acting on `ζ_D`; that `PSL₂(ℤ/D) = SL₂(ℤ/D)/{±1}` is the deck group of `X(D) → X(1)`, branched with orders `2, 3, D` over the
table's corners and cusp, so that `riemann_hurwitz_level` computes the genus of `X(p)` (Shimura, *Introduction to the arithmetic
theory of automorphic functions*, §1.6). With these, the statements read: a Collatz pattern of gap `D` acts on `X(D)` as a turn of
order `D/gcd(D, S)` about the cusp over the table's cusp; it is a cycle exactly when the turn is trivial; for `D = 5`, `X(5)` is the
icosahedron and every pattern of gap 5 turns it by a fifth about a vertex; a nontrivial cycle fixes a curve `X(D)` with `D ≥ 7`.

**Triviality check.** `holo_mod_gap` and `cycle_iff_scalar_mod_gap` are `pattern_cycle_iff` read mod `D`: not put in is that the
condition is the composite being central, and that its order as a translation is the loop point's denominator, which joins
`LoopDen` to the level. `card_SL_two` is Mathlib's `card_GL_field` divided by `|𝔽_p^×|`. `riemann_hurwitz_level` is arithmetic once
the orders are known; the content is the order of `SL₂(𝔽_p)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzTable

open RH.Collatz RH.TriangleFamily Matrix

/-! ## The composite modulo the gap -/

/-- `2^K ≡ 3^m` modulo the gap `2^K − 3^m`. -/
theorem two_pow_eq_mod_gap {K m : ℕ} (hlt : 3 ^ m < 2 ^ K) : (2 : ZMod (2 ^ K - 3 ^ m)) ^ K = 3 ^ m := by
  have h : ((2 ^ K : ℕ) : ZMod (2 ^ K - 3 ^ m)) =
      ((3 ^ m : ℕ) : ZMod (2 ^ K - 3 ^ m)) + ((2 ^ K - 3 ^ m : ℕ) : ZMod (2 ^ K - 3 ^ m)) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hlt.le]
  rw [ZMod.natCast_self, add_zero] at h
  exact_mod_cast h

/-- **Modulo the gap the composite is `(3^m S; 0 3^m)`.** -/
theorem holo_mod_gap (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (holo ε K).map (Int.castRingHom (ZMod (2 ^ K - 3 ^ patOdd ε K))) =
      !![(3 : ZMod (2 ^ K - 3 ^ patOdd ε K)) ^ patOdd ε K, (patGap ε K : ZMod (2 ^ K - 3 ^ patOdd ε K));
        0, 3 ^ patOdd ε K] := by
  rw [holo_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_pow_eq_mod_gap hlt]

/-- **The determinant modulo the gap is `3^{2m}`**: the Frobenius part, the same for every pattern with these counts. -/
theorem det_holo_mod_gap (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (((holo ε K).det : ℤ) : ZMod (2 ^ K - 3 ^ patOdd ε K)) = ((3 : ZMod (2 ^ K - 3 ^ patOdd ε K)) ^ patOdd ε K) ^ 2 := by
  rw [holo_det]
  push_cast
  rw [two_pow_eq_mod_gap hlt]
  ring

/-- **A pattern carries a cycle exactly when its composite is scalar modulo the gap.** -/
theorem cycle_iff_scalar_mod_gap (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      (holo ε K).map (Int.castRingHom (ZMod (2 ^ K - 3 ^ patOdd ε K))) =
        Matrix.scalar (Fin 2) ((3 : ZMod (2 ^ K - 3 ^ patOdd ε K)) ^ patOdd ε K) := by
  rw [pattern_cycle_iff ε hlt, holo_mod_gap ε hlt]
  have hD : ((2 : ℤ) ^ K - 3 ^ patOdd ε K) = ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have hS : ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) ∣ (patGap ε K : ℤ) ↔
      (patGap ε K : ZMod (2 ^ K - 3 ^ patOdd ε K)) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast]
  rw [hD, hS]
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  · intro h
    have := congrFun (congrFun h 0) 1
    simpa using this

/-- **`3^m` is a unit modulo the gap.** -/
theorem isUnit_three_pow_mod_gap {K m : ℕ} (hlt : 3 ^ m < 2 ^ K) : IsUnit ((3 : ZMod (2 ^ K - 3 ^ m)) ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · refine IsUnit.pow m ?_
    have e : (3 : ZMod (2 ^ K - 3 ^ m)) = ((3 : ℕ) : ZMod (2 ^ K - 3 ^ m)) := by norm_cast
    rw [e, ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    apply gap_not_three K hm
    have h3 : ((3 : ℕ) : ℤ) ∣ ((2 ^ K - 3 ^ m : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
    rw [Nat.cast_sub hlt.le] at h3
    push_cast at h3
    exact h3

/-- **Modulo the gap the composite is `3^m` times a translation `(1 t; 0 1)` fixing the cusp**, `t = S·3^{−m}`. -/
theorem holo_mod_gap_translation (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    ∃ u : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ, (u : ZMod (2 ^ K - 3 ^ patOdd ε K)) = 3 ^ patOdd ε K ∧
      (holo ε K).map (Int.castRingHom (ZMod (2 ^ K - 3 ^ patOdd ε K))) =
        (u : ZMod (2 ^ K - 3 ^ patOdd ε K)) •
          !![1, ((u⁻¹ : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) : ZMod (2 ^ K - 3 ^ patOdd ε K)) * patGap ε K; 0, 1] := by
  obtain ⟨u, hu⟩ := isUnit_three_pow_mod_gap hlt
  refine ⟨u, hu, ?_⟩
  rw [holo_mod_gap ε hlt, ← hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The turn about the cusp has the order of the loop point's denominator**: for any unit `u`, the translation
`u⁻¹ S` mod `D` has additive order `D/gcd(D, S)`, the denominator of `S/D` and the index of the eigenlattice. -/
theorem addOrderOf_gap_translation (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (u : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) :
    addOrderOf (((u⁻¹ : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) : ZMod (2 ^ K - 3 ^ patOdd ε K)) * patGap ε K) =
      (patLoopPt ε K).den := by
  have hD : 2 ^ K - 3 ^ patOdd ε K ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
  have hinj : Function.Injective (AddMonoidHom.mulLeft
      ((u⁻¹ : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) : ZMod (2 ^ K - 3 ^ patOdd ε K))) := by
    intro a b h
    have := congrArg (fun x => (u : ZMod (2 ^ K - 3 ^ patOdd ε K)) * x) h
    simpa using this
  have h1 := addOrderOf_injective _ hinj (patGap ε K : ZMod (2 ^ K - 3 ^ patOdd ε K))
  simp only [AddMonoidHom.coe_mulLeft] at h1
  rw [h1, ZMod.addOrderOf_coe _ hD]
  have hq : patLoopPt ε K = (((patGap ε K : ℕ) : ℤ) : ℚ) / (((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) : ℚ) := by
    rw [patLoopPt, Nat.cast_sub hlt.le]
    push_cast
    rfl
  have hG : ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hD
  rw [hq, den_div_int _ _ hG, Int.natAbs_natCast, Int.gcd_natCast_natCast]

/-- **A cycle is the identity turn**: for a pattern with `3^m < 2^K`, it carries a cycle exactly when the translation of its
composite mod `D` has order `1`. -/
theorem cycle_iff_translation_order_one (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (u : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      addOrderOf (((u⁻¹ : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) : ZMod (2 ^ K - 3 ^ patOdd ε K)) * patGap ε K) = 1 := by
  have hD : ((2 : ℤ) ^ K - 3 ^ patOdd ε K) = ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  rw [AddMonoid.addOrderOf_eq_one_iff, Units.mul_right_eq_zero, pattern_cycle_iff ε hlt, hD,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast]

/-- **Every nontrivial cycle has a gap of at least 7 and a composite that is scalar modulo it.** -/
theorem nontrivial_cycle_scalar {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hnt : ¬(K = 2 ∧ (oddSteps n K).card = 1)) :
    7 ≤ 2 ^ K - 3 ^ patOdd (natPat n) K ∧
      (holo (natPat n) K).map (Int.castRingHom (ZMod (2 ^ K - 3 ^ patOdd (natPat n) K))) =
        Matrix.scalar (Fin 2) ((3 : ZMod (2 ^ K - 3 ^ patOdd (natPat n) K)) ^ patOdd (natPat n) K) := by
  have hlt : 3 ^ patOdd (natPat n) K < 2 ^ K := by
    rw [patOdd_natPat]; exact (three_pow_lt_two_pow hn hK0 hK).2
  refine ⟨by rw [patOdd_natPat]; exact nontrivial_cycle_gap_ge_seven hn hK0 hK hnt, ?_⟩
  refine (cycle_iff_scalar_mod_gap (natPat n) hlt).1 ⟨n, hK, fun i _ => ?_⟩
  simp [natPat]

/-! ## Gap five: a fifth of a turn -/

/-- **Every pattern of three steps, one odd, turns by a fifth**: its translation mod `5` has order exactly `5`. -/
theorem gap_five_translation_order (ε : ℕ → Bool) (hm : patOdd ε 3 = 1) :
    addOrderOf ((patGap ε 3 : ℕ) : ZMod 5) = 5 := by
  rw [ZMod.addOrderOf_coe _ (by norm_num)]
  have h := patGap_not_dvd_five_3_1 ε hm
  have hc : Nat.gcd 5 (patGap ε 3) = 1 :=
    Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h)
  rw [hc, Nat.div_one]

/-- **Every pattern of five steps, three odd, turns by a fifth.** -/
theorem gap_five_translation_order' (ε : ℕ → Bool) (hm : patOdd ε 5 = 3) :
    addOrderOf ((patGap ε 5 : ℕ) : ZMod 5) = 5 := by
  rw [ZMod.addOrderOf_coe _ (by norm_num)]
  have h := patGap_not_dvd_five_5_3 ε hm
  have hc : Nat.gcd 5 (patGap ε 5) = 1 :=
    Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h)
  rw [hc, Nat.div_one]

/-! ## The order of `SL₂(𝔽_p)` and the genus of `X(p)` -/

/-- **`|SL₂(𝔽_p)| = p(p² − 1)`**: Mathlib's order of `GL₂(𝔽_p)` over `|𝔽_p^×| = p − 1`, the determinant being onto. -/
theorem card_SL_two (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have hp := (Fact.out : p.Prime)
  have h2 := hp.two_le
  set φ : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det with hφ
  have hGL : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    have h := Matrix.card_GL_field (𝔽 := ZMod p) 2
    rw [ZMod.card, Fin.prod_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
    convert h
  have e : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) ≃ φ.ker :=
    { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, by
        rw [MonoidHom.mem_ker]; ext; simp [hφ, Matrix.SpecialLinearGroup.toGL]⟩
      invFun := fun g => ⟨((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), by
        have h := g.2
        rw [MonoidHom.mem_ker] at h
        simpa [hφ, Units.ext_iff] using h⟩
      left_inv := fun A => by ext; rfl
      right_inv := fun g => by ext; rfl }
  have hq : Nat.card (GL (Fin 2) (ZMod p) ⧸ φ.ker) = p - 1 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ
      (Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (R := ZMod p))).toEquiv,
      Nat.card_eq_fintype_card]
    convert ZMod.card_units p
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hGL, hq, ← Nat.card_congr e] at hmul
  have hpp : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, sq]
  rw [hpp] at hmul
  have hpos : 0 < p - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hmul]
  ring

/-- The genus of `X(p)` by Riemann–Hurwitz: `1 + (p² − 1)(p − 6)/24`. -/
def genusX (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2 - 1) * ((p : ℚ) - 6) / 24

/-- **Riemann–Hurwitz at prime level**: `(|SL₂(𝔽_p)|/2) · groupArea 2 3 p = 4π(g(p) − 1)`. With `PSL₂(𝔽_p)` as the deck group of
`X(p)` over the table (cited), `g(p)` is the genus of `X(p)`. -/
theorem riemann_hurwitz_level (p : ℕ) [Fact p.Prime] :
    ((Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / 2) * groupArea 2 3 (p : ℕ∞) =
      4 * Real.pi * (((genusX p : ℚ) : ℝ) - 1) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [card_SL_two, groupArea, invOrd_ofNat_vendored, invOrd_ofNat_vendored, invOrd_coe_vendored, genusX]
  push_cast [Nat.cast_sub h1]
  field_simp
  ring

/-- `g(5) = 0`, `g(7) = 3`, `g(11) = 26`, `g(13) = 50`: the icosahedron, Klein's quartic, and the next two. -/
theorem genusX_values : genusX 5 = 0 ∧ genusX 7 = 3 ∧ genusX 11 = 26 ∧ genusX 13 = 50 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [genusX]

/-- **From `p = 7` on the genus is at least `3`.** -/
theorem genusX_ge_three {p : ℕ} (hp : 7 ≤ p) : 3 ≤ genusX p := by
  have h : (7 : ℚ) ≤ p := by exact_mod_cast hp
  unfold genusX
  have h1 : (48 : ℚ) ≤ (p : ℚ) ^ 2 - 1 := by nlinarith
  have h2 : (1 : ℚ) ≤ (p : ℚ) - 6 := by linarith
  have : (48 : ℚ) ≤ ((p : ℚ) ^ 2 - 1) * ((p : ℚ) - 6) := by nlinarith
  linarith

end RH.CollatzTable
