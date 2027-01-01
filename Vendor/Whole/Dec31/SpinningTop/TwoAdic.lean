import Vendor.Whole.Dec31.SpinningTop.OddCusps
import Vendor.Whole.Dec25.CongruentNumbers.PointCount

/-!
# The epoch curve at the prime `2`

Tom, 2026-12-31: "do the prime 2".

The epoch curve `y² = x(x − 1)(x + P/Q)`, `P, Q` coprime. Sage's `local_data(2)` on all coprime pairs with `|P|, Q < 49`, and on families with `v₂` up to `11`, gives this rule (computed, not proved):
for `P, Q` odd it depends only on `v = v₂(P + Q)`: additive for `v ≤ 3`, good with `a₂ = −1` for `v = 4`, split multiplicative for `v ≥ 5`; for `P` even it is additive; for `Q` even it is additive when `v₂(Q)` is odd or `P ≢ Q/2^{v₂(Q)}
(mod 4)`, and otherwise good (`v₂(Q) = 4`) or multiplicative (`v₂(Q) ≥ 6`, split when `P ≡ Q/2^{v₂(Q)} (mod 8)`).

**Proved here**, with Mathlib's `localPolynomial` over `ℚ₂`:
* **`two_odd`**: for `P`, `Q` odd, `a₂ = 1` if `32 ∣ P + Q`, `a₂ = −1` if `16 ∥ P + Q`, and `a₂ = 0` otherwise.
  - `v ≥ 4`: with `x = 4X + 1`, `y = 8Y + 4X`, the curve is `Y² + XY = X³ + 4β X² + β X`, `β = (P + Q)/(16Q)` (`semistable_model`), integral with `c₄ = (1 + 16β)² − 48β` odd. Modulo `2` it is `Y² + XY = X³ + X` (four points,
    `a₂ = −1`) when `β` is odd and `Y² + XY = X³`, a node with tangents `Y(Y + X)`, split (`a₂ = 1`), when `β` is even.
  - `v ≤ 3`: in units of `Q` the curve is the Frey curve of `Q² + PQ` with `Δ = 2^{4+2v}·(odd)`, `4 + 2v < 12`, so that model is minimal (`economical_of_Δ_lt`) and `Δ ≡ c₄ ≡ 0`: additive, `a₂ = 0`.
* **`two_P_even`**: for `P` even with `v₂(P) ≤ 3`, the same model has `Δ = 2^{4+2v₂(P)}·(odd)`: additive, `a₂ = 0`.

**Not here.** `P` divisible by `16`, and `Q` even. For those Sage's rule above is a computation.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve OAI.NumberTheory.Transcendence.Modularity.EC IsLocalRing Polynomial

section Economical

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **A model with `Δ = π^k ε`, `k < 12`, is economical.** -/
theorem economical_of_Δ_lt {M : WeierstrassCurve R} {π ε : R} {k : ℕ} (hπ : maximalIdeal R = Ideal.span {π})
    (hε : IsUnit ε) (hk : k < 12) (hΔ : M.Δ = π ^ k * ε) : Economical K M := by
  intro v N e
  set y : K := ((v.u⁻¹ : Kˣ) : K)
  have hy0 : y ≠ 0 := Units.ne_zero _
  have hN : algebraMap R K N.Δ = y ^ 12 * (algebraMap R K π ^ k * algebraMap R K ε) := by
    rw [← map_Δ, ← e, variableChange_Δ, map_Δ, hΔ, map_mul, map_pow]
  rcases ValuationRing.isInteger_or_isInteger R y with ⟨b, hb⟩ | ⟨c, hc⟩
  · exact ⟨b, hb⟩
  · by_cases hcu : IsUnit c
    · refine ⟨(hcu.unit⁻¹ : Rˣ), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, hc, inv_inv]
    · have hcm : c ∈ maximalIdeal R := (mem_maximalIdeal _).2 hcu
      rw [hπ, Ideal.mem_span_singleton] at hcm
      obtain ⟨w, rfl⟩ := hcm
      have hπ0 : π ≠ 0 := by
        rintro rfl
        rw [Ideal.span_singleton_eq_bot.2 rfl] at hπ
        exact (IsDiscreteValuationRing.not_a_field R) hπ
      have key : N.Δ * (π * w) ^ 12 = π ^ k * ε := by
        apply IsFractionRing.injective R K
        rw [map_mul, map_pow, hN, hc, map_mul, map_pow]
        field_simp
      have e12 : (π * w) ^ 12 = π ^ k * (π ^ (12 - k) * w ^ 12) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le]
      rw [e12] at key
      have h3 : N.Δ * (π ^ (12 - k) * w ^ 12) = ε :=
        mul_left_cancel₀ (pow_ne_zero k hπ0) (by rw [← key]; ring)
      have e1 : π ^ (12 - k) = π * π ^ (11 - k) := by rw [← pow_succ']; congr 1; omega
      have hπu : ¬ IsUnit π := by
        intro hu
        have : π ∈ maximalIdeal R := by rw [hπ]; exact Ideal.mem_span_singleton_self π
        exact (mem_maximalIdeal _).1 this hu
      have : IsUnit (π * (N.Δ * π ^ (11 - k) * w ^ 12)) := by
        rw [show π * (N.Δ * π ^ (11 - k) * w ^ 12) = N.Δ * (π ^ (12 - k) * w ^ 12) by rw [e1]; ring, h3]; exact hε
      exact absurd (isUnit_of_mul_isUnit_left this) hπu

end Economical

/-! ## Two curves over `𝔽₂` -/

local instance (priority := 100000) zmod2DecEq : DecidableEq (ZMod 2) := instDecidableEqFin 2
local instance (priority := 100000) zmod2PairDecEq : DecidableEq (ZMod 2 × ZMod 2) := @instDecidableEqProd _ _ zmod2DecEq zmod2DecEq

/-- `y² + xy = x³ + x` over `𝔽₂`. -/
def twoGood : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 1, 0⟩
/-- `y² + xy = x³` over `𝔽₂`. -/
def twoNode : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 0⟩

theorem twoGood_card : Nat.card twoGood.toAffine.Point = 4 := by
  rw [RH.CongruentNumber.card_point_nonsingular]
  have h : ∀ xy : ZMod 2 × ZMod 2, twoGood.toAffine.Nonsingular xy.1 xy.2 ↔ xy ∈ ({(0, 0), (1, 0), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by
    rintro ⟨x, y⟩
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    fin_cases x <;> fin_cases y <;> decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem redPair_twoGood : redPair twoGood = (-1, 2) := by
  have hΔ : twoGood.Δ ≠ 0 := by rw [show twoGood.Δ = 1 from rfl]; exact one_ne_zero
  rw [redPair, if_pos hΔ, twoGood_card, Nat.card_zmod]
  norm_num

theorem redPair_twoNode : redPair twoNode = (1, 0) := by
  have hΔ : ¬ twoNode.Δ ≠ 0 := by rw [show twoNode.Δ = 0 from rfl]; exact not_not.2 rfl
  have hc : twoNode.c₄ ≠ 0 := by rw [show twoNode.c₄ = 1 from rfl]; exact one_ne_zero
  have ht : tangentPoly twoNode = X * (X + C 1) := by
    rw [tangentPoly, show twoNode.c₄ = 1 from rfl, show twoNode.a₁ = 1 from rfl, show twoNode.b₆ = 0 from rfl,
      show twoNode.b₂ = 1 from rfl, show twoNode.b₄ = 0 from rfl, show twoNode.a₂ = 0 from rfl]
    simp; ring
  rw [redPair, if_neg hΔ, if_pos hc, if_pos (by rw [ht]; exact (Splits.X).mul (Splits.X_add_C 1))]

/-! ## The prime `2` -/

section Two

variable {P Q : ℤ}

theorem two_unit {n : ℤ} (h : Odd n) : IsUnit (n : ℤ_[2]) :=
  (RH.CongruentNumber.isUnit_intCast_iff 2 n).2 (by rw [Nat.cast_ofNat, ← even_iff_two_dvd]; exact Int.not_even_iff_odd.2 h)

theorem two_mem : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
  have := p_mem (p := 2); simpa using this

theorem epoch_two (x : ℚ) : (epochCurve x).baseChange ℚ_[2] = freyAB 1 (algebraMap ℚ ℚ_[2] x) := epoch_baseChange x 2

/-- The reduction pair of an integral model over `ℤ₂`, moved to `𝔽₂`. -/
theorem redPair_two (M : WeierstrassCurve ℤ_[2]) :
    redPair (M.map (residue ℤ_[2])) = redPair (M.map ((PadicInt.residueField (p := 2)).toRingHom.comp (residue ℤ_[2]))) := by
  rw [← WeierstrassCurve.map_map, redPair_equiv]

theorem apAt_of_pair {x : ℚ} [hE : (epochCurve x).IsElliptic] {M : WeierstrassCurve ℤ_[2]} (hM : IsModel ((epochCurve x).baseChange ℚ_[2]) M) {a d : ℤ}
    (h : redPair (M.map (residue ℤ_[2])) = (a, d)) : apAt (epochCurve x) 2 = a := by
  have hE' : ((epochCurve x).baseChange ℚ_[2]).IsElliptic := by unfold WeierstrassCurve.baseChange; infer_instance
  rw [apAt, dif_pos Nat.prime_two]
  have := localPolynomial_eq (R := ℤ_[2]) (E := (epochCurve x).baseChange ℚ_[2])
  rw [hM.localPair_eq, h] at this
  rw [this]
  simp [Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X]

/-- **The semistable model at `2`.** With `P + Q = 16 m` and `β Q = m` in `ℤ₂`, `x = 4X + 1`, `y = 8Y + 4X` takes the epoch curve to `Y² + XY = X³ + 4β X² + β X`. -/
theorem semistable_model {m : ℤ} (hs : P + Q = 16 * m) (hQo : Odd Q) {β : ℤ_[2]} (hβ : β * (Q : ℤ_[2]) = m) :
    IsModel ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[2]) ⟨1, 4 * β, 0, β, 0⟩ := by
  have hQ0 : (Q : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 (by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩)
  have hβv : algebraMap ℤ_[2] ℚ_[2] β = (m : ℚ_[2]) / Q := by
    have := congrArg (algebraMap ℤ_[2] ℚ_[2]) hβ
    rw [map_mul, map_intCast, map_intCast] at this
    rw [← this]; field_simp
  have hPv : (P : ℚ_[2]) = 16 * m - Q := by have := congrArg (fun n : ℤ => (n : ℚ_[2])) hs; push_cast at this; linear_combination this
  refine ⟨⟨⟨Units.mk0 2 two_ne_zero, 1, 1, 0⟩, ?_⟩, economical_of_semistable ℚ_[2] (Or.inr ?_)⟩
  · rw [epoch_two, map_div₀, map_intCast, map_intCast, hPv]
    ext <;> simp only [variableChange_def, freyAB, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul, map_ofNat, map_one, map_zero, hβv, Units.val_inv_eq_inv_val,
      Units.val_mk0] <;> field_simp <;> ring
  · have e : (⟨1, 4 * β, 0, β, 0⟩ : WeierstrassCurve ℤ_[2]).c₄ = 1 + 2 * (16 * β + 128 * β ^ 2 - 24 * β) := by
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [e]; exact add_unit_of_mem isUnit_one (Ideal.mul_mem_right _ _ two_mem)

theorem reduce_semistable {m : ℤ} (hQo : Odd Q) {β : ℤ_[2]} (hβ : β * (Q : ℤ_[2]) = m) :
    (⟨1, 4 * β, 0, β, 0⟩ : WeierstrassCurve ℤ_[2]).map ((PadicInt.residueField (p := 2)).toRingHom.comp (residue ℤ_[2])) =
      ⟨1, 0, 0, (m : ZMod 2), 0⟩ := by
  set f := (PadicInt.residueField (p := 2)).toRingHom.comp (residue ℤ_[2])
  have hfQ : f (Q : ℤ_[2]) = 1 := by
    rw [map_intCast]; obtain ⟨k, rfl⟩ := hQo; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  have hfβ : f β = (m : ZMod 2) := by
    have := congrArg f hβ; rw [map_mul, hfQ, mul_one, map_intCast] at this; exact this
  have hf4 : f (4 * β) = 0 := by rw [map_mul, map_ofNat, show (4 : ZMod 2) = 0 from rfl, zero_mul]
  ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_one, map_zero, hf4, hfβ]

/-- **Good at `2`**: for `P`, `Q` odd with `16 ∥ P + Q`, `a₂ = −1`. -/
theorem two_good {m : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hQo : Odd Q) (hs : P + Q = 16 * m) (hm : Odd m) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = -1 := by
  have hQ : Q ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨w, hw⟩ := (two_unit hQo).exists_left_inv
  have hβ : ((m : ℤ_[2]) * w) * (Q : ℤ_[2]) = m := by rw [mul_assoc, hw, mul_one]
  refine apAt_of_pair (semistable_model hs hQo hβ) (d := 2) ?_
  rw [redPair_two, reduce_semistable hQo hβ]
  have : ((m : ZMod 2)) = 1 := by obtain ⟨k, rfl⟩ := hm; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  rw [this]; exact redPair_twoGood

/-- **Split multiplicative at `2`**: for `P`, `Q` odd with `32 ∣ P + Q`, `a₂ = 1`. -/
theorem two_split {m : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hQo : Odd Q) (hs : P + Q = 16 * m) (hm : Even m) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 1 := by
  have hQ : Q ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨w, hw⟩ := (two_unit hQo).exists_left_inv
  have hβ : ((m : ℤ_[2]) * w) * (Q : ℤ_[2]) = m := by rw [mul_assoc, hw, mul_one]
  refine apAt_of_pair (semistable_model hs hQo hβ) (d := 0) ?_
  rw [redPair_two, reduce_semistable hQo hβ]
  have : ((m : ZMod 2)) = 0 := by obtain ⟨k, rfl⟩ := hm; push_cast; rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [this]; exact redPair_twoNode

/-- **Additive at `2`**: the Frey model in units of `Q` with `Δ = 2^k·(unit)`, `k < 12`, `k ≥ 1`. -/
theorem two_additive (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 12) {ε : ℤ_[2]} (hε : IsUnit ε)
    (hΔ : 16 * ((Q : ℤ_[2]) ^ 8 * (P : ℤ_[2]) ^ 2 * ((P : ℤ_[2]) + Q) ^ 2) = 2 ^ k * ε) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  haveI := epoch_elliptic hP hQ h1
  have hQ0 : (Q : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 hQ
  set M := freyAB ((Q : ℤ_[2]) ^ 2) ((P : ℤ_[2]) * Q)
  have hMΔ : M.Δ = (2 : ℤ_[2]) ^ k * ε := by rw [RH.FreyStitch.freyAB_Δ, ← hΔ]; ring
  have hπ : maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by have := PadicInt.maximalIdeal_eq_span_p (p := 2); simpa using this
  have hM : IsModel ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[2]) M := by
    refine ⟨⟨(⟨Units.mk0 (Q : ℚ_[2]) hQ0, 0, 0, 0⟩ : VariableChange ℚ_[2])⁻¹, ?_⟩, economical_of_Δ_lt hπ hε hk hMΔ⟩
    rw [epoch_two, map_div₀, map_intCast, map_intCast, ← integer_epoch_curve, ← epoch_model (P : ℚ_[2]) hQ0, inv_smul_smul,
      RH.FreyCollapse.freyAB_map]
    simp
  have hres : ∀ z : ℤ_[2], z ∈ maximalIdeal ℤ_[2] → residue ℤ_[2] z = 0 := fun z hz => (residue_eq_zero_iff z).2 hz
  have hΔ0 : (M.map (residue ℤ_[2])).Δ = 0 := by
    rw [map_Δ, hMΔ]; exact hres _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ two_mem _ (by omega)))
  have hc0 : (M.map (residue ℤ_[2])).c₄ = 0 := by
    rw [map_c₄, RH.FreyStitch.freyAB_c₄]
    refine hres _ (Ideal.mul_mem_right _ _ ?_)
    rw [show (16 : ℤ_[2]) = 2 ^ 4 by norm_num]; exact Ideal.pow_mem_of_mem _ two_mem _ (by omega)
  refine apAt_of_pair hM (d := 0) ?_
  rw [redPair, if_neg (not_not.2 hΔ0), if_neg (not_not.2 hc0)]

theorem odd_cast_unit {n : ℤ} (h : Odd n) : IsUnit (n : ℤ_[2]) := two_unit h

/-- **The prime `2` for `P`, `Q` odd**: `a₂ = 1` if `32 ∣ P + Q`, `−1` if `16 ∥ P + Q`, `0` otherwise. -/
theorem two_odd (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hPo : Odd P) (hQo : Odd Q) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = if (32 : ℤ) ∣ P + Q then 1 else if (16 : ℤ) ∣ P + Q then -1 else 0 := by
  have hQ : Q ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩
  obtain ⟨p, rfl⟩ := hPo
  obtain ⟨q, rfl⟩ := hQo
  set s := 2 * p + 1 + (2 * q + 1) with hsd
  split_ifs with h32 h16
  · obtain ⟨t, ht⟩ := h32
    exact two_split hc hP h1 ⟨_, rfl⟩ (m := 2 * t) (by rw [← hsd, ht]; ring) ⟨t, by ring⟩
  · obtain ⟨m, hm⟩ := h16
    refine two_good hc hP h1 ⟨_, rfl⟩ hm ?_
    rw [Int.odd_iff]; omega
  · -- `s = 2^j · o`, `j ∈ {1, 2, 3}`, `o` odd
    have hunit : ∀ o : ℤ, o % 2 = 1 → IsUnit (((2 * q + 1) ^ 8 * (2 * p + 1) ^ 2 * o ^ 2 : ℤ) : ℤ_[2]) := fun o ho =>
      odd_cast_unit (by
        refine ((Odd.pow ⟨q, rfl⟩).mul (Odd.pow ⟨p, rfl⟩)).mul (Odd.pow (Int.odd_iff.2 ho)))
    have key : ∀ (j : ℕ) (o : ℤ), 1 ≤ j → j ≤ 3 → o % 2 = 1 → s = 2 ^ j * o → apAt (epochCurve (((2 * p + 1 : ℤ) : ℚ) / ((2 * q + 1 : ℤ) : ℚ))) 2 = 0 :=
      fun j o hj1 hj3 ho hso => two_additive hP hQ h1 (k := 4 + 2 * j) (by omega) (by omega) (hunit o ho) (by
        rw [show (((2 * p + 1 : ℤ) : ℤ_[2]) + ((2 * q + 1 : ℤ) : ℤ_[2])) = ((s : ℤ) : ℤ_[2]) by push_cast [hsd]; ring, hso]
        push_cast; ring)
    by_cases h4 : s % 4 = 0
    · by_cases h8 : s % 8 = 0
      · exact key 3 (s / 8) (by norm_num) le_rfl (by omega) (by omega)
      · exact key 2 (s / 4) (by norm_num) (by norm_num) (by omega) (by omega)
    · exact key 1 (s / 2) le_rfl (by norm_num) (by omega) (by omega)

/-- **The prime `2` for `P` even with `16 ∤ P`**: additive, `a₂ = 0`. -/
theorem two_P_even (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hPe : Even P) (h16 : ¬ (16 : ℤ) ∣ P) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  have hQo : Odd Q := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    exact not_both Nat.prime_two hc (by simpa using even_iff_two_dvd.1 hPe) (by simpa using even_iff_two_dvd.1 h)
  have hQ : Q ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩
  have hsum : Odd (P + Q) := hPe.add_odd hQo
  obtain ⟨q, rfl⟩ := hQo
  have hunit : ∀ o : ℤ, o % 2 = 1 → IsUnit (((2 * q + 1) ^ 8 * o ^ 2 * (P + (2 * q + 1)) ^ 2 : ℤ) : ℤ_[2]) := fun o ho =>
    odd_cast_unit (((Odd.pow ⟨q, rfl⟩).mul (Odd.pow (Int.odd_iff.2 ho))).mul (Odd.pow hsum))
  have key : ∀ (j : ℕ) (o : ℤ), 1 ≤ j → j ≤ 3 → o % 2 = 1 → P = 2 ^ j * o → apAt (epochCurve ((P : ℚ) / ((2 * q + 1 : ℤ) : ℚ))) 2 = 0 :=
    fun j o hj1 hj3 ho hPo => two_additive hP hQ h1 (k := 4 + 2 * j) (by omega) (by omega) (hunit o ho) (by
      have e : ((P : ℤ) : ℤ_[2]) = ((2 ^ j * o : ℤ) : ℤ_[2]) := by rw [← hPo]
      rw [e]; push_cast; rw [show ((2 : ℤ_[2]) ^ j * o + (2 * q + 1)) = ((P + (2 * q + 1) : ℤ) : ℤ_[2]) by rw [hPo]; push_cast; ring]
      push_cast; ring)
  have h2 : P % 2 = 0 := by obtain ⟨r, hr⟩ := hPe; omega
  by_cases h4 : P % 4 = 0
  · by_cases h8 : P % 8 = 0
    · exact key 3 (P / 8) (by norm_num) le_rfl (by omega) (by omega)
    · exact key 2 (P / 4) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact key 1 (P / 2) le_rfl (by norm_num) (by omega) (by omega)

end Two

end RH.SpinningTop
