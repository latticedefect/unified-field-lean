import Vendor.Whole.Dec31.SpinningTop.TwoAdic

/-!
# The epoch curve at `2`: `16 ∣ P`, and `Q` even

Tom, 2026-12-31: "Yes, prove them" (the two remaining cases at `2`).

**Minimality at `2`** (no smaller integral model), three criteria for a model `M` over `ℤ₂`:
* `Δ = 2^k·unit` with `k < 12` (`economical_of_Δ_lt`, `TwoAdic.lean`);
* **`econ_c4_64`**: `c₄ = 64·unit`. A smaller model would have `c₄ ≡ 4 (mod 8)`, and no integral model does, since `c₄ ≡ b₂² (mod 8)` and `b₂ ≡ a₁² (mod 4)` (`c4_ne_four`);
* **`econ_kraus`**: `c₄ = 16·unit` and `c₆ = 64γ` with `γ ≡ 1 (mod 4)`. A smaller model would have `c₄` a unit, so `a₁` odd and `c₆ ≡ −a₁⁶ ≡ 3 (mod 4)` (`kraus_c₆`), while its `c₆` is `γ` times a sixth power of a unit, `≡ 1`.

**The cases** (`Q = 2^v Q'`, `Q'` odd, so `P` odd):
* **`two_P_16`**: `Q` odd, `16 ∣ P`: the Frey model of `Q² + PQ` satisfies `econ_kraus`; additive, `a₂ = 0`.
* **`two_Q_odd`**: `v` odd: in units of `2^{(v+1)/2} Q'` the model `freyAB(4^{(v+1)/2} Q'², 2PQ')` has `c₄ = 64·unit` (`econ_c4_64`); additive, `a₂ = 0`.
* **`two_Q_two`**: `v = 2`: `freyAB(4Q'², PQ')` has `Δ = 2⁸·unit`; additive, `a₂ = 0`.
* **`two_Q_even_add`**: `v = 2k ≥ 4`, `PQ' ≡ 3 (mod 4)`: `freyAB(4^k Q'², PQ')` satisfies `econ_kraus`; additive, `a₂ = 0`.
* **`two_Q_semistable`**: `v = 2k ≥ 4`, `PQ' = 4t + 1`: with `x = (2σ)² X`, `y = (2σ)³ Y + (2σ)² σ X`, `σ = 1/(2^k Q')`, the curve is `Y² + XY = X³ + (t − 4^{k−1}Q'²) X² − 4^{k−2} P Q'³ X`, with `c₄` odd. Modulo `2`:
  at `v = 4`, `Y² + XY = X³ + t X² + X`, good with `a₂ = −1` (`t` even) or `a₂ = 1` (`t` odd, two points); at `v ≥ 6`, `Y² + XY = X³ + t X²`, a node, split (`a₂ = 1`) for `t` even and non-split (`a₂ = −1`, tangents `X² + X + 1`) for `t` odd.

With `TwoAdic.lean` every coprime `P, Q` is covered. The rule agrees with Sage's `local_data(2)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve OAI.NumberTheory.Transcendence.Modularity.EC IsLocalRing Polynomial

local instance (priority := 100000) zmod2DecEq' : DecidableEq (ZMod 2) := instDecidableEqFin 2
local instance (priority := 100000) zmod2PairDecEq' : DecidableEq (ZMod 2 × ZMod 2) := @instDecidableEqProd _ _ zmod2DecEq' zmod2DecEq'
local instance (priority := 100000) zmod4DecEq : DecidableEq (ZMod 4) := instDecidableEqFin 4
local instance (priority := 100000) zmod8DecEq : DecidableEq (ZMod 8) := instDecidableEqFin 8

/-! ## Reduction modulo `4` and `8` -/

/-- `ℤ₂ → ℤ/4`. -/
def φ4 : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2
/-- `ℤ₂ → ℤ/8`. -/
def φ8 : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3

/-- **For an integral model with `c₄` a unit, `c₆ ≡ 3 (mod 4)`.** -/
theorem kraus_c₆ (N : WeierstrassCurve ℤ_[2]) (h : IsUnit N.c₄) : φ4 N.c₆ = 3 := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hc4 : φ4 N.c₄ = φ4 N.a₁ ^ 4 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, map_sub, map_mul, map_pow, map_add, map_ofNat]
    linear_combination (2 * φ4 N.a₁ ^ 2 * φ4 N.a₂ + 4 * φ4 N.a₂ ^ 2 - 6 * φ4 N.b₄) * h4
  have hc6 : φ4 N.c₆ = -φ4 N.a₁ ^ 6 := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, map_sub, map_mul, map_pow, map_add, map_ofNat, map_neg]
    linear_combination (-3 * φ4 N.a₁ ^ 4 * φ4 N.a₂ - 12 * φ4 N.a₁ ^ 2 * φ4 N.a₂ ^ 2 - 16 * φ4 N.a₂ ^ 3 +
      9 * (φ4 N.a₁ ^ 2 + 4 * φ4 N.a₂) * φ4 N.b₄ - 54 * φ4 N.b₆) * h4
  have hu : φ4 N.a₁ ^ 4 * φ4 v = 1 := by rw [← hc4, ← map_mul, hv, map_one]
  have key : ∀ x w : ZMod 4, x ^ 4 * w = 1 → -x ^ 6 = 3 := by decide
  rw [hc6]; exact key _ _ hu

/-- **No integral model has `c₄ ≡ 4 (mod 8)`.** -/
theorem c4_ne_four (N : WeierstrassCurve ℤ_[2]) : φ8 N.c₄ ≠ 4 := by
  have h24 : (24 : ZMod 8) = 0 := rfl
  have hc4 : φ8 N.c₄ = (φ8 N.a₁ ^ 2 + 4 * φ8 N.a₂) ^ 2 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, map_sub, map_mul, map_pow, map_add, map_ofNat]
    rw [h24, zero_mul, sub_zero]
  have key : ∀ x y : ZMod 8, (x ^ 2 + 4 * y) ^ 2 ≠ 4 := by decide
  rw [hc4]; exact key _ _

/-! ## Economical models at `2` -/

theorem two_ne : (2 : ℤ_[2]) ≠ 0 := two_ne_zero

theorem maxIdeal_two : maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
  have := PadicInt.maximalIdeal_eq_span_p (p := 2); simpa using this

/-- A model is economical unless a smaller model, `N` with `N.c₄ (2w)⁴ = M.c₄` and `N.c₆ (2w)⁶ = M.c₆`, exists. -/
theorem econ_of {M : WeierstrassCurve ℤ_[2]}
    (h : ∀ (N : WeierstrassCurve ℤ_[2]) (w : ℤ_[2]), N.c₄ * (2 * w) ^ 4 = M.c₄ → N.c₆ * (2 * w) ^ 6 = M.c₆ → False) :
    Economical ℚ_[2] M := by
  intro v N e
  set y : ℚ_[2] := ((v.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2])
  have hy0 : y ≠ 0 := Units.ne_zero _
  have hN4 : algebraMap ℤ_[2] ℚ_[2] N.c₄ = y ^ 4 * algebraMap ℤ_[2] ℚ_[2] M.c₄ := by
    rw [← map_c₄, ← e, variableChange_c₄, map_c₄]
  have hN6 : algebraMap ℤ_[2] ℚ_[2] N.c₆ = y ^ 6 * algebraMap ℤ_[2] ℚ_[2] M.c₆ := by
    rw [← map_c₆, ← e, variableChange_c₆, map_c₆]
  rcases ValuationRing.isInteger_or_isInteger ℤ_[2] y with ⟨b, hb⟩ | ⟨c, hc⟩
  · exact ⟨b, hb⟩
  · by_cases hcu : IsUnit c
    · refine ⟨(hcu.unit⁻¹ : ℤ_[2]ˣ), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, hc, inv_inv]
    · have hcm : c ∈ maximalIdeal ℤ_[2] := (mem_maximalIdeal _).2 hcu
      rw [maxIdeal_two, Ideal.mem_span_singleton] at hcm
      obtain ⟨w, rfl⟩ := hcm
      exfalso
      refine h N w (IsFractionRing.injective ℤ_[2] ℚ_[2] ?_) (IsFractionRing.injective ℤ_[2] ℚ_[2] ?_)
      · rw [map_mul, map_pow, hN4, hc]; field_simp
      · rw [map_mul, map_pow, hN6, hc]; field_simp

theorem unit_of_two_mul {w : ℤ_[2]} (h : ¬ IsUnit w) : ∃ w', w = 2 * w' := by
  have : w ∈ maximalIdeal ℤ_[2] := (mem_maximalIdeal _).2 h
  rw [maxIdeal_two, Ideal.mem_span_singleton] at this
  obtain ⟨w', rfl⟩ := this; exact ⟨w', rfl⟩

theorem not_unit_two_mul (x : ℤ_[2]) : ¬ IsUnit (2 * x) := fun h =>
  (mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ two_mem) h

/-- **Kraus at `2`**: `c₄ = 16·unit` and `c₆ = 64γ`, `γ ≡ 1 (mod 4)`, make a model economical. -/
theorem econ_kraus {M : WeierstrassCurve ℤ_[2]} {ε γ : ℤ_[2]} (hε : IsUnit ε) (hc4 : M.c₄ = 16 * ε) (hc6 : M.c₆ = 64 * γ) (hγ : φ4 γ = 1) :
    Economical ℚ_[2] M := by
  refine econ_of fun N w k4 k6 => ?_
  have e4 : N.c₄ * w ^ 4 = ε := mul_left_cancel₀ (show (16 : ℤ_[2]) ≠ 0 by norm_num) (by rw [← hc4, ← k4]; ring)
  have e6 : N.c₆ * w ^ 6 = γ := mul_left_cancel₀ (show (64 : ℤ_[2]) ≠ 0 by norm_num) (by rw [← hc6, ← k6]; ring)
  have hN : IsUnit N.c₄ := isUnit_of_mul_isUnit_left (e4 ▸ hε)
  have hw : IsUnit w := (isUnit_pow_iff (by norm_num : (4 : ℕ) ≠ 0)).1 (isUnit_of_mul_isUnit_right (e4 ▸ hε))
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have hw4 : φ4 w * φ4 w' = 1 := by rw [← map_mul, hw', map_one]
  have key : ∀ a b : ZMod 4, a * b = 1 → 3 * a ^ 6 ≠ 1 := by decide
  apply key _ _ hw4
  rw [← kraus_c₆ N hN, ← map_pow, ← map_mul, e6, hγ]

/-- **`c₄ = 64·unit` makes a model economical at `2`.** -/
theorem econ_c4_64 {M : WeierstrassCurve ℤ_[2]} {ε : ℤ_[2]} (hε : IsUnit ε) (hc4 : M.c₄ = 64 * ε) : Economical ℚ_[2] M := by
  refine econ_of fun N w k4 k6 => ?_
  have e4 : N.c₄ * w ^ 4 = 4 * ε := mul_left_cancel₀ (show (16 : ℤ_[2]) ≠ 0 by norm_num) (by rw [show (16 : ℤ_[2]) * (4 * ε) = 64 * ε by ring, ← hc4, ← k4]; ring)
  by_cases hw : IsUnit w
  · obtain ⟨w', hw'⟩ := hw.exists_right_inv
    obtain ⟨ε', hε'⟩ := hε.exists_right_inv
    have h1 : φ8 w * φ8 w' = 1 := by rw [← map_mul, hw', map_one]
    have h2 : φ8 ε * φ8 ε' = 1 := by rw [← map_mul, hε', map_one]
    have key : ∀ a b e f c : ZMod 8, a * b = 1 → e * f = 1 → c * a ^ 4 = 4 * e → c = 4 := by decide
    exact c4_ne_four N (key _ _ _ _ _ h1 h2 (by rw [← map_pow, ← map_mul, e4, map_mul, map_ofNat]))
  · obtain ⟨w', rfl⟩ := unit_of_two_mul hw
    have : ε = 2 * (2 * N.c₄ * w' ^ 4) := mul_left_cancel₀ (show (4 : ℤ_[2]) ≠ 0 by norm_num) (by rw [← e4]; ring)
    exact not_unit_two_mul _ (this ▸ hε)

/-! ## More curves over `𝔽₂` -/

/-- `y² + xy = x³ + x² + x` over `𝔽₂`: two points. -/
def twoGood' : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 1, 0⟩
/-- `y² + xy = x³ + x²` over `𝔽₂`: a non-split node. -/
def twoNode' : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 0⟩

theorem twoGood'_card : Nat.card twoGood'.toAffine.Point = 2 := by
  rw [RH.CongruentNumber.card_point_nonsingular]
  have h : ∀ xy : ZMod 2 × ZMod 2, twoGood'.toAffine.Nonsingular xy.1 xy.2 ↔ xy ∈ ({(0, 0)} : Finset (ZMod 2 × ZMod 2)) := by
    rintro ⟨x, y⟩
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    fin_cases x <;> fin_cases y <;> decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem redPair_twoGood' : redPair twoGood' = (1, 2) := by
  have hΔ : twoGood'.Δ ≠ 0 := by rw [show twoGood'.Δ = 1 from rfl]; exact one_ne_zero
  rw [redPair, if_pos hΔ, twoGood'_card, Nat.card_zmod]
  norm_num

theorem redPair_twoNode' : redPair twoNode' = (-1, 0) := by
  have hΔ : ¬ twoNode'.Δ ≠ 0 := by rw [show twoNode'.Δ = 0 from rfl]; exact not_not.2 rfl
  have hc : twoNode'.c₄ ≠ 0 := by rw [show twoNode'.c₄ = 1 from rfl]; exact one_ne_zero
  have ht : tangentPoly twoNode' = X ^ 2 + X + 1 := by
    rw [tangentPoly, show twoNode'.c₄ = 1 from rfl, show twoNode'.a₁ = 1 from rfl, show twoNode'.b₆ = 0 from rfl,
      show twoNode'.b₂ = 1 from rfl, show twoNode'.b₄ = 0 from rfl, show twoNode'.a₂ = 1 from rfl]
    have : (C (-1 : ZMod 2)) = 1 := by rw [show (-1 : ZMod 2) = 1 from rfl, C_1]
    simp only [map_one, one_mul, mul_one, mul_zero, sub_zero, zero_add]
    try rw [sub_eq_add_neg]
    rw [show (-1 : (ZMod 2)[X]) = C (-1) by rw [C_neg, C_1], this]
  have hns : ¬ (tangentPoly twoNode').Splits := by
    rw [ht]; intro hs
    have hdeg : degree (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
      rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = C 1 * X ^ 2 + C 1 * X + C 1 by simp, degree_quadratic one_ne_zero]
      simp
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero hdeg
    simp only [eval_add, eval_pow, eval_X, eval_one] at ha
    revert ha; revert a; decide
  rw [redPair, if_neg hΔ, if_pos hc, if_neg hns]

/-! ## `16 ∣ P` -/

section Cases

variable {P Q : ℤ}

theorem frey_units_iso (hQ : Q ≠ 0) :
    ∃ v : VariableChange ℚ_[2], v • (epochCurve ((P : ℚ) / Q)).baseChange ℚ_[2] = (freyAB ((Q : ℤ_[2]) ^ 2) ((P : ℤ_[2]) * Q)).map (algebraMap ℤ_[2] ℚ_[2]) := by
  have hQ0 : (Q : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 hQ
  refine ⟨(⟨Units.mk0 (Q : ℚ_[2]) hQ0, 0, 0, 0⟩ : VariableChange ℚ_[2])⁻¹, ?_⟩
  rw [epoch_two, map_div₀, map_intCast, map_intCast, ← integer_epoch_curve, ← epoch_model (P : ℚ_[2]) hQ0, inv_smul_smul,
    RH.FreyCollapse.freyAB_map]
  simp

theorem ap_zero_of_model {x : ℚ} [(epochCurve x).IsElliptic] {M : WeierstrassCurve ℤ_[2]} (hM : IsModel ((epochCurve x).baseChange ℚ_[2]) M)
    (hΔ : M.Δ ∈ maximalIdeal ℤ_[2]) (hc : M.c₄ ∈ maximalIdeal ℤ_[2]) : apAt (epochCurve x) 2 = 0 := by
  have hres : ∀ z : ℤ_[2], z ∈ maximalIdeal ℤ_[2] → residue ℤ_[2] z = 0 := fun z hz => (residue_eq_zero_iff z).2 hz
  refine apAt_of_pair hM (d := 0) ?_
  rw [redPair, if_neg (not_not.2 (by rw [map_Δ]; exact hres _ hΔ)), if_neg (not_not.2 (by rw [map_c₄]; exact hres _ hc))]

theorem mem16 (z : ℤ_[2]) : 16 * z ∈ maximalIdeal ℤ_[2] := by
  rw [show (16 : ℤ_[2]) = 2 * 8 by norm_num, mul_assoc]; exact Ideal.mul_mem_right _ _ two_mem

theorem zmod4_int (n : ℤ) : φ4 (n : ℤ_[2]) = (n : ZMod 4) := map_intCast _ _

/-- **`Q` odd and `16 ∣ P`: additive at `2`.** -/
theorem two_P_16 (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hQo : Odd Q) {P₁ : ℤ} (hP16 : P = 16 * P₁) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  have hQ : Q ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQo) ⟨0, rfl⟩
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨q, rfl⟩ := hQo
  subst hP16
  set M := freyAB (((2 * q + 1 : ℤ) : ℤ_[2]) ^ 2) (((16 * P₁ : ℤ) : ℤ_[2]) * ((2 * q + 1 : ℤ) : ℤ_[2]))
  have hc4 : M.c₄ = 16 * (((2 * q + 1) ^ 4 + 16 * P₁ * (2 * q + 1) ^ 3 + 256 * P₁ ^ 2 * (2 * q + 1) ^ 2 : ℤ) : ℤ_[2]) := by
    rw [RH.FreyStitch.freyAB_c₄]; push_cast; ring
  have hc6 : M.c₆ = 64 * ((((2 * q + 1) ^ 2 - 16 * P₁ * (2 * q + 1)) * ((2 * q + 1) ^ 2 + 32 * P₁ * (2 * q + 1)) *
      ((2 * q + 1) ^ 2 + 8 * P₁ * (2 * q + 1)) : ℤ) : ℤ_[2]) := by
    simp only [M, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, freyAB]; push_cast; ring
  have hε : IsUnit (((2 * q + 1) ^ 4 + 16 * P₁ * (2 * q + 1) ^ 3 + 256 * P₁ ^ 2 * (2 * q + 1) ^ 2 : ℤ) : ℤ_[2]) :=
    two_unit (by rw [Int.odd_iff]; have : (2 * q + 1) % 2 = 1 := by omega
                 simp [Int.add_emod, Int.mul_emod, pow_succ, this])
  have hγ : φ4 ((((2 * q + 1) ^ 2 - 16 * P₁ * (2 * q + 1)) * ((2 * q + 1) ^ 2 + 32 * P₁ * (2 * q + 1)) *
      ((2 * q + 1) ^ 2 + 8 * P₁ * (2 * q + 1)) : ℤ) : ℤ_[2]) = 1 := by
    rw [zmod4_int]; push_cast
    generalize (q : ZMod 4) = a; generalize (P₁ : ZMod 4) = b
    revert a b; decide
  obtain ⟨v, hv⟩ := frey_units_iso (P := 16 * P₁) (Q := 2 * q + 1) hQ
  have hM : IsModel ((epochCurve (((16 * P₁ : ℤ) : ℚ) / ((2 * q + 1 : ℤ) : ℚ))).baseChange ℚ_[2]) M := ⟨⟨v, hv⟩, econ_kraus hε hc4 hc6 hγ⟩
  refine ap_zero_of_model hM ?_ (by rw [hc4]; exact mem16 _)
  rw [RH.FreyStitch.freyAB_Δ]; exact mem16 _


/-! ## `Q` even -/

theorem odd_of_even_Q (hc : IsCoprime P Q) {v : ℕ} {Q' : ℤ} (hQe : Q = 2 ^ v * Q') (hv : 1 ≤ v) : Odd P := by
  by_contra h
  rw [Int.not_odd_iff_even] at h
  exact not_both Nat.prime_two hc (by simpa using even_iff_two_dvd.1 h)
    (by rw [hQe]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)

theorem zmod2_odd {n : ℤ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨m, rfl⟩ := h; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring

theorem zmod2_even {n : ℤ} (h : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨m, rfl⟩ := h; push_cast; rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- **The rescaled model at `2`.** With `x = σ² X`, the epoch curve is the Frey curve of the roots `0, 1/σ², −u/σ²`. -/
theorem rescale_two {x σ : ℚ_[2]} (hσ : σ ≠ 0) :
    (⟨Units.mk0 σ hσ, 0, 0, 0⟩ : VariableChange ℚ_[2]) • freyAB 1 x = freyAB (1 / σ ^ 2) (x / σ ^ 2) := by
  ext <;> simp [variableChange_def, freyAB] <;> field_simp <;> ring

theorem iso_rescaled {v : ℕ} {Q' : ℤ} (hQe : Q = 2 ^ v * Q') (hQ'0 : Q' ≠ 0) {m : ℕ} {A B : ℤ}
    (hA : (A : ℚ_[2]) = 2 ^ (2 * m) * (Q' : ℚ_[2]) ^ 2) (hB : (B : ℚ_[2]) = (P : ℚ_[2]) * 2 ^ (2 * m) * Q' / 2 ^ v) :
    ∃ w : VariableChange ℚ_[2], w • (epochCurve ((P : ℚ) / Q)).baseChange ℚ_[2] = (freyAB (A : ℤ_[2]) (B : ℤ_[2])).map (algebraMap ℤ_[2] ℚ_[2]) := by
  have hQ'v : (Q' : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 hQ'0
  have hσ : (1 / (2 ^ m * (Q' : ℚ_[2]))) ≠ 0 := one_div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'v)
  refine ⟨⟨Units.mk0 _ hσ, 0, 0, 0⟩, ?_⟩
  rw [epoch_two, rescale_two, RH.FreyCollapse.freyAB_map, map_intCast, map_intCast, hA, hB, map_div₀, map_intCast, map_intCast, hQe]
  congr 1 <;> push_cast <;> field_simp <;> ring

/-- **`Q` divisible by `2` an odd number of times: additive at `2`.** -/
theorem two_Q_odd (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) {k : ℕ} {Q' : ℤ} (hQe : Q = 2 ^ (2 * k + 1) * Q') (hQ'o : Odd Q') :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  have hPo := odd_of_even_Q hc hQe (by omega)
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQ'o) ⟨0, rfl⟩
  have hQ : Q ≠ 0 := by rw [hQe]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'0
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨w, hw⟩ := iso_rescaled (P := P) hQe hQ'0 (m := k + 1) (A := 2 ^ (2 * (k + 1)) * Q' ^ 2) (B := 2 * P * Q') (by push_cast; ring)
    (by push_cast; field_simp; try ring)
  set M := freyAB ((2 ^ (2 * (k + 1)) * Q' ^ 2 : ℤ) : ℤ_[2]) ((2 * P * Q' : ℤ) : ℤ_[2])
  set ε : ℤ := P ^ 2 * Q' ^ 2 + 2 * (2 ^ (4 * k + 1) * Q' ^ 4 + 2 ^ (2 * k) * P * Q' ^ 3)
  have hc4 : M.c₄ = 64 * (ε : ℤ_[2]) := by rw [RH.FreyStitch.freyAB_c₄]; simp only [ε]; push_cast; ring
  have hε : IsUnit (ε : ℤ_[2]) := two_unit (((hPo.pow).mul hQ'o.pow).add_even (even_two_mul _))
  exact ap_zero_of_model ⟨⟨w, hw⟩, econ_c4_64 hε hc4⟩ (by rw [RH.FreyStitch.freyAB_Δ]; exact mem16 _)
    (by rw [hc4, show (64 : ℤ_[2]) * ε = 16 * (4 * ε) by ring]; exact mem16 _)

/-- **`4 ∥ Q`: additive at `2`.** -/
theorem two_Q_two (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) {Q' : ℤ} (hQe : Q = 2 ^ 2 * Q') (hQ'o : Odd Q') :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  have hPo := odd_of_even_Q hc hQe (by omega)
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQ'o) ⟨0, rfl⟩
  have hQ : Q ≠ 0 := by rw [hQe]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'0
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨w, hw⟩ := iso_rescaled (P := P) hQe hQ'0 (m := 1) (A := 2 ^ 2 * Q' ^ 2) (B := P * Q') (by push_cast; ring)
    (by push_cast; field_simp; try ring)
  set M := freyAB ((2 ^ 2 * Q' ^ 2 : ℤ) : ℤ_[2]) ((P * Q' : ℤ) : ℤ_[2])
  set ε : ℤ := (Q' ^ 3 * P * (P * Q' + 2 * (2 * Q' ^ 2))) ^ 2
  have hΔ : M.Δ = 2 ^ 8 * (ε : ℤ_[2]) := by rw [RH.FreyStitch.freyAB_Δ]; simp only [ε]; push_cast; ring
  have hε : IsUnit (ε : ℤ_[2]) := two_unit (((hQ'o.pow.mul hPo).mul ((hPo.mul hQ'o).add_even (even_two_mul _))).pow)
  exact ap_zero_of_model ⟨⟨w, hw⟩, economical_of_Δ_lt maxIdeal_two hε (by norm_num) hΔ⟩
    (by rw [hΔ, show (2 : ℤ_[2]) ^ 8 * ε = 16 * (16 * ε) by ring]; exact mem16 _)
    (by rw [RH.FreyStitch.freyAB_c₄]; exact mem16 _)

theorem zmod4_of_mod {n : ℤ} {r : ℤ} (h : n % 4 = r) : (n : ZMod 4) = (r : ZMod 4) := by
  have e := ZMod.intCast_mod n 4
  push_cast at e
  rw [← h, e]

/-- **`2^{2k} ∥ Q`, `k ≥ 2`, `PQ' ≡ 3 (mod 4)`: additive at `2`.** -/
theorem two_Q_even_add (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) {j : ℕ} {Q' : ℤ} (hQe : Q = 2 ^ (2 * (j + 2)) * Q') (hQ'o : Odd Q')
    (h3 : (P * Q') % 4 = 3) : apAt (epochCurve ((P : ℚ) / Q)) 2 = 0 := by
  have hPo := odd_of_even_Q hc hQe (by omega)
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQ'o) ⟨0, rfl⟩
  have hQ : Q ≠ 0 := by rw [hQe]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'0
  haveI := epoch_elliptic hP hQ h1
  obtain ⟨w, hw⟩ := iso_rescaled (P := P) hQe hQ'0 (m := j + 2) (A := 2 ^ (2 * (j + 2)) * Q' ^ 2) (B := P * Q') (by push_cast; ring)
    (by push_cast; field_simp; try ring)
  set M := freyAB ((2 ^ (2 * (j + 2)) * Q' ^ 2 : ℤ) : ℤ_[2]) ((P * Q' : ℤ) : ℤ_[2])
  set ε : ℤ := (P * Q') ^ 2 + 2 * (2 ^ (2 * j + 3) * Q' ^ 2 * (P * Q') + 2 ^ (4 * j + 7) * Q' ^ 4)
  set γ : ℤ := (2 ^ (2 * j + 4) * Q' ^ 2 - P * Q') * (2 ^ (2 * j + 3) * Q' ^ 2 + P * Q') * (2 ^ (2 * j + 5) * Q' ^ 2 + P * Q')
  have hc4 : M.c₄ = 16 * (ε : ℤ_[2]) := by rw [RH.FreyStitch.freyAB_c₄]; simp only [ε]; push_cast; ring
  have hc6 : M.c₆ = 64 * (γ : ℤ_[2]) := by
    simp only [M, γ, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, freyAB]; push_cast; ring
  have hε : IsUnit (ε : ℤ_[2]) := two_unit ((hPo.mul hQ'o).pow.add_even (even_two_mul _))
  have hγ : φ4 (γ : ℤ_[2]) = 1 := by
    rw [zmod4_int]; simp only [γ]; push_cast
    rw [show (P : ZMod 4) * Q' = ((P * Q' : ℤ) : ZMod 4) by push_cast; rfl, zmod4_of_mod h3]
    have e4 : (2 : ZMod 4) ^ (2 * j + 4) = 0 := by rw [pow_add, show (2 : ZMod 4) ^ 4 = 0 from rfl, mul_zero]
    have e3 : (2 : ZMod 4) ^ (2 * j + 3) = 0 := by rw [pow_add, show (2 : ZMod 4) ^ 3 = 0 from rfl, mul_zero]
    have e5 : (2 : ZMod 4) ^ (2 * j + 5) = 0 := by rw [pow_add, show (2 : ZMod 4) ^ 5 = 0 from rfl, mul_zero]
    rw [e4, e3, e5]; simp only [zero_mul, zero_sub, zero_add]; decide
  exact ap_zero_of_model ⟨⟨w, hw⟩, econ_kraus hε hc4 hc6 hγ⟩ (by rw [RH.FreyStitch.freyAB_Δ]; exact mem16 _)
    (by rw [hc4]; exact mem16 _)

/-- **The semistable model for `Q` even.** With `Q = 2^{2j+4} Q'`, `P Q' = 4t + 1`, `σ = 1/(2^{j+2} Q')`, the change `x = (2σ)² X`, `y = (2σ)³ Y + (2σ)² σ X` takes the epoch curve to
`Y² + XY = X³ + (t − 2^{2j+2} Q'²) X² − 2^{2j} P Q'³ X`. -/
theorem semistable_Q {j : ℕ} {Q' t : ℤ} (hQe : Q = 2 ^ (2 * j + 4) * Q') (hQ'0 : Q' ≠ 0) (ht : P * Q' = 4 * t + 1) :
    IsModel ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[2])
      ⟨1, ((t - 2 ^ (2 * j + 2) * Q' ^ 2 : ℤ) : ℤ_[2]), 0, ((-(2 ^ (2 * j) * P * Q' ^ 3) : ℤ) : ℤ_[2]), 0⟩ := by
  have hQ'v : (Q' : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 hQ'0
  have hPv : (P : ℚ_[2]) = (4 * t + 1) / Q' := by
    have := congrArg (fun n : ℤ => (n : ℚ_[2])) ht; push_cast at this; rw [← this]; field_simp
  have hQv : (Q : ℚ_[2]) = 2 ^ (2 * j + 4) * Q' := by rw [hQe]; push_cast; ring
  have hσ : (1 / (2 ^ (j + 2) * (Q' : ℚ_[2]))) ≠ 0 := one_div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'v)
  have h2σ : 2 * (1 / (2 ^ (j + 2) * (Q' : ℚ_[2]))) ≠ 0 := mul_ne_zero two_ne_zero hσ
  refine ⟨⟨⟨Units.mk0 _ h2σ, 0, 1 / (2 ^ (j + 2) * (Q' : ℚ_[2])), 0⟩, ?_⟩, economical_of_semistable ℚ_[2] (Or.inr ?_)⟩
  · rw [epoch_two, map_div₀, map_intCast, map_intCast, hPv, hQv]
    ext <;> simp only [variableChange_def, freyAB, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul, map_ofNat, map_one, map_zero, map_intCast, Units.val_inv_eq_inv_val,
      Units.val_mk0] <;> push_cast <;> (try rw [hPv]) <;> field_simp <;> ring
  · set a₂ : ℤ_[2] := ((t - 2 ^ (2 * j + 2) * Q' ^ 2 : ℤ) : ℤ_[2])
    set a₄ : ℤ_[2] := ((-(2 ^ (2 * j) * P * Q' ^ 3) : ℤ) : ℤ_[2])
    have e : (⟨1, a₂, 0, a₄, 0⟩ : WeierstrassCurve ℤ_[2]).c₄ = 1 + 2 * (4 * a₂ + 8 * a₂ ^ 2 - 24 * a₄) := by
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [e]; exact add_unit_of_mem isUnit_one (Ideal.mul_mem_right _ _ two_mem)

theorem reduce_Q {j : ℕ} {Q' t : ℤ} :
    (⟨1, ((t - 2 ^ (2 * j + 2) * Q' ^ 2 : ℤ) : ℤ_[2]), 0, ((-(2 ^ (2 * j) * P * Q' ^ 3) : ℤ) : ℤ_[2]), 0⟩ : WeierstrassCurve ℤ_[2]).map
        ((PadicInt.residueField (p := 2)).toRingHom.comp (residue ℤ_[2])) =
      ⟨1, ((t - 2 ^ (2 * j + 2) * Q' ^ 2 : ℤ) : ZMod 2), 0, ((-(2 ^ (2 * j) * P * Q' ^ 3) : ℤ) : ZMod 2), 0⟩ := by
  ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_one, map_zero, map_intCast]

/-- **`2^{2k} ∥ Q`, `k ≥ 2`, `P Q' = 4t + 1`: semistable at `2`.** At `k = 2` good, `a₂ = −1` for `t` even and `1` for `t` odd; at `k ≥ 3` multiplicative, split (`a₂ = 1`) for `t` even and non-split (`a₂ = −1`) for `t` odd. -/
theorem two_Q_semistable (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) {j : ℕ} {Q' t : ℤ} (hQe : Q = 2 ^ (2 * j + 4) * Q') (hQ'o : Odd Q')
    (ht : P * Q' = 4 * t + 1) :
    apAt (epochCurve ((P : ℚ) / Q)) 2 = if j = 0 then (if Even t then -1 else 1) else (if Even t then 1 else -1) := by
  have hPo := odd_of_even_Q hc hQe (by omega)
  have hQ'0 : Q' ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.2 hQ'o) ⟨0, rfl⟩
  have hQ : Q ≠ 0 := by rw [hQe]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ'0
  haveI := epoch_elliptic hP hQ h1
  have hM := semistable_Q hQe hQ'0 ht
  have ha2 : ∀ {d : ℤ}, (((t - 2 ^ (2 * j + 2) * Q' ^ 2 : ℤ) : ZMod 2)) = (t : ZMod 2) := by
    intro d; push_cast; rw [pow_succ, show (2 : ZMod 2) = 0 from rfl]; ring
  split_ifs with hj hte hte
  · subst hj
    have ha4 : (((-(2 ^ (2 * 0) * P * Q' ^ 3)) : ℤ) : ZMod 2) = 1 := by
      rw [show -(2 ^ (2 * 0) * P * Q' ^ 3) = -(P * Q' ^ 3) by ring]; push_cast
      rw [zmod2_odd hPo, zmod2_odd hQ'o]; rfl
    refine apAt_of_pair hM (d := 2) ?_
    rw [redPair_two, reduce_Q, ha2 (d := 0), zmod2_even hte, ha4]; exact redPair_twoGood
  · subst hj
    have ha4 : (((-(2 ^ (2 * 0) * P * Q' ^ 3)) : ℤ) : ZMod 2) = 1 := by
      rw [show -(2 ^ (2 * 0) * P * Q' ^ 3) = -(P * Q' ^ 3) by ring]; push_cast
      rw [zmod2_odd hPo, zmod2_odd hQ'o]; rfl
    refine apAt_of_pair hM (d := 2) ?_
    rw [redPair_two, reduce_Q, ha2 (d := 0), zmod2_odd (Int.not_even_iff_odd.1 hte), ha4]; exact redPair_twoGood'
  · have ha4 : (((-(2 ^ (2 * j) * P * Q' ^ 3)) : ℤ) : ZMod 2) = 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      push_cast; rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ, show (2 : ZMod 2) = 0 from rfl]; ring
    refine apAt_of_pair hM (d := 0) ?_
    rw [redPair_two, reduce_Q, ha2 (d := 0), zmod2_even hte, ha4]; exact redPair_twoNode
  · have ha4 : (((-(2 ^ (2 * j) * P * Q' ^ 3)) : ℤ) : ZMod 2) = 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      push_cast; rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ, show (2 : ZMod 2) = 0 from rfl]; ring
    refine apAt_of_pair hM (d := 0) ?_
    rw [redPair_two, reduce_Q, ha2 (d := 0), zmod2_odd (Int.not_even_iff_odd.1 hte), ha4]; exact redPair_twoNode'

end Cases

end RH.SpinningTop
