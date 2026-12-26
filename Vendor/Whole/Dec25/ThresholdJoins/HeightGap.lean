import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import Vendor.Whole.Dec25.CongruentNumbers.TunnellTorsion

/-!
# The height of a rational point is zero or at least `c · log H(E)`

For `y² = x³ + Ax + B` over `ℚ` with `4A³ + 27B² ≠ 0`, the tree's canonical height `RH.MordellWeil.canon` and Lang's lower
bound `RH.FourRows.lang_of_abc` (from OpenAI's abc through Alpöge's ported proofs) give a **threshold**: on a scaling-minimal
model every rational point has height `0` or height at least `c log H(E)`, `H(E) = max(|A|³, B², 2)`, one `c` for every
curve. Nothing lies strictly between. This file states that, and what it does to the rank statement of BSD and to congruent
numbers.

Used by name (nothing here is proved again):
* `RH.MordellWeil.canon`, `canon_zsmul`, `canon_eq_zero_iff`, `canon_nonneg`, `canon_pos`, `isElliptic_shortWeierstrass`
  (`Vendor/Whole/Dec19/MordellWeil/HeightDoor.lean`); `Alpoge.Corollaries.shortWeierstrass`, `negCubicDiscr`,
  `logCurveHeight`, `ShortWeierstrassPoint` (`NegCubicDiscr.lean`), `IsScalingMinimal`
  (`WeierstrassCurveHeightOneSpectrum.lean`).
* `RH.FourRows.lang_of_abc`, `torsion_card_bounded`, `order_pos_iff_canon_ge` (only discussed), `logCurveHeight_pos`
  (`Vendor/Whole/Dec24/FourRows/FourRows.lean`).
* `RH.DensityFunctional.order_pos_iff_unconditional` (`Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean`), which
  rests on `weakBSD_rat` (`WeakBSDProof.lean`); `RH.BsdRank.HasMeromorphicContinuation` (`Dec20/BsdRank/RankEquality.lean`).
* `RH.CongruentNumber.IsCongruent`, `curve` (`Vendor/Whole/Dec25/CongruentNumbers/Triangle.lean`),
  `isCongruent_iff_exists_not_isOfFinAddOrder` (`TunnellTorsion.lean`), whose forward half is the triangle's point
  `(a(a + c)/2, a²(a + c)/2)` (`exists_point_of_isCongruent`) of infinite order (`not_isOfFinAddOrder_some`).

What is new, and how thin each statement is:
* `exists_canon_ge_iff` (H0, ~15 lines): "some point has height at least `X`" is the same as "`X ≤ 0` or some point has
  positive height", because `canon (n • P) = n² canon P`. So the right side of `RH.FourRows.order_pos_iff_canon_ge`
  ("some point has `canon P ≥ c log H(E)`") is equivalent to "some point has positive height": the constant `c log H(E)`
  there carries no information. The statement with content is `order_threshold` below, which puts the price on **every**
  point of infinite order.
* `canon_threshold` (H1, 4 lines): `lang_of_abc` rewritten with `canon_eq_zero_iff`, by cases on finite order.
* `canon_below_threshold_card_le` (H2, 5 lines): H1 with `torsion_card_bounded`. Below the threshold there are only torsion
  points, and there are at most `N` of them on every curve. Compared with Alpöge's open `HeightGap`
  (`Vendor/Whole/Dec13/AlpogeStatements/LangSilvermanConjecture.lean:359`): that one is for every abelian variety over every
  number field, with an absolute gap `1 ≤ B · ĥ(P)`, `B = (2[K:ℚ])^(ack 32 dim)`, no `log H` and no minimality, and it also
  counts points of height `≤ T` for every `T`, polynomially with exponent the rank; it uses Alpöge's embedding height, not
  `canon`. H2 is over `ℚ` only, for `y² = x³ + Ax + B`, with an ineffective `c` and `N`, a gap scaled by `log H(E)`, and a
  count only below the gap (so the count is the torsion bound, with no rank in it). It is proved; `HeightGap` is not.
* `order_threshold` (H3, ~12 lines): BSD's rank statement with the price, no hypothesis. If `L(E, s)` does not vanish at `1`
  every point has height `0`; if it vanishes, a point of infinite order exists and every such point has height at least
  `c log H(E)`. The join of `order_pos_iff_unconditional`, `lang_of_abc`, `canon_nonneg`, `canon_eq_zero_iff`. The price does
  not depend on the order of vanishing: the bound holds for every point of infinite order on every such curve; the
  `L`-function decides only whether such a point exists.
* `congruent_threshold` (H4): for squarefree `n > 0`, the curve `y² = x³ − n²x` is `shortWeierstrass (−n²) 0`
  (`shortWeierstrass_neg_sq`), it is scaling-minimal (`isScalingMinimal_neg_sq`, new: from squarefree), its discriminant is
  `−4n⁶ ≠ 0`, and `log H(E) = log max(n⁶, 2)`. So one `c > 0` works for every squarefree `n`: `n` is congruent exactly when
  some point has infinite order; then every point of infinite order — in particular the point of every rational right
  triangle of area `n` — has height at least `c log max(n⁶, 2) = 6c log n` (for `n ≥ 2`); and if `n` is not congruent every
  point has height `0`. With any continuation `L` of the `L`-series, `n` is congruent exactly when `L` vanishes at `1`
  (`congruent_iff_order_pos`). The new mathematics is the bridge between the congruent-number curve and Alpöge's curve
  (equality of curves, scaling-minimality, the height of the curve); the rest is H1/H3.

Hypotheses can be met: `y² = x³ − 25x` (`n = 5`, squarefree, congruent by the `(3/2, 20/3, 41/6)` triangle) satisfies all
of them, and `y² = x³ − 432` (`RH.FourRows.negCubicDiscr_fermatCubic`) is a curve where the first branch of H3 holds.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThresholdJoins

open Alpoge.Corollaries RH.MordellWeil RH.BsdRank

section General

variable {A B : ℤ}

/-- **H0. "Some point has height at least `X`" says nothing beyond "some point has positive height"** (or `X ≤ 0`): the
height is a quadratic form, `canon (n • P) = n² canon P`, so any positive height is pushed past any `X`. -/
theorem exists_canon_ge_iff (hd : negCubicDiscr A B ≠ 0) (X : ℝ) :
    (∃ P : ShortWeierstrassPoint A B, X ≤ canon P) ↔ (X ≤ 0 ∨ ∃ P : ShortWeierstrassPoint A B, 0 < canon P) := by
  constructor
  · rintro ⟨P, hP⟩
    rcases le_or_gt X 0 with hX | hX
    · exact Or.inl hX
    · exact Or.inr ⟨P, hX.trans_le hP⟩
  · rintro (hX | ⟨P, hP⟩)
    · refine ⟨0, ?_⟩
      rw [(canon_eq_zero_iff hd 0).2 IsOfFinAddOrder.zero]
      exact hX
    · obtain ⟨n, hn⟩ := exists_nat_ge (X / canon P)
      refine ⟨((n : ℤ) + 1) • P, ?_⟩
      rw [canon_zsmul hd]
      have h1 : X ≤ (n : ℝ) * canon P := by rwa [div_le_iff₀ hP] at hn
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast
      nlinarith [mul_nonneg hn0 hP.le, mul_nonneg (mul_nonneg hn0 hn0) hP.le]

/-- **H1. The threshold.** One `c > 0` such that on every scaling-minimal `y² = x³ + Ax + B` every rational point has height
`0` or height at least `c log H(E)`. -/
theorem canon_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ P : ShortWeierstrassPoint A B, canon P = 0 ∨ c * logCurveHeight A B ≤ canon P := by
  obtain ⟨c, hc, hL⟩ := RH.FourRows.lang_of_abc
  refine ⟨c, hc, fun A B hd hm P => ?_⟩
  by_cases ht : IsOfFinAddOrder P
  · exact Or.inl ((canon_eq_zero_iff hd P).2 ht)
  · exact Or.inr (hL A B hd hm P ht)

/-- **H2. The gap with a bounded vacuum.** Below the threshold `c log H(E)` there are at most `N` points, one `N` for every
scaling-minimal curve: they are the torsion points. -/
theorem canon_below_threshold_card_le :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, canon P < c * logCurveHeight A B) → s.card ≤ N := by
  obtain ⟨c, hc, hL⟩ := RH.FourRows.lang_of_abc
  obtain ⟨N, hN⟩ := RH.FourRows.torsion_card_bounded
  refine ⟨c, hc, N, fun A B hd hm s hs => hN A B hd s fun P hP => ?_⟩
  by_contra h
  exact (hs P hP).not_ge (hL A B hd hm P h)

/-- **H3. BSD's rank statement with the price, no hypothesis.** For every scaling-minimal curve and every continuation `L`
of its `L`-series: if `L` does not vanish at `1` every point has height `0`; if it vanishes there is a point of infinite
order, and every point of infinite order has height at least `c log H(E)`. -/
theorem order_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
      ∀ {L : ℂ → ℂ}, HasMeromorphicContinuation (shortWeierstrass A B) L →
      (¬ 0 < meromorphicOrderAt L 1 → ∀ P : ShortWeierstrassPoint A B, canon P = 0) ∧
      (0 < meromorphicOrderAt L 1 → (∃ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P) ∧
        ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ canon P) := by
  obtain ⟨c, hc, hL⟩ := RH.FourRows.lang_of_abc
  refine ⟨c, hc, fun A B hd hm L hcont => ⟨fun hneg P => ?_, fun hpos => ⟨?_, hL A B hd hm⟩⟩⟩
  · rcases (canon_nonneg hd P).eq_or_lt with h | h
    · exact h.symm
    · exact absurd ((RH.DensityFunctional.order_pos_iff_unconditional hd hcont).2 ⟨P, h⟩) hneg
  · obtain ⟨P, hP⟩ := (RH.DensityFunctional.order_pos_iff_unconditional hd hcont).1 hpos
    exact ⟨P, fun ht => hP.ne' ((canon_eq_zero_iff hd P).2 ht)⟩

end General

/-! ## Congruent numbers -/

section Congruent

/-- The congruent-number curve `y² = x³ − n²x` is Alpöge's `shortWeierstrass (−n²) 0`. -/
theorem shortWeierstrass_neg_sq (n : ℕ) :
    shortWeierstrass (-(n : ℤ) ^ 2) 0 = RH.CongruentNumber.curve (n : ℚ) := by
  simp [shortWeierstrass, RH.CongruentNumber.curve]

/-- Its discriminant `4(−n²)³ + 27 · 0² = −4n⁶` is not `0`. -/
theorem negCubicDiscr_neg_sq {n : ℕ} (hn : 0 < n) : negCubicDiscr (-(n : ℤ) ^ 2) 0 ≠ 0 := by
  have h : negCubicDiscr (-(n : ℤ) ^ 2) 0 = -(4 * (n : ℤ) ^ 6) := by
    unfold negCubicDiscr; ring
  rw [h, neg_ne_zero]
  have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  positivity

/-- For squarefree `n` the model `y² = x³ − n²x` is scaling-minimal: `p⁴ ∣ n²` would give `p² ∣ n`. -/
theorem isScalingMinimal_neg_sq {n : ℕ} (hsq : Squarefree n) : IsScalingMinimal (-(n : ℤ) ^ 2) 0 := by
  rintro p hp ⟨h4, -⟩
  have h4' : p ^ 4 ∣ n ^ 2 := by
    have : ((p ^ 4 : ℕ) : ℤ) ∣ ((n ^ 2 : ℕ) : ℤ) := by
      push_cast
      exact (dvd_neg).1 h4
    exact Int.natCast_dvd_natCast.1 this
  have h2 : p ^ 2 ∣ n := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring] at h4'
    exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h4'
  have hu := hsq p (by rw [← sq]; exact h2)
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 hu)

/-- The height of the congruent-number curve: `log H(E) = log max(n⁶, 2)`. -/
theorem logCurveHeight_neg_sq (n : ℕ) :
    logCurveHeight (-(n : ℤ) ^ 2) 0 = Real.log (max ((n : ℝ) ^ 6) 2) := by
  unfold logCurveHeight
  congr 2
  push_cast
  rw [abs_neg, abs_pow, Nat.abs_cast, ← pow_mul]
  simp

/-- Points of infinite order on equal curves. -/
theorem exists_not_isOfFinAddOrder_congr {E E' : WeierstrassCurve ℚ} (h : E = E') :
    (∃ P : E.toAffine.Point, ¬ IsOfFinAddOrder P) ↔ ∃ P : E'.toAffine.Point, ¬ IsOfFinAddOrder P := by
  subst h; exact Iff.rfl

/-- `n` is congruent exactly when `shortWeierstrass (−n²) 0` has a point of infinite order. -/
theorem isCongruent_iff_shortWeierstrass {n : ℕ} (hn : 0 < n) :
    RH.CongruentNumber.IsCongruent (n : ℚ) ↔
      ∃ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, ¬ IsOfFinAddOrder P :=
  (RH.CongruentNumber.isCongruent_iff_exists_not_isOfFinAddOrder hn).trans
    (exists_not_isOfFinAddOrder_congr (shortWeierstrass_neg_sq n)).symm

/-- **H4. The congruent-number threshold.** One `c > 0` for every squarefree `n > 0`: `log H(E_n) = log max(n⁶, 2)`; `n` is
congruent exactly when `E_n(ℚ)` has a point of infinite order; then such a point exists and **every** point of infinite order
(in particular the point `(a(a + c)/2, a²(a + c)/2)` of any rational right triangle of area `n`) has height at least
`c log max(n⁶, 2)`; and when `n` is not congruent every point has height `0`. -/
theorem congruent_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → Squarefree n →
      logCurveHeight (-(n : ℤ) ^ 2) 0 = Real.log (max ((n : ℝ) ^ 6) 2) ∧
      (RH.CongruentNumber.IsCongruent (n : ℚ) ↔
        ∃ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, ¬ IsOfFinAddOrder P) ∧
      (RH.CongruentNumber.IsCongruent (n : ℚ) →
        ∃ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, ¬ IsOfFinAddOrder P ∧
          c * Real.log (max ((n : ℝ) ^ 6) 2) ≤ canon P) ∧
      (∀ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, ¬ IsOfFinAddOrder P →
          c * Real.log (max ((n : ℝ) ^ 6) 2) ≤ canon P) ∧
      (¬ RH.CongruentNumber.IsCongruent (n : ℚ) →
        ∀ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, canon P = 0) := by
  obtain ⟨c, hc, hL⟩ := RH.FourRows.lang_of_abc
  refine ⟨c, hc, fun n hn hsq => ?_⟩
  have hd := negCubicDiscr_neg_sq hn
  have hm := isScalingMinimal_neg_sq hsq
  have hlog := logCurveHeight_neg_sq n
  have hbound : ∀ P : ShortWeierstrassPoint (-(n : ℤ) ^ 2) 0, ¬ IsOfFinAddOrder P →
      c * Real.log (max ((n : ℝ) ^ 6) 2) ≤ canon P := fun P hP => hlog ▸ hL _ _ hd hm P hP
  refine ⟨hlog, isCongruent_iff_shortWeierstrass hn, fun h => ?_, hbound, fun h P => ?_⟩
  · obtain ⟨P, hP⟩ := (isCongruent_iff_shortWeierstrass hn).1 h
    exact ⟨P, hP, hbound P hP⟩
  · by_contra h0
    exact h ((isCongruent_iff_shortWeierstrass hn).2 ⟨P, fun ht => h0 ((canon_eq_zero_iff hd P).2 ht)⟩)

/-- **H4 with the `L`-function.** For every `n > 0` (squarefree is not needed here) and any continuation `L` of the `L`-series of `y² = x³ − n²x`,
`n` is congruent exactly when `L` vanishes at `1` (by `order_pos_iff_unconditional`, i.e. `weakBSD_rat`). -/
theorem congruent_iff_order_pos {n : ℕ} (hn : 0 < n) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass (-(n : ℤ) ^ 2) 0) L) :
    RH.CongruentNumber.IsCongruent (n : ℚ) ↔ 0 < meromorphicOrderAt L 1 := by
  have hd := negCubicDiscr_neg_sq hn
  rw [RH.DensityFunctional.order_pos_iff_unconditional hd hL, isCongruent_iff_shortWeierstrass hn]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, canon_pos hd hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, fun ht => hP.ne' ((canon_eq_zero_iff hd P).2 ht)⟩

end Congruent

end RH.ThresholdJoins

#print axioms RH.ThresholdJoins.exists_canon_ge_iff
#print axioms RH.ThresholdJoins.canon_threshold
#print axioms RH.ThresholdJoins.canon_below_threshold_card_le
#print axioms RH.ThresholdJoins.order_threshold
#print axioms RH.ThresholdJoins.congruent_threshold
#print axioms RH.ThresholdJoins.congruent_iff_order_pos
