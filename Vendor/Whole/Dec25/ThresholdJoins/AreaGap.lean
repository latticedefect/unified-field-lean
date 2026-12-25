import Vendor.Nov03.TriangleFamily
import Vendor.Whole.Dec14.AbcRow.AbcRow

/-!
# The area gap of the triangle groups: `π/21 ≤ area`, sharp at Klein's `(2, 3, 7)`

The companion of `HeightGap.lean` on the hyperbolic side: the area `2π(1 − 1/p − 1/q − 1/r)` of a hyperbolic triangle group
(cusps allowed, `1/∞ = 0`) is positive (`RH.TriangleFamily.groupArea_pos_vendored`) and, more, at least `π/21`, with equality
at `(2, 3, 7)` (`groupArea_klein_vendored`). Like the height threshold, the set of values has a gap above `0`.

Used by name: `RH.TriangleFamily.groupArea`, `invOrd`, `TriType`, `TriType.IsHyperbolic`
(`Definitions/Def_RH_Triangle_TriangleFamily.lean`), `invOrd_top_vendored`, `invOrd_coe_vendored`, `invOrd_ofNat_vendored`,
`groupArea_klein_vendored` (`Vendor/Nov03/TriangleFamily.lean`), and `RH.AbcRow.sum_inv_le`
(`Vendor/Whole/Dec14/AbcRow/AbcRow.lean:140`: `1/p + 1/q + 1/r < 1 → 1/p + 1/q + 1/r ≤ 41/42` for positive naturals, the
same gap that makes OpenAI's abc give Fermat–Catalan uniformly).

What is new: the cusps. `sum_inv_le` is for three positive naturals; a cusp has `1/∞ = 0`. Rather than a separate case
analysis, each cusp is replaced by one large finite order `N` (`exists_approx`): `1/N` is within `1/N` of `0`, and for `N`
past `3/(1 − S)` the sum stays below `1`, so `sum_inv_le` applies and bounds the original sum too (`invOrd_sum_le`). About 40
lines. Sharpness is Klein's computation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThresholdJoins

open RH.TriangleFamily Real

/-- A finite stand-in for an order `m ≥ 2` (finite or a cusp): some positive natural `k` with `1/m ≤ 1/k ≤ 1/m + 1/N`. -/
theorem exists_approx (m : ℕ∞) (hm : 2 ≤ m) (N : ℕ) (hN : 2 ≤ N) :
    ∃ k : ℕ, 0 < k ∧ invOrd m ≤ 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ invOrd m + 1 / (N : ℝ) := by
  induction m using ENat.recTopCoe with
  | top => exact ⟨N, by omega, by rw [invOrd_top_vendored]; positivity, by rw [invOrd_top_vendored, zero_add]⟩
  | coe n =>
    have hn : 2 ≤ n := by exact_mod_cast hm
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    exact ⟨n, by omega, by rw [invOrd_coe_vendored], by rw [invOrd_coe_vendored]; linarith⟩

/-- **`1/p + 1/q + 1/r < 1` stays `41/42` below `1`, with cusps.** -/
theorem invOrd_sum_le {p q r : ℕ∞} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : invOrd p + invOrd q + invOrd r < 1) : invOrd p + invOrd q + invOrd r ≤ 41 / 42 := by
  set S := invOrd p + invOrd q + invOrd r with hS
  have hpos : 0 < 1 - S := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (1 - S))
  have hN2 : 2 ≤ N + 2 := by omega
  have hNpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have h3 : 3 / ((N + 2 : ℕ) : ℝ) < 1 - S := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hpos] at hN
    have : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 2)
    nlinarith
  obtain ⟨a, ha0, ha1, ha2⟩ := exists_approx p hp (N + 2) hN2
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_approx q hq (N + 2) hN2
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_approx r hr (N + 2) hN2
  have e3 : 3 / ((N + 2 : ℕ) : ℝ) = 1 / ((N + 2 : ℕ) : ℝ) + 1 / ((N + 2 : ℕ) : ℝ) + 1 / ((N + 2 : ℕ) : ℝ) := by ring
  have hsum : (1 / a + 1 / b + 1 / c : ℝ) < 1 := by linarith
  have := RH.AbcRow.sum_inv_le ha0 hb0 hc0 hsum
  linarith

/-- **H5. The area gap.** Every hyperbolic triangle group, cusps allowed, has area at least `π/21`. -/
theorem groupArea_ge_klein {T : TriType} (h : T.IsHyperbolic) : π / 21 ≤ groupArea T.p T.q T.r := by
  obtain ⟨hp, hq, hr, hs⟩ := h
  have h42 := invOrd_sum_le hp hq hr hs
  have h1 : 1 / 42 ≤ 1 - invOrd T.p - invOrd T.q - invOrd T.r := by linarith
  unfold groupArea
  calc π / 21 = 2 * π * (1 / 42) := by ring
    _ ≤ 2 * π * (1 - invOrd T.p - invOrd T.q - invOrd T.r) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The gap is sharp**: Klein's `(2, 3, 7)` is hyperbolic and has area exactly `π/21`. -/
theorem groupArea_gap_sharp :
    (⟨2, 3, 7⟩ : TriType).IsHyperbolic ∧ groupArea 2 3 7 = π / 21 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, groupArea_klein_vendored⟩
  show invOrd 2 + invOrd 3 + invOrd 7 < 1
  rw [invOrd_ofNat_vendored 2, invOrd_ofNat_vendored 3, invOrd_ofNat_vendored 7]
  norm_num

end RH.ThresholdJoins

#print axioms RH.ThresholdJoins.groupArea_ge_klein
#print axioms RH.ThresholdJoins.groupArea_gap_sharp
