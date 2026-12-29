import Vendor.Whole.Dec24.TwistHasse.TwistHasse

/-!
# Weil's bound for the cubic exponential sums of characteristic 2, from the Artin–Schreier curve

Tom, 2026-12-29: "go do all of it", on what the Weil conjectures give the tree: square-root cancellation in complete
exponential sums. Over a field `F` with `q = 2ⁿ` elements the additive characters are `x ↦ χ(t x)`, `χ = (−1)^{Tr}`
(`RH.TwistLadder.chi`). For a cubic `f = c x³ + b₂ x² + b₁ x + b₀`, `c ≠ 0`, the Artin–Schreier curve `y² + y = f(x)` is
an elliptic curve: written `y² + s y = x³ + (b₂/c) x² + (b₁/c) x + b₀/c` with `s² = 1/c`, its discriminant is `s⁴ ≠ 0`
(Mathlib's `WeierstrassCurve.Δ_of_char_two`). Over each `x` it has `1 + χ(f(x))` points (Artin–Schreier,
`RH.TwistLadder.card_as`), so `#E(F) = q + 1 + Σ_x χ(f(x))` and the trace of Frobenius is `−Σ_x χ(f(x))`. Hasse
(`RH.FreyStitch.hasse_bound`, P2M's `WeilConjectures.hasse_elliptic_curve`) gives `|Σ_x χ(f(x))| ≤ 2√q`, which is Weil's
`(deg f − 1)√q`; the trivial bound is `q`.

This is the cubic sibling of `RH.TwistHasse.kloosterman_hasse` (the Kloosterman sum `Σ χ(x⁻¹ + a x)` through
`y² + xy = x³ + a`), the tree's other complete exponential sum with Weil's bound.

* `asCurve`, `asCurve_Δ`, `asCurve_isElliptic`: the curve `y² + s y = x³ + A₂ x² + A₄ x + A₆`, `Δ = s⁴`;
* `card_fiber`, `card_affine`, `card_point`: `#{y : y² + s y = g} = 1 + χ(g/s²)`, the affine count `q + Σ χ(g(x)/s²)`, and
  `#E(F)` one more;
* `traceOfFrobenius_asCurve`: the trace of Frobenius is `−Σ_x χ(g(x)/s²)`;
* **`cubic_sum_sq_le`**: `(Σ_x χ(c x³ + b₂ x² + b₁ x + b₀))² ≤ 4q` for `c ≠ 0`;
* **`cubic_sum_char_sq_le`**: the same for every nontrivial additive character `x ↦ χ(t x)`, `t ≠ 0`;
* **`cubic_sum_spin_circle`**: the sum is `−(α + ᾱ)` for a Frobenius root `α` with `|α| = √q`, `αᾱ = q`
  (`RH.FreyStitch.spin_circle`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset WeierstrassCurve WeierstrassCurve.Affine ComplexConjugate RH.TwistLadder

namespace RH.WeilSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The Weierstrass curve `y² + s y = x³ + A₂ x² + A₄ x + A₆` (`a₁ = 0`, `a₃ = s`), an Artin–Schreier curve over `F`. -/
def asCurve (s A₂ A₄ A₆ : F) : WeierstrassCurve F :=
  { a₁ := 0, a₂ := A₂, a₃ := s, a₄ := A₄, a₆ := A₆ }

/-- In characteristic 2 its discriminant is `s⁴`. -/
theorem asCurve_Δ (s A₂ A₄ A₆ : F) : (asCurve s A₂ A₄ A₆).Δ = s ^ 4 := by
  rw [Δ_of_char_two]
  simp [asCurve]

/-- For `s ≠ 0` it is an elliptic curve. -/
theorem asCurve_isElliptic {s : F} (hs : s ≠ 0) (A₂ A₄ A₆ : F) : (asCurve s A₂ A₄ A₆).IsElliptic :=
  ⟨by rw [asCurve_Δ]; exact (pow_ne_zero 4 hs).isUnit⟩

/-- Mathlib's Weierstrass equation of `asCurve` is `y² + s y = x³ + A₂ x² + A₄ x + A₆`. -/
theorem equation_asCurve (s A₂ A₄ A₆ x y : F) :
    (asCurve s A₂ A₄ A₆).toAffine.Equation x y ↔ y ^ 2 + s * y = x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆ := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [asCurve]

/-- **Artin–Schreier over one `x`**: for `s ≠ 0`, `y² + s y = g` has `1 + χ(g/s²)` solutions (`card_as` after `y = s z`). -/
theorem card_fiber (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {s : F} (hs : s ≠ 0) (g : F) :
    ((univ.filter fun y : F => y ^ 2 + s * y = g).card : ℤ) = 1 + chi n (g / s ^ 2) := by
  rw [← card_as hF hn]
  congr 1
  apply card_equiv (Equiv.mulLeft₀ s⁻¹ (inv_ne_zero hs))
  intro y
  simp only [mem_filter, mem_univ, true_and]
  show y ^ 2 + s * y = g ↔ (s⁻¹ * y) ^ 2 + s⁻¹ * y = g / s ^ 2
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have key : (s⁻¹ * y) ^ 2 + s⁻¹ * y - g / s ^ 2 = (y ^ 2 + s * y - g) / s ^ 2 := by
    field_simp
  constructor
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, zero_div]
  · intro h
    have : (y ^ 2 + s * y - g) / s ^ 2 = 0 := by rw [← key, h, sub_self]
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right hs2)

/-- The affine points of `asCurve`. -/
def asAffine (s A₂ A₄ A₆ : F) : Finset (F × F) :=
  univ.filter fun p => p.2 ^ 2 + s * p.2 = p.1 ^ 3 + A₂ * p.1 ^ 2 + A₄ * p.1 + A₆

/-- **The affine count**: `#{(x, y) : y² + s y = g(x)} = q + Σ_x χ(g(x)/s²)`. -/
theorem card_affine (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {s : F} (hs : s ≠ 0) (A₂ A₄ A₆ : F) :
    ((asAffine s A₂ A₄ A₆).card : ℤ) =
      2 ^ n + ∑ x : F, chi n ((x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆) / s ^ 2) := by
  have h1 : (asAffine s A₂ A₄ A₆).card =
      ∑ x : F, (univ.filter fun y : F => y ^ 2 + s * y = x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆).card := by
    simp only [asAffine, card_filter]
    exact Fintype.sum_prod_type _
  rw [h1, Nat.cast_sum]
  simp only [card_fiber hF hn hs, sum_add_distrib, sum_const, card_univ, hF, nsmul_eq_mul]
  push_cast
  ring

/-- **The points of the elliptic curve are the affine solutions and `0`** (Mathlib's `pointEquiv`). -/
theorem card_point {s : F} (hs : s ≠ 0) (A₂ A₄ A₆ : F) :
    haveI := asCurve_isElliptic hs A₂ A₄ A₆
    Nat.card (asCurve s A₂ A₄ A₆).toAffine.Point = (asAffine s A₂ A₄ A₆).card + 1 := by
  have := asCurve_isElliptic hs A₂ A₄ A₆
  rw [Nat.card_congr (pointEquiv (asCurve s A₂ A₄ A₆).toAffine)]
  rw [show Nat.card (WithZero {xy : F × F // (asCurve s A₂ A₄ A₆).toAffine.Equation xy.1 xy.2}) =
    Nat.card (Option {xy : F × F // (asCurve s A₂ A₄ A₆).toAffine.Equation xy.1 xy.2}) from rfl,
    Finite.card_option]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun xy : F × F => equation_asCurve s A₂ A₄ A₆ xy.1 xy.2),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **The sum is minus a trace of Frobenius**: the FLT tree's `traceOfFrobenius` of `asCurve` is
`q + 1 − #E(F) = −Σ_x χ(g(x)/s²)`. -/
theorem traceOfFrobenius_asCurve (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {s : F} (hs : s ≠ 0) (A₂ A₄ A₆ : F) :
    (asCurve s A₂ A₄ A₆).traceOfFrobenius = -∑ x : F, chi n ((x ^ 3 + A₂ * x ^ 2 + A₄ * x + A₆) / s ^ 2) := by
  rw [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, card_point hs, Nat.card_eq_fintype_card, hF]
  push_cast
  rw [card_affine hF hn hs]
  ring

/-- The cubic `c x³ + b₂ x² + b₁ x + b₀` is `(x³ + (b₂/c) x² + (b₁/c) x + b₀/c)/s²` when `s² = 1/c`. -/
theorem cubic_eq {c s : F} (hc : c ≠ 0) (hsc : s ^ 2 = c⁻¹) (b₂ b₁ b₀ x : F) :
    (x ^ 3 + b₂ / c * x ^ 2 + b₁ / c * x + b₀ / c) / s ^ 2 = c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀ := by
  rw [hsc]
  field_simp

/-- **Weil's bound for the cubic exponential sums of characteristic 2.** For every `n ≥ 1`, every field `F` with `2ⁿ`
elements and every cubic `c x³ + b₂ x² + b₁ x + b₀` with `c ≠ 0`: `(Σ_x χ(c x³ + b₂ x² + b₁ x + b₀))² ≤ 4·2ⁿ`, that is
`|Σ| ≤ 2√q`. Hasse (`RH.FreyStitch.hasse_bound`) for the Artin–Schreier curve `y² + y = f(x)`. -/
theorem cubic_sum_sq_le (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {c : F} (hc : c ≠ 0) (b₂ b₁ b₀ : F) :
    (∑ x : F, chi n (c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)) ^ 2 ≤ 4 * 2 ^ n := by
  obtain ⟨s, hsc⟩ := (squaring_bijective (F := F)).2 c⁻¹
  simp only at hsc
  have hs : s ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hc (by rw [← hsc]; ring)
  have := asCurve_isElliptic hs (b₂ / c) (b₁ / c) (b₀ / c)
  have h := RH.FreyStitch.hasse_bound (asCurve s (b₂ / c) (b₁ / c) (b₀ / c))
  rw [traceOfFrobenius_asCurve hF hn hs, Nat.card_eq_fintype_card, hF] at h
  simp only [cubic_eq hc hsc] at h
  push_cast at h
  linarith [h, neg_sq (∑ x : F, chi n (c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀))]

/-- **Every nontrivial additive character**: for `t ≠ 0` and `c ≠ 0`,
`(Σ_x χ(t (c x³ + b₂ x² + b₁ x + b₀)))² ≤ 4·2ⁿ`. -/
theorem cubic_sum_char_sq_le (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {t c : F} (ht : t ≠ 0) (hc : c ≠ 0)
    (b₂ b₁ b₀ : F) :
    (∑ x : F, chi n (t * (c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀))) ^ 2 ≤ 4 * 2 ^ n := by
  have e : ∀ x : F, t * (c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀) =
      (t * c) * x ^ 3 + (t * b₂) * x ^ 2 + (t * b₁) * x + t * b₀ := fun x => by ring
  simp only [e]
  exact cubic_sum_sq_le hF hn (mul_ne_zero ht hc) _ _ _

/-- **The cubic sum on the spin circle**: for `c ≠ 0` there is `α` with `|α| = √q`, `αᾱ = q` and
`Σ_x χ(c x³ + b₂ x² + b₁ x + b₀) = −(α + ᾱ)`; `α` is a Frobenius root of the Artin–Schreier curve
(`RH.FreyStitch.spin_circle`). -/
theorem cubic_sum_spin_circle (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {c : F} (hc : c ≠ 0) (b₂ b₁ b₀ : F) :
    ∃ α : ℂ, ‖α‖ = Real.sqrt (2 ^ n) ∧ α * conj α = 2 ^ n ∧
      ((∑ x : F, chi n (c * x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀) : ℤ) : ℂ) = -(α + conj α) := by
  obtain ⟨s, hsc⟩ := (squaring_bijective (F := F)).2 c⁻¹
  simp only at hsc
  have hs : s ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hc (by rw [← hsc]; ring)
  have := asCurve_isElliptic hs (b₂ / c) (b₁ / c) (b₀ / c)
  obtain ⟨α, hα, htr, hprod, -⟩ := RH.FreyStitch.spin_circle (p := 2) (asCurve s (b₂ / c) (b₁ / c) (b₀ / c))
  rw [traceOfFrobenius_asCurve hF hn hs] at htr
  simp only [cubic_eq hc hsc] at htr
  have hk : (Nat.card F : ℝ) = 2 ^ n := by rw [Nat.card_eq_fintype_card, hF]; push_cast; ring
  have hk' : (Nat.card F : ℂ) = 2 ^ n := by rw [Nat.card_eq_fintype_card, hF]; push_cast; ring
  refine ⟨α, by rw [hα, hk], by rw [hprod, hk'], ?_⟩
  rw [htr]
  push_cast
  ring

end RH.WeilSums
