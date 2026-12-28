import Vendor.Whole.Dec27.CMTorus.HodgeTate
import Vendor.Whole.Dec14.FreyStitch.SpinCircle

/-!
# Tate's theorem for the powers of every ordinary elliptic curve over a finite field

`HodgeTate` proves Tate's theorem in the model for a Frobenius of integral trace `a` and degree `q`, under `a² < 4q` and
`π/π̄` not a root of unity. This file supplies both hypotheses for the elliptic curves of the tree. Hasse comes from
`RH.FreyStitch.hasse_bound` and `spin_circle`, which rest on P2M's `WeilConjectures.hasse_elliptic_curve` and the FLT
tree's `WeierstrassCurve.traceOfFrobenius`. The Lucas sequences come from `RH.LucasDiophantine`.

* **The count is read off the model** (`card_tower_shape`): `#W(𝔽_{qᵐ}) = qᵐ + 1 − (πᵐ + π̄ᵐ)`. Here `π = holeShape q a`,
  and `π`, `π̄` are the eigenvalues of the model's Frobenius on `dz`, `dz̄` (`frob_e`, `frob_eb`).
* **An ordinary trace puts the curve strictly inside the band** (`strict_of_coprime`).
* **An ordinary trace makes no power of `π/π̄` equal to one** (`hgen_of_coprime`): `π^d = π̄^d` forces `U_d(a, q) = 0`, and
  `U_d` is prime to `q` when `a` is (`isCoprime_lucasU_Q`).
* **The supersingular trace `a = 0` is the boundary**: `π² = π̄²` (`hgen_zero_fails`).
* **Tate's theorem** (`tate_ordinary`): take an elliptic curve over a finite field whose trace is prime to the size of
  the field. Then every Tate class of the model of `Wⁿ` is a rational combination of products of divisor classes.
* **The Frey curve** (`RH.FreyStitch.freyAB`, `freyAB_matter`, `freyAB_spin_circle`). At every prime where `E_{A,B}` is
  elliptic, `a_p² < 4p` strictly, so its Frobenius is a CM corner of the model (`frey_corner`). The count of every layer
  of its tower is read off the model (`frey_card_shape`). Where `p ∤ a_p`, Tate's theorem holds for all its powers
  (`frey_tate`), and at `p ≥ 5` that condition is `a_p ≠ 0` (`frey_tate_of_ne_zero`).
* **abc** (`RH.AbcRow.conjecture`, `RH.FreyStitch.freyDiscSzpiro`). The Frey curve is elliptic modulo an odd prime
  exactly when the prime does not divide `ABC` (`frey_isElliptic_iff`). So its corners are the odd primes off `rad(ABC)`,
  and abc bounds `|Δ| = 16 (ABC)²` by `rad(ABC)^{6+ε}` (`abc_frey_corners`). Off Deuring's polynomial as well, Tate's
  theorem holds for its powers (`frey_tate_deuring`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open RH.LucasDiophantine

/-- `π + π̄ = a`. -/
theorem holeShape_add_conj (q h : ℝ) : holeShape q h + starRingEnd ℂ (holeShape q h) = (h : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, holeShape_re, Complex.ofReal_re]; ring
  · simp only [Complex.add_im, Complex.conj_im, holeShape_im, Complex.ofReal_im]; ring

/-- `π π̄ = q` in the band. -/
theorem holeShape_mul_conj {q h : ℝ} (hb : h ^ 2 ≤ 4 * q) :
    holeShape q h * starRingEnd ℂ (holeShape q h) = (q : ℂ) := by
  rw [Complex.mul_conj, holeShape_normSq hb]

/-- **An ordinary trace is strictly inside the band**: `a² = 4q` would make `q` divide `a²`. -/
theorem strict_of_coprime {a q : ℤ} (hle : a ^ 2 ≤ 4 * q) (hq : 2 ≤ q) (hc : IsCoprime a q) :
    (a : ℝ) ^ 2 < 4 * (q : ℝ) := by
  have hne : a ^ 2 ≠ 4 * q := by
    intro heq
    have hu : IsUnit q := (hc.pow_left (m := 2)).isUnit_of_dvd' ⟨4, by rw [heq]; ring⟩ dvd_rfl
    rw [Int.isUnit_iff] at hu
    omega
  exact_mod_cast lt_of_le_of_ne hle hne

/-- **An ordinary trace makes no power of `π/π̄` equal to one.** If `π^d = π̄^d` then `(π − π̄) U_d(a, q) = 0`, so
`U_d(a, q) = 0`. But `U_d` is prime to `q` when `a` is. -/
theorem hgen_of_coprime {a q : ℤ} (hb : (a : ℝ) ^ 2 < 4 * (q : ℝ)) (hq : 2 ≤ q) (hc : IsCoprime a q) :
    ∀ d : ℕ, 0 < d → holeShape q a ^ d ≠ starRingEnd ℂ (holeShape q a) ^ d := by
  intro d hd heq
  have h1 := lucasU_mul_sub_of_roots (holeShape_add_conj (q : ℝ) (a : ℝ)) (holeShape_mul_conj hb.le) d
  rw [heq, sub_self] at h1
  have hne : holeShape (q : ℝ) (a : ℝ) - starRingEnd ℂ (holeShape (q : ℝ) (a : ℝ)) ≠ 0 := by
    intro h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h2
    have hpos := (holeShape_im_pos (q : ℝ) (a : ℝ)).2 hb
    linarith
  have hU : lucasU (((a : ℝ)) : ℂ) ((q : ℝ) : ℂ) d = 0 := (mul_eq_zero.1 h1).resolve_left hne
  have hUZ : lucasU a q d = 0 := by
    have hmap := map_lucasU (P := a) (Q := q) (f := Int.castRingHom ℂ) (n := d)
    have e1 : ((a : ℝ) : ℂ) = Int.castRingHom ℂ a := by simp
    have e2 : ((q : ℝ) : ℂ) = Int.castRingHom ℂ q := by simp
    rw [e1, e2, ← hmap] at hU
    simpa using hU
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hcop := isCoprime_lucasU_Q hc m
  rw [hUZ] at hcop
  have hu := isCoprime_zero_left.1 hcop
  rw [Int.isUnit_iff] at hu
  omega

/-- **The supersingular trace `a = 0` is the boundary**: there `π² = π̄²`, and the hypothesis of `tate_mem_Hpq` fails at
`d = 2`. -/
theorem hgen_zero_fails (q : ℝ) : holeShape q 0 ^ 2 = starRingEnd ℂ (holeShape q 0) ^ 2 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.conj_re, Complex.conj_im, holeShape_re, holeShape_im]; ring
  · simp only [sq, Complex.mul_im, Complex.conj_re, Complex.conj_im, holeShape_re, holeShape_im]; ring

section Curve

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **Hasse, read as the band**: the trace and size of every elliptic curve over a finite field satisfy `a² ≤ 4q`. -/
theorem curve_band : ((W.traceOfFrobenius : ℤ) : ℝ) ^ 2 ≤ 4 * ((Nat.card k : ℤ) : ℝ) := by
  exact_mod_cast RH.FreyStitch.hasse_bound W

/-- **The count of every layer of the tower, from the model's Frobenius.** `#W(𝔽_{qᵐ}) = qᵐ + 1 − (πᵐ + π̄ᵐ)`, where `π` is
the hole shape of the curve's trace. The trace of the model's Frobenius on `H⁰`, `H¹`, `H²` is `1`, `π + π̄`, `ππ̄`. -/
theorem card_tower_shape (m : ℕ) [NeZero m] :
    (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℂ) =
      (Nat.card k : ℂ) ^ m + 1 -
        (holeShape (Nat.card k : ℤ) W.traceOfFrobenius ^ m +
          starRingEnd ℂ (holeShape (Nat.card k : ℤ) W.traceOfFrobenius) ^ m) := by
  obtain ⟨α, -, hs, hp, hm⟩ := RH.FreyStitch.spin_circle (p := p) W
  rw [hm m]
  have e1 := lucasV_eq_of_roots hs hp m
  have e2 := lucasV_eq_of_roots (holeShape_add_conj _ _) (holeShape_mul_conj (curve_band W)) m
  have c1 : (((W.traceOfFrobenius : ℤ) : ℝ) : ℂ) = (W.traceOfFrobenius : ℂ) := by norm_cast
  have c2 : ((((Nat.card k : ℤ)) : ℝ) : ℂ) = (Nat.card k : ℂ) := by norm_cast
  rw [c1, c2] at e2
  rw [← e1, e2]

/-- **Tate's theorem for the powers of every ordinary elliptic curve over a finite field.** If the trace of Frobenius
is prime to the size of the field, every Tate class of the model of `Wⁿ` is a rational combination of products of Tate
classes of degree 2, the divisor classes. -/
theorem tate_ordinary (hord : IsCoprime W.traceOfFrobenius (Nat.card k : ℤ)) (n j : ℕ) :
    TateCl n W.traceOfFrobenius (Nat.card k : ℤ) j ⊆
      (Submodule.span ℚ (TateCl n W.traceOfFrobenius (Nat.card k : ℤ) 1) ^ j : Submodule ℚ (Λ n)) := by
  have hq : (2 : ℤ) ≤ Nat.card k := by
    have := Finite.one_lt_card (α := k)
    omega
  have hb := strict_of_coprime (RH.FreyStitch.hasse_bound W) hq hord
  exact tate_classes_generated_by_divisors hb (hgen_of_coprime hb hq hord) j

/-- **The Tate classes of an ordinary curve are the Hodge classes of a CM torus**: the shape `π − a`, which is CM. -/
theorem tate_ordinary_eq_Hdg (hord : IsCoprime W.traceOfFrobenius (Nat.card k : ℤ)) (n j : ℕ) :
    TateCl n W.traceOfFrobenius (Nat.card k : ℤ) j =
        Hdg n (holeShape (Nat.card k : ℤ) W.traceOfFrobenius - W.traceOfFrobenius) j ∧
      RH.CMTorus.HodgeLocus.IsCM (holeShape (Nat.card k : ℤ) W.traceOfFrobenius - W.traceOfFrobenius) := by
  have hq : (2 : ℤ) ≤ Nat.card k := by
    have := Finite.one_lt_card (α := k)
    omega
  have hb := strict_of_coprime (RH.FreyStitch.hasse_bound W) hq hord
  exact ⟨tateCl_eq_Hdg hb (hgen_of_coprime hb hq hord) j, frob_shape_isCM hb⟩

end Curve

section Frey

open RH.FreyStitch WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]

theorem frey_band :
    (((freyAB A B).apOfModel p : ℤ) : ℝ) ^ 2 < 4 * (((p : ℤ)) : ℝ) := by
  exact_mod_cast (freyAB_matter (p := p) A B).1

/-- **The Frey curve's Frobenius is a CM corner at every prime where it is elliptic.** `a_p² < 4p` strictly
(`freyAB_matter`), so with `π = holeShape p a_p` the shape `π − a_p` is CM, and Frobenius acts on its `H^{s,t}` by
`π^s π̄^t`. -/
theorem frey_corner (n s t : ℕ) :
    RH.CMTorus.HodgeLocus.IsCM (holeShape (p : ℤ) ((freyAB A B).apOfModel p) - (freyAB A B).apOfModel p) ∧
      ∀ x ∈ Hpq n (holeShape (p : ℤ) ((freyAB A B).apOfModel p) - (freyAB A B).apOfModel p) s t,
        Fr n ((freyAB A B).apOfModel p) (p : ℤ) x =
          (holeShape (p : ℤ) ((freyAB A B).apOfModel p) ^ s *
            starRingEnd ℂ (holeShape (p : ℤ) ((freyAB A B).apOfModel p)) ^ t) • x :=
  ⟨frob_shape_isCM (frey_band (p := p) A B), fun _ hx => Fr_Hpq (frey_band (p := p) A B) hx⟩

/-- **The Frey count from the model's Frobenius**: `#E_{A,B}(𝔽_{pᵐ}) = pᵐ + 1 − (πᵐ + π̄ᵐ)`, `π = holeShape p a_p`. -/
theorem frey_card_shape (m : ℕ) [NeZero m] :
    (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℂ) =
      (p : ℂ) ^ m + 1 -
        (holeShape (p : ℤ) ((freyAB A B).apOfModel p) ^ m +
          starRingEnd ℂ (holeShape (p : ℤ) ((freyAB A B).apOfModel p)) ^ m) := by
  obtain ⟨α, -, hs, hp, hm⟩ := freyAB_spin_circle (p := p) A B
  rw [hm m]
  have e1 := lucasV_eq_of_roots hs hp m
  have e2 := lucasV_eq_of_roots (holeShape_add_conj _ _) (holeShape_mul_conj (frey_band (p := p) A B).le) m
  have c1 : ((((freyAB A B).apOfModel p : ℤ) : ℝ) : ℂ) = ((freyAB A B).apOfModel p : ℂ) := by norm_cast
  have c2 : ((((p : ℤ)) : ℝ) : ℂ) = (p : ℂ) := by norm_cast
  rw [c1, c2] at e2
  rw [← e1, e2]

/-- **Tate's theorem for the powers of the Frey curve at every ordinary prime**: where `E_{A,B}` is elliptic modulo
`p` and `p ∤ a_p`, every Tate class of the model of `E_{A,B}ⁿ` is a rational combination of products of divisor
classes. -/
theorem frey_tate (hord : ¬ (p : ℤ) ∣ (freyAB A B).apOfModel p) (n j : ℕ) :
    TateCl n ((freyAB A B).apOfModel p) (p : ℤ) j ⊆
      (Submodule.span ℚ (TateCl n ((freyAB A B).apOfModel p) (p : ℤ) 1) ^ j : Submodule ℚ (Λ n)) := by
  have hq : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hc : IsCoprime ((freyAB A B).apOfModel p) (p : ℤ) := ((Prime.coprime_iff_not_dvd hpZ).2 hord).symm
  exact tate_classes_generated_by_divisors (frey_band (p := p) A B) (hgen_of_coprime (frey_band (p := p) A B) hq hc) j

/-- **At `p ≥ 5`, ordinary means `a_p ≠ 0`**: a nonzero multiple of `p` has square at least `p² > 4p`. -/
theorem frey_ordinary_of_ne_zero (h5 : 5 ≤ p) (ha : (freyAB A B).apOfModel p ≠ 0) :
    ¬ (p : ℤ) ∣ (freyAB A B).apOfModel p := by
  rintro ⟨c, hc⟩
  have h := (freyAB_matter (p := p) A B).1
  rw [hc] at h
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact ha hc
  have h1 : 1 ≤ c ^ 2 := by
    rcases lt_trichotomy c 0 with h' | h' | h'
    · nlinarith
    · exact absurd h' hc0
    · nlinarith
  have h5' : (5 : ℤ) ≤ p := by exact_mod_cast h5
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (p : ℤ))]

/-- **Tate's theorem for the Frey curve at every prime `p ≥ 5` where it is elliptic and `a_p ≠ 0`.** -/
theorem frey_tate_of_ne_zero (h5 : 5 ≤ p) (ha : (freyAB A B).apOfModel p ≠ 0) (n j : ℕ) :
    TateCl n ((freyAB A B).apOfModel p) (p : ℤ) j ⊆
      (Submodule.span ℚ (TateCl n ((freyAB A B).apOfModel p) (p : ℤ) 1) ^ j : Submodule ℚ (Λ n)) :=
  frey_tate (p := p) A B (frey_ordinary_of_ne_zero (p := p) A B h5 ha) n j

end Frey

section FreyAbc

open RH.FreyStitch WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

/-- **The Frey curve is elliptic modulo an odd prime exactly off `AB(A + B)`**, since `Δ = 16 (AB(A + B))²`. -/
theorem frey_isElliptic_iff (hp2 : p ≠ 2) (A B : ℤ) :
    (freyAB (A : ZMod p) (B : ZMod p)).IsElliptic ↔ ¬ (p : ℤ) ∣ A * B * (A + B) := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, freyAB_Δ, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h4 := four_ne_zero_zmod (ℓ := p) hp2
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4 * 4 by norm_num]
    exact mul_ne_zero h4 h4
  constructor
  · intro h h0
    exact h (by rw [h0]; ring)
  · intro h h0
    exact h ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.1 h0).resolve_left h16))

/-- **Tate's theorem for the powers of the Frey curve at every odd prime off `AB(A + B)` and off Deuring's
polynomial.** The supersingular primes of `E_{A,B}` are the zeros of `deuring ((p − 1)/2) A B`
(`apOfModel_freyAB_dvd_iff`). At every other odd prime of good reduction, every Tate class of the model of
`E_{A,B}ⁿ` is a rational combination of products of divisor classes. -/
theorem frey_tate_deuring (hp2 : p ≠ 2) (A B : ℤ) (hgood : ¬ (p : ℤ) ∣ A * B * (A + B))
    (hss : ¬ (p : ℤ) ∣ deuring ((p - 1) / 2) A B) (n j : ℕ) :
    TateCl n ((freyAB A B).apOfModel p) (p : ℤ) j ⊆
      (Submodule.span ℚ (TateCl n ((freyAB A B).apOfModel p) (p : ℤ) 1) ^ j : Submodule ℚ (Λ n)) := by
  have := (frey_isElliptic_iff hp2 A B).2 hgood
  have hΔ : (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0 :=
    (WeierstrassCurve.isUnit_Δ (W := freyAB (A : ZMod p) (B : ZMod p))).ne_zero
  exact frey_tate A B (fun h => hss ((apOfModel_freyAB_dvd_iff hp2 A B hΔ).1 h)) n j

end FreyAbc

/-- **abc, read on the corners of the Frey curve.** Take coprime `A + B = C`. The Frey curve is elliptic modulo an odd
prime, so that its Frobenius is a CM corner of the model (`frey_corner`), exactly when the prime does not divide `ABC`.
abc (proved in the tree, `RH.AbcRow.conjecture`, through `freyDiscSzpiro`) bounds its discriminant `16 (ABC)²` by
`rad(ABC)^{6+ε}`, the product of the odd primes where it is not a corner, times at most `2`. -/
theorem abc_frey_corners (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ A B C : ℕ, 0 < A → 0 < B → Nat.Coprime A B → A + B = C →
      |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤
          K * (OAI.NumberTheory.ABC.radical (A * B * C) : ℝ) ^ (6 + ε) ∧
        ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
          ((RH.FreyStitch.freyAB ((A : ℤ) : ZMod p) ((B : ℤ) : ZMod p)).IsElliptic ↔ ¬ p ∣ A * B * C) := by
  obtain ⟨K, hK⟩ := RH.FreyStitch.freyDiscSzpiro ε hε
  refine ⟨K, fun A B C hA hB hAB hC => ⟨hK A B C hA hB hAB hC, fun p _ hp2 => ?_⟩⟩
  rw [frey_isElliptic_iff hp2, ← hC]
  have e : ((A : ℤ) * B * ((A : ℤ) + B)) = ((A * B * (A + B) : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.natCast_dvd_natCast]

end RH.CMTorus.HodgeRing
