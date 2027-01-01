import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.Totient

/-!
# The height zeta of `P¹(ℚ)`: `4φ(m)` points of height `m`, the series `4ζ(s − 1)/ζ(s)`, its poles on the line

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XX ("All cuspidal L-functions of
bounded rank in one quartic point count"), §1.2, and the guide, §5.1. There: counting primitive integer pairs up to sign on
the boundary of `[−m, m]²` gives `4φ(m)` points of height `m` on `P¹(ℚ)`; the height zeta function is `4ζ(s − 1)/ζ(s)`; its
poles in the critical strip record all the nontrivial zeros of `ζ`, with multiplicity. XX's quartic hypersurface does the
same for every cuspidal `L`-function of `GL_r`, `r ≤ N`, at once.

**What is proved here.**
* **`edge_card`**, no hypothesis: for `m ≥ 2`, the primitive pairs `(a, b) ∈ ℤ²` (`gcd(a, b) = 1`) with
  `max(|a|, |b|) = m` number `8 φ(m)`. Up to the sign `±(a, b)` that is `4φ(m)` points of `P¹(ℚ)`.
* **`LSeries_totient`**, no hypothesis: `Σ φ(m) m^{−s} = ζ(s − 1)/ζ(s)` for `Re s > 2`, from `Σ_{d ∣ n} φ(d) = n`
  (`Nat.sum_totient`) and the product of L-series.
* **`numerator_ne_zero`**, no hypothesis: `ζ(s − 1) ≠ 0` for `0 < Re s < 1` (the functional equation at `2 − s`). So in the
  strip the poles of `4ζ(s − 1)/ζ(s)` are exactly the zeros of `ζ`.
* **`poles_on_line`**: under Mathlib's `RiemannHypothesis`, every such pole has `Re s = ½`. The hypothesis is the tree's
  theorem `RH.AlpogePortErh.riemann_hypothesis` (`Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean`). It is kept explicit so
  that this file does not import the Alpöge port's cone.

**Already in the tree.** `ζ(s) Σ φ(n) n^{−s} = ζ(s − 1)` is `zeta_mul_totientSeries` (`Vendor/Whole/Dec25/SymSqEntire/Shimura/ZeroSeries.lean`, line 174), proved the same way; `LSeries_totient` is its quotient form. New here: the count `edge_card`, and the poles in the strip.

**What it teaches.** Counting rational points of `P¹` by height reads off every zero of `ζ`. The count is arithmetic
(`φ`), and the zeros are where the denominator of its Dirichlet series vanishes. It is the simplest "zeros from a count",
beside `RH.ShortCounts.short_counts`.

**What is not proved here.** The meromorphic continuation of the height zeta as a function on all of `ℂ` (the identity is
proved on `Re s > 2`; `ζ(s − 1)/ζ(s)` is the continuation), the multiplicities of the poles, and XX's quartic and its
cuspidal lines.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundaryPoisson

open Finset ArithmeticFunction LSeries Complex
open scoped Real ArithmeticFunction.zeta

/-! ## 1. The count -/

/-- The primitive pairs on the boundary of the box `[−m, m]²`. -/
def edge (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(m : ℤ)) m) ×ˢ (Icc (-(m : ℤ)) m)).filter fun p => max |p.1| |p.2| = m ∧ Int.gcd p.1 p.2 = 1

/-- The residues prime to `m` strictly inside `(−m, m)`. -/
def inner (m : ℕ) : Finset ℤ := (Ioo (-(m : ℤ)) m).filter fun b => Nat.gcd m b.natAbs = 1

theorem height_iff (m : ℤ) (hm : 0 ≤ m) (a b : ℤ) : max |a| |b| = m ↔
    ((a = m ∨ a = -m) ∧ -m ≤ b ∧ b ≤ m) ∨ ((b = m ∨ b = -m) ∧ -m ≤ a ∧ a ≤ m) := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb, max_def] <;> split_ifs <;> omega

theorem natAbs_eq_of {m : ℕ} {a : ℤ} (h : a = m ∨ a = -m) : a.natAbs = m := by
  rcases h with rfl | rfl <;> simp

theorem mem_edge {m : ℕ} (hm : 2 ≤ m) (a b : ℤ) : (a, b) ∈ edge m ↔
    ((a = m ∨ a = -m) ∧ b ∈ inner m) ∨ ((b = m ∨ b = -m) ∧ a ∈ inner m) := by
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hmm : Nat.gcd m m ≠ 1 := by rw [Nat.gcd_self]; omega
  simp only [edge, inner, mem_filter, mem_product, mem_Icc, mem_Ioo, Int.gcd_eq_natAbs_gcd_natAbs, height_iff _ hm0]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h | h, hg⟩
    · left
      refine ⟨h.1, ⟨?_, ?_⟩, by rwa [natAbs_eq_of h.1] at hg⟩
      · by_contra hc
        have : b = -m := by omega
        exact hmm (by rw [natAbs_eq_of h.1, this] at hg; simpa using hg)
      · by_contra hc
        have : b = m := by omega
        exact hmm (by rw [natAbs_eq_of h.1, this] at hg; simpa using hg)
    · right
      refine ⟨h.1, ⟨?_, ?_⟩, by rwa [natAbs_eq_of h.1, Nat.gcd_comm] at hg⟩
      · by_contra hc
        have : a = -m := by omega
        exact hmm (by rw [natAbs_eq_of h.1, this] at hg; simpa using hg)
      · by_contra hc
        have : a = m := by omega
        exact hmm (by rw [natAbs_eq_of h.1, this] at hg; simpa using hg)
  · rintro (⟨h, ⟨h1, h2⟩, hg⟩ | ⟨h, ⟨h1, h2⟩, hg⟩)
    · refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inl ⟨h, by omega, by omega⟩, ?_⟩
      rwa [natAbs_eq_of h]
    · refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inr ⟨h, by omega, by omega⟩, ?_⟩
      rwa [natAbs_eq_of h, Nat.gcd_comm]

/-- The positive half of `inner m` is `φ(m)` residues. -/
theorem inner_pos_card (m : ℕ) (hm : 2 ≤ m) : ((inner m).filter fun b => 0 < b).card = m.totient := by
  rw [Nat.totient_eq_card_coprime]
  have : ((inner m).filter fun b => 0 < b) = ((range m).filter fun a => m.Coprime a).map Nat.castEmbedding := by
    ext b
    simp only [inner, mem_filter, mem_Ioo, mem_map, mem_range, Nat.castEmbedding_apply, Nat.Coprime]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      refine ⟨b.natAbs, ⟨by omega, hg⟩, by omega⟩
    · rintro ⟨a, ⟨h1, hg⟩, rfl⟩
      have ha : a ≠ 0 := by rintro rfl; rw [Nat.gcd_zero_right] at hg; omega
      refine ⟨⟨⟨by omega, by omega⟩, by simpa using hg⟩, by omega⟩
  rw [this, card_map]

theorem inner_card (m : ℕ) (hm : 2 ≤ m) : (inner m).card = 2 * m.totient := by
  have h0 : (0 : ℤ) ∉ inner m := by
    simp only [inner, mem_filter, Int.natAbs_zero, Nat.gcd_zero_right]; omega
  have hneg : ((inner m).filter fun b => b < 0) = ((inner m).filter fun b => 0 < b).map (Equiv.neg ℤ).toEmbedding := by
    ext b
    simp only [inner, mem_filter, mem_Ioo, mem_map, Equiv.toEmbedding_apply, Equiv.neg_apply]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      exact ⟨-b, ⟨⟨⟨by omega, by omega⟩, by simpa using hg⟩, by omega⟩, by simp⟩
    · rintro ⟨c, ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩, rfl⟩
      exact ⟨⟨⟨by omega, by omega⟩, by simpa using hg⟩, by omega⟩
  have hsplit := card_filter_add_card_filter_not (s := inner m) (fun b : ℤ => 0 < b)
  have hnot : ((inner m).filter fun b => ¬ 0 < b) = (inner m).filter fun b => b < 0 := by
    ext b; simp only [mem_filter]
    constructor
    · rintro ⟨hb, h⟩; refine ⟨hb, ?_⟩; rcases lt_trichotomy b 0 with h' | rfl | h'
      · exact h'
      · exact absurd hb h0
      · exact absurd h' h
    · rintro ⟨hb, h⟩; exact ⟨hb, by omega⟩
  rw [hnot, hneg, card_map, inner_pos_card m hm] at hsplit
  omega

/-- **`8φ(m)` primitive pairs of height `m`** (`4φ(m)` points of `P¹(ℚ)`), for `m ≥ 2`. -/
theorem edge_card (m : ℕ) (hm : 2 ≤ m) : (edge m).card = 8 * m.totient := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  have hin : ∀ b ∈ inner m, -(m : ℤ) < b ∧ b < m := fun b hb => by
    simp only [inner, mem_filter, mem_Ioo] at hb; exact hb.1
  have i1 : Function.Injective (fun b : ℤ => ((m : ℤ), b)) := fun x y h => by simpa using h
  have i2 : Function.Injective (fun b : ℤ => (-(m : ℤ), b)) := fun x y h => by simpa using h
  have i3 : Function.Injective (fun a : ℤ => (a, (m : ℤ))) := fun x y h => by simpa using h
  have i4 : Function.Injective (fun a : ℤ => (a, -(m : ℤ))) := fun x y h => by simpa using h
  set S1 := (inner m).image (fun b : ℤ => ((m : ℤ), b))
  set S2 := (inner m).image (fun b : ℤ => (-(m : ℤ), b))
  set S3 := (inner m).image (fun a : ℤ => (a, (m : ℤ)))
  set S4 := (inner m).image (fun a : ℤ => (a, -(m : ℤ)))
  have d12 : Disjoint S1 S2 := by
    rw [disjoint_left]; intro p hp hq
    simp only [S1, S2, mem_image] at hp hq
    obtain ⟨x, -, rfl⟩ := hp; obtain ⟨y, -, h⟩ := hq
    simp only [Prod.mk.injEq] at h; omega
  have d34 : Disjoint S3 S4 := by
    rw [disjoint_left]; intro p hp hq
    simp only [S3, S4, mem_image] at hp hq
    obtain ⟨x, -, rfl⟩ := hp; obtain ⟨y, -, h⟩ := hq
    simp only [Prod.mk.injEq] at h; omega
  have d : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [disjoint_left]; intro p hp hq
    simp only [S1, S2, S3, S4, mem_union, mem_image] at hp hq
    rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hq with ⟨y, hy, h⟩ | ⟨y, hy, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> have := hin x hx <;> omega
  have heq : edge m = (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    ext ⟨a, b⟩
    rw [mem_edge hm]
    simp only [S1, S2, S3, S4, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨h | h, hb⟩ | ⟨h | h, ha⟩)
      · exact Or.inl (Or.inl ⟨b, hb, h.symm, rfl⟩)
      · exact Or.inl (Or.inr ⟨b, hb, h.symm, rfl⟩)
      · exact Or.inr (Or.inl ⟨a, ha, rfl, h.symm⟩)
      · exact Or.inr (Or.inr ⟨a, ha, rfl, h.symm⟩)
    · rintro ((⟨x, hx, h1, rfl⟩ | ⟨x, hx, h1, rfl⟩) | (⟨x, hx, rfl, h1⟩ | ⟨x, hx, rfl, h1⟩))
      · exact Or.inl ⟨Or.inl h1.symm, hx⟩
      · exact Or.inl ⟨Or.inr h1.symm, hx⟩
      · exact Or.inr ⟨Or.inl h1.symm, hx⟩
      · exact Or.inr ⟨Or.inr h1.symm, hx⟩
  rw [heq, card_union_of_disjoint d, card_union_of_disjoint d12, card_union_of_disjoint d34]
  rw [card_image_of_injective _ i1, card_image_of_injective _ i2, card_image_of_injective _ i3,
    card_image_of_injective _ i4, inner_card m hm]
  ring

/-! ## 2. The series -/

/-- `φ` as an arithmetic function with complex values. -/
def phiC : ArithmeticFunction ℂ := ⟨fun n => (n.totient : ℂ), by simp⟩

theorem zeta_mul_phi (n : ℕ) : ((ζ : ArithmeticFunction ℂ) * phiC) n = n := by
  rw [coe_zeta_mul_apply]
  simp only [phiC, ArithmeticFunction.coe_mk]
  exact_mod_cast Nat.sum_totient n

theorem LSeries_id {s : ℂ} (hs : 2 < s.re) : LSeries (fun n : ℕ => (n : ℂ)) s = riemannZeta (s - 1) := by
  have h1 : 1 < (s - 1).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow h1, LSeries]
  refine tsum_congr fun n => ?_
  rw [term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
    have : s - 1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; linarith
    rw [Complex.zero_cpow this]
  · rw [if_neg hn]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
    field_simp

/-- **`Σ φ(m) m^{−s} = ζ(s − 1)/ζ(s)`** for `Re s > 2`. -/
theorem LSeries_totient {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (n.totient : ℂ)) s = riemannZeta (s - 1) / riemannZeta s := by
  have hs1 : 1 < s.re := by linarith
  have hz : LSeriesSummable (fun n => (ζ : ArithmeticFunction ℂ) n) s := by
    simp_rw [natCoe_apply]; exact LSeriesSummable_zeta_iff.2 hs1
  have hZ : LSeries (fun n => (ζ : ArithmeticFunction ℂ) n) s = riemannZeta s := by
    simp_rw [natCoe_apply]; exact LSeries_zeta_eq_riemannZeta hs1
  have hp : LSeriesSummable (fun n => phiC n) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n hn => ?_⟩
    simp only [phiC, ArithmeticFunction.coe_mk, Complex.norm_natCast, one_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact_mod_cast Nat.totient_le n
  have hmul := LSeries_mul' hz hp
  have hl : LSeries (fun n => ((ζ : ArithmeticFunction ℂ) * phiC) n) s = riemannZeta (s - 1) := by
    simp_rw [zeta_mul_phi]; exact LSeries_id hs
  rw [hl, hZ] at hmul
  have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have hphi : (fun n : ℕ => (n.totient : ℂ)) = fun n => phiC n := funext fun n => rfl
  rw [hphi, hmul, mul_div_cancel_left₀ _ hne]

/-! ## 3. The poles in the strip -/

/-- **The numerator does not vanish in the strip**: `ζ(s − 1) ≠ 0` for `0 < Re s < 1`. -/
theorem numerator_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : riemannZeta (s - 1) ≠ 0 := by
  set w : ℂ := 2 - s with hw
  have hwre : w.re = 2 - s.re := by simp [hw]
  have hwn : ∀ n : ℕ, w ≠ -n := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hw1 : w ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [show 1 - w = s - 1 by rw [hw]; ring] at hfe
  rw [hfe]
  have hz : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hwre]; linarith)
  have hg : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
  have hc : Complex.cos (π * w / 2) ≠ 0 := by
    rw [Ne, Complex.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hk' : w = 2 * k + 1 := by
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp at hk
      exact hk
    have := congrArg Complex.re hk'
    simp at this
    rw [hwre] at this
    have hk1 : (0 : ℝ) < k := by linarith
    have hk2 : (k : ℝ) < 1 / 2 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast hk1
    have : (k : ℝ) ≥ 1 := by exact_mod_cast this
    linarith
  have h2 : (2 : ℂ) * (2 * π) ^ (-w) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    have hx : (2 : ℂ) * π ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [Complex.cpow_def_of_ne_zero hx]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hg) hc) hz

/-- **The poles of `4ζ(s − 1)/ζ(s)` in the strip lie on the line**, given Mathlib's `RiemannHypothesis` (the tree's
`RH.AlpogePortErh.riemann_hypothesis`): a zero of the denominator with `0 < Re s < 1` has a nonzero numerator and
`Re s = ½`. -/
theorem poles_on_line (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (s - 1) ≠ 0 ∧ s.re = 1 / 2 := by
  refine ⟨numerator_ne_zero h0 h1, hRH s hz ?_ ?_⟩
  · rintro ⟨n, rfl⟩
    simp at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro rfl; simp at h1

end RH.BoundaryPoisson

#print axioms RH.BoundaryPoisson.edge_card
#print axioms RH.BoundaryPoisson.LSeries_totient
#print axioms RH.BoundaryPoisson.numerator_ne_zero
#print axioms RH.BoundaryPoisson.poles_on_line
