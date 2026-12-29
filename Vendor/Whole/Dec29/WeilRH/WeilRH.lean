import Vendor.Whole.Dec28.WeilDischarge.TauWeil

/-!
# The Riemann hypothesis for every variety over a finite field

Tom, 2026-12-29: "go do all of it". From AxiomMath's `weil_conjectures` (`RH.WeilDischarge.weilConjectures`): for a smooth
proper geometrically irreducible `X` of dimension `d` over a field with `q` elements, every Frobenius root `α ∈ A i` has
`‖α‖ = q^{i/2}`. So every zero of the local factor `1 − α q^{−s}` lies on the line `Re s = i/2`; for `i = 1` on the
critical line `Re s = ½`. Every dimension, not only curves.

* `sqrt_pow_eq_rpow`: `√(q^i) = q^{i/2}`;
* `re_eq_of_root`: a root of size `q^{i/2}` puts the zero of its factor at `Re s = i/2`;
* **`riemannHypothesis`**: the Weil multisets of every `X`, with every zero of every factor on `Re s = i/2`;
* **`riemannHypothesis_curve`**: for a curve, every zero of every factor of `H¹` on `Re s = ½`;
* **`langWeil`**: the point count over every finite extension of degree `n` is `1 + q^{dn}` up to
  `(Σ_{0<i<2d} #A i) q^{(2d−1)n/2}` (Lang–Weil, from the same multisets).

Not in `Vendor.lean`: it imports the AxiomWeil port (see `Dec28/WeilDischarge/WeilDischarge.lean`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open RH.WeilDischarge

namespace RH.WeilRH

/-- `√(q^i) = q^{i/2}`. -/
theorem sqrt_pow_eq_rpow (q i : ℕ) : √((q : ℝ) ^ i) = (q : ℝ) ^ ((i : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  ring_nf

/-- **A Frobenius root of size `q^{i/2}` puts the zero of its factor on `Re s = i/2`**: `1 − α q^{−s} = 0` forces
`Re s = i/2`. -/
theorem re_eq_of_root {q : ℕ} (hq : 1 < q) {i : ℕ} {α : ℂ} (hα : ‖α‖ = √((q : ℝ) ^ i)) {s : ℂ}
    (h : 1 - α * (q : ℂ) ^ (-s) = 0) : s.re = i / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_trans zero_lt_one hq)
  have h1 : α * (q : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn := congrArg norm h1
  rw [norm_mul, norm_one, hα, Complex.norm_natCast_cpow_of_pos (by omega) (-s), sqrt_pow_eq_rpow,
    Complex.neg_re, ← Real.rpow_add hq0] at hn
  have hlog : Real.log ((q : ℝ) ^ ((i : ℝ) / 2 + -s.re)) = 0 := by rw [hn, Real.log_one]
  rw [Real.log_rpow hq0] at hlog
  have hl : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have h0 : (i : ℝ) / 2 + -s.re = 0 := by
    rcases mul_eq_zero.1 hlog with h | h
    · exact h
    · exact absurd h hl
  linarith

/-- **The Riemann hypothesis for every smooth proper geometrically irreducible variety over a finite field.** For `X` of
dimension `d` over a field with `q` elements there are Weil multisets `A i` (Poincaré duality, Galois stability,
integrality, the trace formula) such that every zero of every factor `1 − α q^{−s}`, `α ∈ A i`, lies on `Re s = i/2`. -/
theorem riemannHypothesis (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F)))
    [GeometricallyIrreducible X.hom] [IsProper X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilMultisets F X d A ∧
      ∀ i ≤ 2 * d, ∀ α ∈ A i, ∀ s : ℂ, 1 - α * (Nat.card F : ℂ) ^ (-s) = 0 → s.re = i / 2 := by
  obtain ⟨A, hA⟩ := weilConjectures F X d
  refine ⟨A, hA, fun i hi α hα s hs => ?_⟩
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hsize := ((hA.2.1 i hi).2.2 α hα).2
  push_cast at hsize
  exact re_eq_of_root hq hsize hs

/-- **The critical line**: for a smooth proper geometrically irreducible curve (`d = 1`) every zero of every factor of
`H¹` lies on `Re s = ½`. -/
theorem riemannHypothesis_curve (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F)))
    [GeometricallyIrreducible X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilMultisets F X 1 A ∧
      ∀ α ∈ A 1, ∀ s : ℂ, 1 - α * (Nat.card F : ℂ) ^ (-s) = 0 → s.re = 1 / 2 := by
  obtain ⟨A, hA, h⟩ := riemannHypothesis F X 1
  exact ⟨A, hA, fun α hα s hs => by simpa using h 1 (by norm_num) α hα s hs⟩

/-- Poincaré duality at `i = 0`: the top multiset is `{q^d}`. -/
theorem top_eq {F : Type} [Finite F] [Field F] {X : Over (Spec (.of F))} {d : ℕ} {A : ℕ → Multiset ℂ}
    (hA : WeilMultisets F X d A) : A (2 * d) = {(Nat.card F : ℂ) ^ d} := by
  have h := (hA.2.1 0 (Nat.zero_le _)).1
  rw [Nat.sub_zero, hA.1, Multiset.map_singleton, div_one] at h
  exact h

/-- A sum over `0 ≤ i ≤ 2d` is its two ends plus the sum over `0 < i < 2d`, for `d ≥ 1`. -/
theorem sum_Iic_split {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℂ) :
    ∑ i ∈ Finset.Iic (2 * d), g i = g 0 + g (2 * d) + ∑ i ∈ Finset.Ioo 0 (2 * d), g i := by
  have h0 : (0 : ℕ) ∈ Finset.Iic (2 * d) := by simp
  have h2 : 2 * d ∈ (Finset.Iic (2 * d)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_Iic]; omega
  have hset : ((Finset.Iic (2 * d)).erase 0).erase (2 * d) = Finset.Ioo 0 (2 * d) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_Ioo]; omega
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h2, hset]; ring

/-- **Lang–Weil for smooth proper varieties, from the Weil conjectures.** For `X` of dimension `d ≥ 1` over a field with
`q` elements and every finite extension `E` of degree `n`, `#X(E) = 1 + q^{dn}` up to
`(Σ_{0<i<2d} #A i) · q^{(2d−1)n/2}`. -/
theorem langWeil (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F)))
    [GeometricallyIrreducible X.hom] [IsProper X.hom] (d : ℕ) (hd : 1 ≤ d) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilMultisets F X d A ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        ‖(Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) - 1 -
            (Nat.card F : ℂ) ^ (d * Module.finrank F E)‖ ≤
          (∑ i ∈ Finset.Ioo 0 (2 * d), (Multiset.card (A i) : ℝ)) *
            (Nat.card F : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) * Module.finrank F E / 2) := by
  obtain ⟨A, hA⟩ := weilConjectures F X d
  refine ⟨A, hA, fun E _ _ _ => ?_⟩
  set n := Module.finrank F E with hn
  set q := Nat.card F with hqdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finite.one_lt_card (α := F)).le
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have htr := hA.2.2 E
  have h0term : (-1 : ℂ) ^ 0 * ((A 0).map (· ^ n)).sum = 1 := by
    rw [hA.1]; simp
  have htop : (-1 : ℂ) ^ (2 * d) * ((A (2 * d)).map (· ^ n)).sum = (q : ℂ) ^ (d * n) := by
    rw [top_eq hA, Multiset.map_singleton, Multiset.sum_singleton, pow_mul, neg_one_sq, one_pow, one_mul,
      ← pow_mul]
  rw [htr, sum_Iic_split hd, h0term, htop]
  have hcancel : ∀ M : ℂ, 1 + (q : ℂ) ^ (d * n) + M - 1 - (q : ℂ) ^ (d * n) = M := fun M => by ring
  rw [hcancel, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have hi2 := (hA.2.1 i (by omega)).2.2
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc ((A i).map (fun z => ‖z ^ n‖)).sum
      ≤ ((A i).map (fun _ => (q : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) * n / 2))).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
        have hz := (hi2 z hz).2
        rw [norm_pow, hz, sqrt_pow_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have hle : (i : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ 2 * d - 1)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ = (Multiset.card (A i) : ℝ) * (q : ℝ) ^ (((2 * d - 1 : ℕ) : ℝ) * n / 2) := by simp

end RH.WeilRH
