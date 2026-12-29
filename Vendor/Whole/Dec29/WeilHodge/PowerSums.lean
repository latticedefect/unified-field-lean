import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec25.CurveZeta.PointCounts

/-!
# Power sums fix the Frobenius roots: the algebraic half of the join of `H¹` to `x² − a x + q`

Tom, 2026-12-29: "wire it up". The Weil conjectures (AxiomMath's `weil_conjectures`, `RH.WeilDischarge.weilConjectures`)
give, for a smooth proper geometrically irreducible curve `X` over `𝔽_q`, multisets `A i` with `A 0 = {1}`, `A 2 = {q}` and
`#X(𝔽_{qⁿ}) = 1 − Σ_{α ∈ A 1} αⁿ + qⁿ`. The tree's Frobenius of an elliptic curve `W` over `𝔽_q` is the quadratic
`x² − a x + q`, `a` the FLT tree's `traceOfFrobenius` (`RH.FrobeniusCount.frobenius_charPoly_ap`,
`RH.CMTorus.HodgeRing.frob`), and `#W(𝔽_{qⁿ}) = qⁿ + 1 − (αⁿ + ᾱⁿ)` for its roots (`RH.FreyStitch.spin_circle`, from P2M's
`hasse_elliptic_curve`). This file is the step that needs no geometry: a multiset of nonzero complex numbers is fixed by
its power sums `Σ αⁿ`, `n ≥ 1`. So equal point counts force `A 1` to be the root multiset of `x² − a x + q`.

* **`multiset_eq_of_powerSum_eq`**: two multisets of nonzero complex numbers with the same power sums for every `n ≥ 1`
  are equal (Artin's independence of the characters `n ↦ cⁿ`, Mathlib's `linearIndependent_monoidHom`);
* `eq_pair_of_powerSum`: power sums `αⁿ + βⁿ` with `α, β ≠ 0` force `{α, β}`;
* `frobPoly`, `frobRoots`: the quadratic `x² − a x + q` over `ℂ` and its root multiset; **`frobRoots_powerSum`**: its
  power sums are the tree's recursion `RH.CurveZeta.powerSum` (`s₀ = 2`, `s₁ = a`, `s_{m+2} = a s_{m+1} − q s_m`);
* **`eq_frobRoots_of_powerSum`**, **`h1_eq_frobRoots_of_counts`**: a multiset of nonzero numbers whose power sums are
  those of `x² − a x + q`, for instance the `H¹` multiset of a curve with the point counts `qⁿ + 1 − s_n`, is the root
  multiset; **`eq_frobRoots_of_card_two`**: with two elements, the counts over `𝔽_q` and `𝔽_{q²}` already fix it;
* the elliptic curve: **`curveRoots_count`** (`#W(𝔽_{qᵐ}) = qᵐ + 1 − Σ_{z ∈ curveRoots W} zᵐ`), `curveRoots_norm`
  (`‖z‖ = √q`), `curveRoots_ne_zero`, `curveRoots_card`, from `RH.FreyStitch.spin_circle`.

The geometric half (`WeilHodge.lean`) imports the AxiomWeil port; this file does not, and its import closure holds neither
grh-compact nor P2M's `GeometricallyIrreducible.geometricallyConnected`, so the port can sit on top of it.
-/

set_option autoImplicit false

noncomputable section

open Polynomial ComplexConjugate

namespace RH.WeilHodge

/-! ## Power sums determine a multiset of nonzero complex numbers -/

/-- The power sum of `A` at `n`, written over any finset containing the support of `A`. -/
theorem powerSum_eq_sum_count [DecidableEq ℂ] (A : Multiset ℂ) {S : Finset ℂ} (hS : A.toFinset ⊆ S) (n : ℕ) :
    (A.map (· ^ n)).sum = ∑ c ∈ S, (A.count c : ℂ) * c ^ n := by
  rw [Finset.sum_multiset_map_count, Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun c _ => by rw [nsmul_eq_mul]
  · intro c _ hc
    rw [Multiset.count_eq_zero_of_notMem (fun h => hc (Multiset.mem_toFinset.2 h)), zero_smul]

/-- **Power sums determine a multiset of nonzero complex numbers.** If `Σ_{a ∈ A} aⁿ = Σ_{b ∈ B} bⁿ` for every `n ≥ 1`
and neither multiset contains `0`, then `A = B`. The difference of the counts `m(c)` satisfies `Σ_c m(c) c · cⁿ = 0` for
every `n ≥ 0`; the characters `n ↦ cⁿ` of `ℕ` are linearly independent (Artin), so `m(c) c = 0`, and `c ≠ 0`. -/
theorem multiset_eq_of_powerSum_eq {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (h : ∀ n : ℕ, 1 ≤ n → (A.map (· ^ n)).sum = (B.map (· ^ n)).sum) : A = B := by
  classical
  set S : Finset ℂ := (A + B).toFinset with hSdef
  have hAS : A.toFinset ⊆ S := fun c hc => by
    rw [hSdef, Multiset.mem_toFinset, Multiset.mem_add]
    exact Or.inl (Multiset.mem_toFinset.1 hc)
  have hBS : B.toFinset ⊆ S := fun c hc => by
    rw [hSdef, Multiset.mem_toFinset, Multiset.mem_add]
    exact Or.inr (Multiset.mem_toFinset.1 hc)
  have hv : LinearIndependent ℂ (fun c : ℂ => ⇑(powersHom ℂ c)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective
  have hzero : ∀ c ∈ S, ((A.count c : ℂ) - B.count c) * c = 0 := by
    refine linearIndependent_iff'.1 hv S (fun c => ((A.count c : ℂ) - B.count c) * c) ?_
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, powersHom_apply, Pi.zero_apply]
    have h1 := h (Multiplicative.toAdd x + 1) (by omega)
    rw [powerSum_eq_sum_count A hAS, powerSum_eq_sum_count B hBS, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine Multiset.ext.2 fun c => ?_
  by_cases hc : c ∈ S
  · have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hSdef, Multiset.mem_toFinset, Multiset.mem_add] at hc
      rcases hc with h0 | h0
      · exact hA h0
      · exact hB h0
    have h2 := (mul_eq_zero.1 (hzero c hc)).resolve_right hc0
    exact_mod_cast sub_eq_zero.1 h2
  · rw [Multiset.count_eq_zero_of_notMem (fun h' => hc (hAS (Multiset.mem_toFinset.2 h'))),
      Multiset.count_eq_zero_of_notMem (fun h' => hc (hBS (Multiset.mem_toFinset.2 h')))]

/-- Power sums `αⁿ + βⁿ` (`n ≥ 1`) with `α, β ≠ 0` force the multiset `{α, β}`. -/
theorem eq_pair_of_powerSum {A : Multiset ℂ} (hA : (0 : ℂ) ∉ A) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → (A.map (· ^ n)).sum = α ^ n + β ^ n) : A = {α, β} := by
  refine multiset_eq_of_powerSum_eq hA ?_ fun n hn => ?_
  · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨hα.symm, hβ.symm⟩
  · rw [h n hn, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]

/-! ## The tree's Frobenius quadratic -/

/-- **The tree's Frobenius quadratic** `x² − a x + q`, over `ℂ`. -/
def frobPoly (a q : ℤ) : ℂ[X] := X ^ 2 - C (a : ℂ) * X + C (q : ℂ)

/-- Its roots, with multiplicity. -/
def frobRoots (a q : ℤ) : Multiset ℂ := (frobPoly a q).roots

theorem frobPoly_eq {a q : ℤ} {α β : ℂ} (hs : α + β = a) (hm : α * β = q) :
    frobPoly a q = (X - C α) * (X - C β) := by
  rw [frobPoly, ← hs, ← hm, map_add, map_mul]
  ring

/-- With `α + β = a` and `αβ = q`, the root multiset of `x² − a x + q` is `{α, β}`. -/
theorem frobRoots_eq {a q : ℤ} {α β : ℂ} (hs : α + β = a) (hm : α * β = q) :
    frobRoots a q = {α, β} := by
  rw [frobRoots, frobPoly_eq hs hm, roots_mul (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)),
    roots_X_sub_C, roots_X_sub_C, Multiset.singleton_add, Multiset.insert_eq_cons]

/-- Every root of `x² − a x + q` is a root: `z² − a z + q = 0`. -/
theorem frobRoots_isRoot {a q : ℤ} {z : ℂ} (hz : z ∈ frobRoots a q) : z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0 := by
  have h := (mem_roots (by
    obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
    rw [frobPoly_eq hs hm]
    exact mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β))).1 hz
  simpa [frobPoly] using h

/-- `∏_{z} (x − z)` over the roots is `x² − a x + q`: the quadratic splits over `ℂ`. -/
theorem prod_frobRoots (a q : ℤ) : ((frobRoots a q).map (fun z => X - C z)).prod = frobPoly a q := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
  rw [frobRoots_eq hs hm, frobPoly_eq hs hm, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

/-- Two roots, with multiplicity. -/
theorem frobRoots_card (a q : ℤ) : Multiset.card (frobRoots a q) = 2 := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
  rw [frobRoots_eq hs hm]
  rfl

/-- **The power sums of the roots are the tree's recursion** `RH.CurveZeta.powerSum`: `s₀ = 2`, `s₁ = a`,
`s_{m+2} = a s_{m+1} − q s_m`. -/
theorem frobRoots_powerSum (a q : ℤ) (n : ℕ) :
    ((frobRoots a q).map (· ^ n)).sum = (RH.CurveZeta.powerSum a q n : ℂ) := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
  rw [frobRoots_eq hs hm, RH.CurveZeta.powerSum_eq hs hm, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]

/-- `0` is not a root of `x² − a x + q` when `q ≠ 0`. -/
theorem zero_notMem_frobRoots {a q : ℤ} (hq : q ≠ 0) : (0 : ℂ) ∉ frobRoots a q := by
  intro h
  have h0 := frobRoots_isRoot h
  have h1 : ((q : ℤ) : ℂ) = 0 := by linear_combination h0
  exact hq (by exact_mod_cast h1)

/-- **A multiset of nonzero numbers with the power sums of `x² − a x + q` is its root multiset.** -/
theorem eq_frobRoots_of_powerSum {A : Multiset ℂ} (hA : (0 : ℂ) ∉ A) {a q : ℤ} (hq : q ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → (A.map (· ^ n)).sum = (RH.CurveZeta.powerSum a q n : ℂ)) : A = frobRoots a q :=
  multiset_eq_of_powerSum_eq hA (zero_notMem_frobRoots hq) fun n hn => by rw [h n hn, frobRoots_powerSum]

/-- **The `H¹` multiset of a curve with the point counts of `x² − a x + q` is its root multiset.** If
`N n = 1 − Σ_{α ∈ A} αⁿ + qⁿ` (the Lefschetz trace formula of a curve, `A 0 = {1}`, `A 2 = {q}`) and
`N n = qⁿ + 1 − s_n` for every `n ≥ 1`, with `0 ∉ A`, then `A` is the root multiset of `x² − a x + q`. -/
theorem h1_eq_frobRoots_of_counts {A : Multiset ℂ} (hA : (0 : ℂ) ∉ A) {a q : ℤ} (hq : q ≠ 0) (N : ℕ → ℂ)
    (hLef : ∀ n : ℕ, 1 ≤ n → N n = 1 - (A.map (· ^ n)).sum + (q : ℂ) ^ n)
    (hcount : ∀ n : ℕ, 1 ≤ n → N n = (q : ℂ) ^ n + 1 - (RH.CurveZeta.powerSum a q n : ℂ)) : A = frobRoots a q :=
  eq_frobRoots_of_powerSum hA hq fun n hn => by
    have h := (hLef n hn).symm.trans (hcount n hn)
    linear_combination -h

/-- **Two elements and two counts.** A multiset with two elements whose first two power sums are `a` and `a² − 2q` is
the root multiset of `x² − a x + q` (Newton: `e₂ = (p₁² − p₂)/2`). So for a curve of genus one (`#A 1 = 2`) the counts
over `𝔽_q` and `𝔽_{q²}` already fix `A 1`. -/
theorem eq_frobRoots_of_card_two {A : Multiset ℂ} (hcard : Multiset.card A = 2) {a q : ℤ}
    (h1 : (A.map (· ^ 1)).sum = (a : ℂ)) (h2 : (A.map (· ^ 2)).sum = (a : ℂ) ^ 2 - 2 * (q : ℂ)) :
    A = frobRoots a q := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hcard
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, pow_one] at h1 h2
  have hm : x * y = (q : ℂ) := by linear_combination (1 / 2 : ℂ) * (x + y + (a : ℂ)) * h1 - (1 / 2 : ℂ) * h2
  rw [frobRoots_eq h1 hm]

/-! ## The elliptic curve: the roots of its Frobenius quadratic -/

section Curve

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **The tree's Frobenius roots of `W`**: the roots of `x² − a x + q`, `a` the FLT tree's trace of Frobenius
`q + 1 − #W(𝔽_q)`, `q = #k`. -/
abbrev curveRoots : Multiset ℂ := frobRoots W.traceOfFrobenius (Nat.card k)

/-- The curve's roots are `α, ᾱ` of the spin circle (`RH.FreyStitch.spin_circle`, P2M's Hasse). -/
theorem curveRoots_eq_spin : ∃ α : ℂ, ‖α‖ = √(Nat.card k : ℝ) ∧ curveRoots W = {α, conj α} ∧
    ∀ (m : ℕ) [NeZero m], (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℂ) =
      (Nat.card k : ℂ) ^ m + 1 - (α ^ m + conj α ^ m) := by
  obtain ⟨α, hα, hs, hp, hm⟩ := RH.FreyStitch.spin_circle (p := p) W
  refine ⟨α, hα, frobRoots_eq hs ?_, hm⟩
  rw [hp]
  push_cast
  ring

/-- **The count of every layer of the tower from the curve's roots**: `#W(𝔽_{qᵐ}) = qᵐ + 1 − Σ_{z ∈ curveRoots W} zᵐ`. -/
theorem curveRoots_count (m : ℕ) [NeZero m] :
    (Nat.card (W.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℂ) =
      (Nat.card k : ℂ) ^ m + 1 - ((curveRoots W).map (· ^ m)).sum := by
  obtain ⟨α, -, hr, hm⟩ := curveRoots_eq_spin (p := p) W
  rw [hm m, hr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]

/-- Every root has absolute value `√q` (Hasse). -/
theorem curveRoots_norm {z : ℂ} (hz : z ∈ curveRoots W) : ‖z‖ = √(Nat.card k : ℝ) := by
  obtain ⟨r, _⟩ := CharP.exists k
  have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
  obtain ⟨α, hα, hr, -⟩ := curveRoots_eq_spin (p := r) W
  rw [hr, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hα
  · rw [Complex.norm_conj, hα]

theorem curveRoots_ne_zero : (0 : ℂ) ∉ curveRoots W := by
  intro h
  have h0 := curveRoots_norm W h
  rw [norm_zero] at h0
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  exact (Real.sqrt_pos.2 hq).ne' h0.symm

end Curve

end RH.WeilHodge
