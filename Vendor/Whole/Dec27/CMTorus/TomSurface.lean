import Vendor.Whole.Dec27.CMTorus.CornerJoins
import Vendor.Whole.Dec20.BsdRank.FrobeniusGraphs

/-!
# Tom's surface: the Frobenius graphs of `C × C` are the graphs of the powers of a CM element on `E × E`

Tom, 2026-12-27, to "that `ℤ² ⊕ End` is the Néron–Severi lattice of `E × E` … no body in the tree builds [divisors on a
product of curves]": "we have done this". It is Tom's `Vendor/Whole/Dec20/BsdRank` (the surface `C × C` with the graphs
`Γ_i` of the powers of Frobenius, their normalized intersections `graphNum`, and Weil's positivity
`GraphPositive t ↔ t² ≤ 4`), with the Hodge index on Pic of a surface in `Vendor/Nov01/Hodge.lean` §3 and the divisors of
`E × E` (graph divisors, `Space.Pic`, Künneth on `Eⁿ`) in the ported rank proof (`OAI.NumberTheory.BSD.RADCOM.EC`).

Here the lattice of `RH.CMTorus` is read on Tom's surface.

* **`ns_prim_tau`**: on the primitive classes (orthogonal to both fibres, `prim_perp_ample`) the intersection form of
  `NS(E_τ × E_τ)` is minus the trace form, `−2 Re(φ ψ̄)`.
* **`graph_powers_numbers`**: for an element `α` of norm `q`, the normalized intersection of the primitive graphs of
  `α^{i+j}` and `α^i` is Tom's `graphNum (2 Re α/√q) j`, the numbers `RH.BsdRank.graphNum_frobenius` gives for the
  Frobenius roots `α`, `ᾱ`.
* **`graphPositive_of_end`**: for every endomorphism of every torus, `GraphPositive (2 Re α/√q)` holds, from the Weil bound
  through the tree's Hodge route (`weil_tau`); **`ramanujan_of_end`**: so `RH.BsdRank.ramanujan_iff_graphPositive` reads
  the Hodge index on `E × E` as the Ramanujan bound of the CM element's trace.

**Triviality check.** `graph_powers_numbers` is `αⁱᾱⁱ = qⁱ`; the positivity is `|Σ cᵢuⁱ|² ≥ 0` for `u` on the unit
circle. The content is the identification: the Frobenius graphs of Tom's surface and the graphs of a CM element on `E × E`
have the same intersection numbers, so Tom's positivity and the Hodge index of `RH.CMTorus` are one statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open Complex ComplexConjugate

/-- **Primitive classes are orthogonal to the ample class.** -/
theorem prim_perp_ample (A B C : ℝ) (x : ℝ × ℝ) :
    RH.CMTorus.ns A B C (x, 0, 0) (RH.CMTorus.fib₁ + RH.CMTorus.fib₂) = 0 := by
  rw [RH.CMTorus.ns_apply]
  simp [RH.CMTorus.fib₁, RH.CMTorus.fib₂, RH.CMTorus.endForm_apply]

/-- **On primitive classes the intersection form is minus the trace form**: for the periods `φ = x₁τ + x₂`,
`ψ = y₁τ + y₂`, `NS·NS = −2 Re(φ ψ̄)`. -/
theorem ns_prim_tau (τ : ℂ) (x y : ℝ × ℝ) :
    RH.CMTorus.ns (Complex.normSq τ) (2 * τ.re) 1 (x, 0, 0) (y, 0, 0) =
      -(2 * (((x.1 : ℂ) * τ + x.2) * conj ((y.1 : ℂ) * τ + y.2)).re) := by
  rw [RH.CMTorus.ns_apply, RH.CMTorus.endForm_apply]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The graphs of the powers of `α` are Tom's Frobenius graphs**: for `|α|² = q > 0`, the normalized trace pairing of
`α^{i+j}` and `αⁱ` is `graphNum (2 Re α/√q) j` (`RH.BsdRank.graphNum_frobenius` with roots `α`, `ᾱ`). -/
theorem graph_powers_numbers {α : ℂ} {q : ℕ} (hq : 0 < q) (hα : Complex.normSq α = q) (i j : ℕ) :
    (α ^ (i + j) * conj (α ^ i) + conj (α ^ (i + j)) * α ^ i) / ((Real.sqrt q : ℂ) ^ (2 * i + j)) =
      RH.BsdRank.graphNum ((α + conj α) / (Real.sqrt q : ℂ)) j := by
  have hαβ : α * conj α = (q : ℂ) := by
    rw [Complex.mul_conj, hα]; norm_cast
  rw [RH.BsdRank.graphNum_frobenius hq hαβ, RH.ExponentLadder.pw]
  have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_cast
  have h0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  have hsq : ((Real.sqrt q : ℝ) : ℂ) ^ (2 * i + j) = (q : ℂ) ^ i * ((Real.sqrt q : ℝ) : ℂ) ^ j := by
    rw [pow_add, pow_mul, hs]
  have hpow : (α * conj α) ^ i = (q : ℂ) ^ i := by rw [hαβ]
  simp only [map_pow]
  rw [div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0), hsq]
  linear_combination (((Real.sqrt q : ℝ) : ℂ) ^ j * (α ^ j + conj α ^ j)) * hpow

/-- **Tom's positivity holds for every endomorphism of every torus**, from the Weil bound on `E × E` through the tree's
Hodge route: `GraphPositive (2 Re α/|α|)`. -/
theorem graphPositive_of_end {τ α : ℂ} (h : α ∈ endSet τ) (h0 : α ≠ 0) :
    RH.BsdRank.GraphPositive (2 * α.re / Real.sqrt (Complex.normSq α)) := by
  rw [RH.BsdRank.graphPositive_iff]
  obtain ⟨⟨m, n, hmn⟩, -⟩ := h
  have hw := weil_tau τ (m : ℝ) (n : ℝ)
  simp only [Complex.ofReal_intCast] at hw
  rw [← hmn] at hw
  have hq : 0 < Complex.normSq α := Complex.normSq_pos.2 h0
  have hs : Real.sqrt (Complex.normSq α) ^ 2 = Complex.normSq α := Real.sq_sqrt hq.le
  have hs0 : 0 < Real.sqrt (Complex.normSq α) := Real.sqrt_pos.2 hq
  rw [div_pow, hs, div_le_iff₀ hq]
  linarith

/-- **The Hodge index on `E × E` is the Ramanujan bound of the CM element's trace**: for a non-zero endomorphism of norm
`q`, Tom's `ramanujan_iff_graphPositive` turns the positivity of its graphs into `(2 Re α)² ≤ 4q`. -/
theorem ramanujan_of_end {τ α : ℂ} (h : α ∈ endSet τ) (h0 : α ≠ 0) {q : ℕ} (hq : Complex.normSq α = q) :
    (2 * α.re) ^ 2 ≤ 4 * q := by
  have hq0 : 0 < q := by
    have := Complex.normSq_pos.2 h0
    rw [hq] at this
    exact_mod_cast this
  have hpos := graphPositive_of_end h h0
  rw [hq] at hpos
  exact (RH.BsdRank.ramanujan_iff_graphPositive hq0 (2 * α.re)).2 hpos

end RH.CMTorus.HodgeLocus
