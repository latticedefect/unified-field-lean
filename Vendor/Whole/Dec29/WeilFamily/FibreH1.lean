import Vendor.Whole.Dec29.WeilFamily.JLine
import Vendor.Whole.Dec29.WeilHodge.WeilHodge

/-!
# The tower sum as `Σ_u Tr(Frob | Sym¹⁰ H¹(E_u))`, with the port's `H¹` of each fibre

Tom, 2026-12-29: "build the universal curve for tau too". `JLine.lean` writes `towerSum p n` as a sum over the
`𝔽_{pⁿ}`-points `φ` of `U = {4A³ + 27B² ≠ 0}` of `Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`, `{π_φ, π̄_φ}` the roots of `x² − a_φ x + pⁿ`
(`towerSum_eq_sum_roots`). `RH.WeilHodge.weil_H1_eq_curveRoots` (AxiomMath's `weil_conjectures` through `Ports/AxiomWeil`)
says the port's `H¹` Frobenius multiset of any smooth proper geometrically irreducible model of a Weierstrass curve is
those roots. Here the two are joined fibrewise.

* `FibreModels p n`: for every point `φ` of `U` over `𝔽_{pⁿ}`, a smooth proper geometrically irreducible curve `V φ` over
  `𝔽_{pⁿ}` that is a model of the fibre (`IsWeierstrassModel`, the point counts over every finite extension). This is the
  input a single-curve model (built separately, `Dec29/WeilModel`) supplies at each point; the fibres of a proper smooth
  `E → U` would supply it all at once.
* `h1_fibre`: for such a model, every system of Weil multisets has `A 1 = frobRoots a_φ pⁿ`.
* **`towerSum_eq_sum_sym10_H1`**: Weil multisets exist for every fibre, and for every choice of them there are `π_φ` with
  `A_φ 1 = {π_φ, π̄_φ}`, `‖π_φ‖ = √(pⁿ)`, and `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`: the trace of Frobenius on
  `Sym¹⁰` of the port's `H¹(V_φ)`, summed over the points of `U` (the stalk of `Sym¹⁰ R¹π_*ℚ_ℓ` at `φ`, read through the
  port's cohomology of the fibre).

Not in `Vendor.lean`: it imports the AxiomWeil port (through `WeilHodge.lean`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Finset ComplexConjugate
open RH.TowerCancellation RH.LefschetzTau RH.WeilDischarge RH.WeilHodge

namespace RH.WeilFamily

variable (p n : ℕ) [Fact p.Prime]

/-- **Models of the fibres of the universal curve over the `𝔽_{pⁿ}`-points of `U`.** -/
structure FibreModels where
  /-- The model over the point `φ`. -/
  V : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → Over (Spec (.of (GaloisField p n)))
  geomIrred : ∀ φ, GeometricallyIrreducible (V φ).hom
  proper : ∀ φ, IsProper (V φ).hom
  smooth : ∀ φ, SmoothOfRelativeDimension 1 (V φ).hom
  model : ∀ φ, IsWeierstrassModel p (fibre (ZMod p) (GaloisField p n) φ) (V φ)

variable {p n}

/-- **The port's `H¹` of a fibre is the fibre's `x² − a x + pⁿ`.** -/
theorem h1_fibre (hp : 5 ≤ p) (hn : n ≠ 0) (M : FibreModels p n) (φ : Coord (ZMod p) →ₐ[ZMod p] GaloisField p n)
    {A : ℕ → Multiset ℂ} (hA : WeilMultisets (GaloisField p n) (M.V φ) 1 A) :
    A 1 = frobRoots (fibre (ZMod p) (GaloisField p n) φ).traceOfFrobenius ((p : ℤ) ^ n) := by
  haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
  haveI := M.geomIrred φ
  haveI := M.proper φ
  haveI := M.smooth φ
  rw [(weil_H1_eq_curveRoots (fibre (ZMod p) (GaloisField p n) φ) (M.V φ) (M.model φ)).2 A hA, curveRoots,
    GaloisField.card p n hn]
  push_cast
  rfl

/-- **The tower sum is the sum over the points of `U` of the trace of Frobenius on `Sym¹⁰` of the port's `H¹` of the
fibre.** Weil multisets exist for every fibre model, and for every choice `A` of them there are `π_φ` with
`A_φ 1 = {π_φ, π̄_φ}`, `‖π_φ‖ = √(pⁿ)` and `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`. -/
theorem towerSum_eq_sum_sym10_H1 (hp : 5 ≤ p) (hn : n ≠ 0) (M : FibreModels p n) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (M.V φ) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (M.V φ) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) := by
  refine ⟨?_, fun A hA => ?_⟩
  · have h : ∀ φ, ∃ B : ℕ → Multiset ℂ, WeilMultisets (GaloisField p n) (M.V φ) 1 B := fun φ => by
      haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
      haveI := M.geomIrred φ
      haveI := M.proper φ
      haveI := M.smooth φ
      obtain ⟨⟨B, hB, -⟩, -⟩ := weil_H1_eq_curveRoots (fibre (ZMod p) (GaloisField p n) φ) (M.V φ) (M.model φ)
      exact ⟨B, hB⟩
    choose B hB using h
    exact ⟨B, hB⟩
  · obtain ⟨π, hπ, htw⟩ := towerSum_eq_sum_roots p n hp hn
    exact ⟨π, fun φ => ⟨(h1_fibre hp hn M φ (hA φ)).trans (hπ φ).2, (hπ φ).1⟩, htw⟩

end RH.WeilFamily
