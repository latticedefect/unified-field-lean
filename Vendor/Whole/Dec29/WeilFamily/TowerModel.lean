import Vendor.Whole.Dec29.WeilModel.WeilModel
import Vendor.Whole.Dec29.WeilFamily.FibreH1

/-!
# `τ`'s tower sum is `Σ_{u ∈ U(𝔽_{pⁿ})} Tr(Frob | Sym¹⁰ H¹(E_u))`, with no hypothesis

Tom, 2026-12-29: "build the universal curve for tau too". `FibreH1.lean` turns models of the fibres of the universal curve
over the points of `U = {4A³ + 27B² ≠ 0}` (`FibreModels p n`) into `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`, with
`{π_φ, π̄_φ}` the port's `H¹` Frobenius multiset of the model of the fibre. `RH.WeilModel.model W` (`Dec29/WeilModel`) is a
smooth proper geometrically irreducible curve with the points of `W` over every finite extension
(`isProper_model`, `smooth_model`, `geometricallyIrreducible_model`, `RH.WeilModel.isWeierstrassModel`), for every elliptic
`W` over a finite field. Here it fills `FibreModels`:

* `fibreModels`: `φ ↦ model (fibre φ)`, for `p ≥ 5` (the fibres `y² = x³ + φ(A) x + φ(B)` are elliptic);
* **`towerSum_eq_sum_sym10_H1_model`**: for `p ≥ 5` and `n ≥ 1`, Weil multisets of the models of the fibres exist, and for
  every choice `A` of them there are `π_φ` with `A_φ 1 = {π_φ, π̄_φ}`, `‖π_φ‖ = √(pⁿ)` and
  `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`, the sum over the `𝔽_{pⁿ}`-points `φ : 𝔽_p[A, B][1/Δ] → 𝔽_{pⁿ}` of `U`
  of the trace of Frobenius on `Sym¹⁰` of the port's `H¹` of the fibre's model;
* **`towerSum_eq_sum_sym10_H1_schemePoints`**: the same over the `𝔽_{pⁿ}`-points `Spec 𝔽_{pⁿ} ⟶ U` of the scheme `U` over
  `Spec 𝔽_p`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Finset ComplexConjugate
open RH.TowerCancellation RH.WeilDischarge RH.WeilHodge

namespace RH.WeilFamily

variable {p n : ℕ} [Fact p.Prime]

/-- **The fibre models of the tower from the single-curve model**: `φ ↦ model (fibre φ)`. -/
def fibreModels (hp : 5 ≤ p) : FibreModels p n where
  V φ := RH.WeilModel.model (fibre (ZMod p) (GaloisField p n) φ)
  geomIrred φ := by
    haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
    infer_instance
  proper φ := by
    haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
    infer_instance
  smooth φ := by
    haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
    infer_instance
  model φ := by
    haveI := fibre_isElliptic (ZMod p) (GaloisField p n) (galoisField_two_ne_zero p n hp) φ
    exact RH.WeilModel.isWeierstrassModel _

/-- **`towerSum p n = Σ_{φ ∈ U(𝔽_{pⁿ})} Tr(Frob | Sym¹⁰ H¹(model of the fibre at φ))`**, for `p ≥ 5`, `n ≥ 1`, with no
hypothesis: Weil multisets of the fibre models exist, and for every choice `A` of them, `A_φ 1 = {π_φ, π̄_φ}`,
`‖π_φ‖ = √(pⁿ)`, `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`. -/
theorem towerSum_eq_sum_sym10_H1_model (hp : 5 ≤ p) (hn : n ≠ 0) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (RH.WeilModel.model (fibre (ZMod p) (GaloisField p n) φ)) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (RH.WeilModel.model (fibre (ZMod p) (GaloisField p n) φ)) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) :=
  towerSum_eq_sum_sym10_H1 hp hn (fibreModels hp)

/-- **The same over the `𝔽_{pⁿ}`-points of the scheme `U`** (morphisms `Spec 𝔽_{pⁿ} ⟶ U` over `Spec 𝔽_p`). -/
theorem towerSum_eq_sum_sym10_H1_schemePoints (hp : 5 ≤ p) (hn : n ≠ 0) :
    (∃ A : (specPt (ZMod p) (GaloisField p n) ⟶ U (ZMod p)) → ℕ → Multiset ℂ,
        ∀ u, WeilMultisets (GaloisField p n) (RH.WeilModel.model (fibreAt (ZMod p) (GaloisField p n) u)) 1 (A u)) ∧
    ∀ A : (specPt (ZMod p) (GaloisField p n) ⟶ U (ZMod p)) → ℕ → Multiset ℂ,
      (∀ u, WeilMultisets (GaloisField p n) (RH.WeilModel.model (fibreAt (ZMod p) (GaloisField p n) u)) 1 (A u)) →
      ∃ π : (specPt (ZMod p) (GaloisField p n) ⟶ U (ZMod p)) → ℂ,
        (∀ u, A u 1 = {π u, conj (π u)} ∧ ‖π u‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ u, ∑ s ∈ range 11, π u ^ s * conj (π u) ^ (10 - s) := by
  set e := overHomEquiv (ZMod p) (GaloisField p n)
  obtain ⟨⟨B, hB⟩, h⟩ := towerSum_eq_sum_sym10_H1_model (p := p) (n := n) hp hn
  refine ⟨⟨fun u => B (e u), fun u => hB (e u)⟩, fun A hA => ?_⟩
  have hA' : ∀ φ, WeilMultisets (GaloisField p n)
      (RH.WeilModel.model (fibre (ZMod p) (GaloisField p n) φ)) 1 (A (e.symm φ)) := fun φ => by
    have := hA (e.symm φ)
    simp only [fibreAt, e, Equiv.apply_symm_apply] at this
    exact this
  obtain ⟨π, hπ, htw⟩ := h (fun φ => A (e.symm φ)) hA'
  refine ⟨fun u => π (e u), fun u => ?_, ?_⟩
  · have := hπ (e u)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · rw [htw]
    exact (finsum_comp_equiv e (f := fun φ => ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s))).symm

end RH.WeilFamily
