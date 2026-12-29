import Vendor.Whole.Dec28.HurwitzWeil.HurwitzWeil

/-!
# The Weil multisets and the level-2 Satake roots as imaginary potentials

`eq_mul_exp_of_norm_eq`, `weil_potentials`, `forms_roots_potential`, moved unchanged from `PotentialJoin.lean`
(2026-12-28), which imports this file. They need only `WeilRoots` and `HurwitzWeil`; `PotentialJoin.lean`'s other imports
(through `PhaseJoin`) reach grh-compact's root `reprMap`, which the AxiomWeil port declares too. Here the two theorems that
take the Weil conjectures as `hW` can be discharged next to the port (`Vendor/Whole/Dec28/WeilDischarge`).
-/

set_option autoImplicit false

noncomputable section

open Complex
open RH.GLnPolarized.WeilRoots (WeilBody weil_roots InCohomology roots_of_inCohomology)
open RH.EichlerHurwitz RH.EichlerLink CongruenceSubgroup UpperHalfPlane ModularFormClass

namespace RH.PotentialJoin

/-- A complex number of size `r` is `r` times a phase. -/
theorem eq_mul_exp_of_norm_eq {x : ℂ} {r : ℝ} (h : ‖x‖ = r) : ∃ θ : ℝ, x = (r : ℂ) * exp (θ * Complex.I) :=
  ⟨x.arg, by rw [← h]; exact (norm_mul_exp_arg_mul_I x).symm⟩

/-- **The Weil multisets have imaginary potentials**: every root of every `A i` of every smooth proper geometrically
irreducible `X` over a field with `q` elements is `q^{i/2} e^{iθ}`. -/
theorem weil_potentials (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (F : Type) [Finite F] [Field F] (X : CategoryTheory.Over (AlgebraicGeometry.Spec (.of F)))
    [AlgebraicGeometry.GeometricallyIrreducible X.hom] [AlgebraicGeometry.IsProper X.hom]
    (d : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilBody F X d A ∧ ∀ i ≤ 2 * d, ∀ x ∈ A i,
      ∃ θ : ℝ, x = (((Nat.card F : ℝ) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * exp (θ * Complex.I) := by
  obtain ⟨A, hA, h⟩ := weil_roots hW F X d
  refine ⟨A, hA, fun i hi x hx => eq_mul_exp_of_norm_eq ?_⟩
  simpa using (h i hi).1 x hx (RingHom.id ℂ)

/-- **The level-2 forms' Satake roots are imaginary potentials**: given the Weil conjectures and the occurrence, at every odd
prime `p` each normalized Hecke eigenform of weight `n + 2` on `Γ₀(2)` has Satake roots `p^{(n+1)/2} e^{iθ}`,
`p^{(n+1)/2} e^{iφ}`. -/
theorem forms_roots_potential (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (hC : RH.HurwitzWeil.FormsInCohomology) (n : ℕ) (hn : 1 ≤ n)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : IsNormalizedEigenformWt (n + 2) 2 g)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ α β : ℂ, α + β = (qExpansion 1 g).coeff p ∧ α * β = (p : ℂ) ^ (n + 1) ∧
      ∃ θ φ : ℝ, α = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * exp (θ * Complex.I) ∧
        β = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * exp (φ * Complex.I) := by
  obtain ⟨α, β, hs, hm, hcoh⟩ := hC n hn g hg p hp hp2
  obtain ⟨hpure, -⟩ := roots_of_inCohomology hW hcoh
  obtain ⟨θ, hθ⟩ := eq_mul_exp_of_norm_eq (by simpa using hpure α (by simp) (RingHom.id ℂ))
  obtain ⟨φ, hφ⟩ := eq_mul_exp_of_norm_eq (by simpa using hpure β (by simp) (RingHom.id ℂ))
  exact ⟨α, β, hs, hm, θ, φ, hθ, hφ⟩

end RH.PotentialJoin
