import Vendor.Whole.Dec24.WittRoots.Genus16
import Vendor.Dec12.GluedGenus

/-!
# Siegel's mass formula for the actual lattices of rank 16

With Witt's classification over `ℝ` (`RH.WittSixteen.wittRank16_real`), the two classes apart (`notIsoR`) and the two
automorphism orders (`autE8E8`, `autD16`), the sum of `1/|Aut L|` over the isometry classes of even unimodular lattices of
`ℝ¹⁶` is Siegel's mass `|B₈|/16 · ∏_{j=1}^{7} |B_{2j}|/(4j) = 691/277667181515243520000` (`RH.GluedGenus.siegelMass`,
`siegelMass_sixteen_vendored`), with no analytic theory: the mass formula at rank 16 is a theorem about the lattices
(Tom: "what else?"). Its `691` is the numerator of `B₁₂ = −691/2730`, the `691` of Ramanujan's congruence
`τ(n) ≡ σ₁₁(n) (mod 691)` (`RH.RamanujanBlock.ramanujan_691`).
-/

set_option autoImplicit false

namespace RH.WittRoots

/-- **The mass of the two models is Siegel's mass.** -/
theorem mass_models : 1 / (autCard e8e8R : ℚ) + 1 / (autCard d16R : ℚ) = RH.GluedGenus.siegelMass 16 := by
  rw [autE8E8, autD16, RH.GluedGenus.siegelMass_sixteen_vendored]
  simp [Nat.factorial]
  norm_num

/-- **Siegel's mass formula for the actual lattices of `ℝ¹⁶`**: for any two even unimodular lattices `L₀`, `L₁` of `ℝ¹⁶`
that are not isometric (one from each class: by Witt every even unimodular lattice is isometric to one of them),
`1/|Aut L₀| + 1/|Aut L₁| = |B₈|/16 · ∏_{j=1}^{7} |B_{2j}|/(4j)`. -/
theorem mass_formula_rank16 {L₀ L₁ : AddSubgroup (Fin 16 → ℝ)} (h₀ : EvenUnimodR L₀) (h₁ : EvenUnimodR L₁)
    (hne : ¬ IsometricR L₀ L₁) :
    1 / (autCard L₀ : ℚ) + 1 / (autCard L₁ : ℚ) = RH.GluedGenus.siegelMass 16 := by
  rcases RH.WittSixteen.wittRank16_real L₀ h₀ with hE₀ | hD₀ <;>
    rcases RH.WittSixteen.wittRank16_real L₁ h₁ with hE₁ | hD₁
  · exact absurd (hE₀.trans hE₁.symm) hne
  · rw [autCard_eq_of_isometricD hE₀, autCard_eq_of_isometricD hD₁]
    exact mass_models
  · rw [autCard_eq_of_isometricD hD₀, autCard_eq_of_isometricD hE₁, add_comm]
    exact mass_models
  · exact absurd (hD₀.trans hD₁.symm) hne

/-- The mass is `691/277667181515243520000`. -/
theorem mass_formula_rank16_value {L₀ L₁ : AddSubgroup (Fin 16 → ℝ)} (h₀ : EvenUnimodR L₀) (h₁ : EvenUnimodR L₁)
    (hne : ¬ IsometricR L₀ L₁) :
    1 / (autCard L₀ : ℚ) + 1 / (autCard L₁ : ℚ) = 691 / 277667181515243520000 := by
  rw [mass_formula_rank16 h₀ h₁ hne, RH.GluedGenus.siegelMass_sixteen_vendored]

/-- **Every isometry class is counted once**: every even unimodular lattice of `ℝ¹⁶` is isometric to exactly one of two
non-isometric even unimodular lattices. -/
theorem exactly_one_class {L₀ L₁ L : AddSubgroup (Fin 16 → ℝ)} (h₀ : EvenUnimodR L₀) (h₁ : EvenUnimodR L₁)
    (hne : ¬ IsometricR L₀ L₁) (hL : EvenUnimodR L) :
    (IsometricR L L₀ ∧ ¬ IsometricR L L₁) ∨ (IsometricR L L₁ ∧ ¬ IsometricR L L₀) := by
  have key : ∀ M, EvenUnimodR M → IsometricR M e8e8R ∨ IsometricR M d16R := RH.WittSixteen.wittRank16_real
  rcases key L₀ h₀ with a | a <;> rcases key L₁ h₁ with b | b <;> rcases key L hL with c | c
  · exact absurd (a.trans b.symm) hne
  · exact absurd (a.trans b.symm) hne
  · exact Or.inl ⟨c.trans a.symm, fun h => not_isometric_d16R (b.symm.trans (h.symm.trans c))⟩
  · exact Or.inr ⟨c.trans b.symm, fun h => notIsoR (a.symm.trans (h.symm.trans c))⟩
  · exact Or.inr ⟨c.trans b.symm, fun h => not_isometric_d16R (a.symm.trans (h.symm.trans c))⟩
  · exact Or.inl ⟨c.trans a.symm, fun h => notIsoR (b.symm.trans (h.symm.trans c))⟩
  · exact absurd (a.trans b.symm) hne
  · exact absurd (a.trans b.symm) hne

end RH.WittRoots

#print axioms RH.WittRoots.mass_models
#print axioms RH.WittRoots.mass_formula_rank16
#print axioms RH.WittRoots.mass_formula_rank16_value
#print axioms RH.WittRoots.exactly_one_class
