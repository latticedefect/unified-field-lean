import Vendor.Whole.Jan01.GLnSelberg.Statement

/-!
# Selberg's ¼ for every classical Maass cusp form of every level and character, on constantterm/gln

Tom, 2027-01-01: "Do Selberg's ¼"; "I thought you had the answer in GLn".

**`selberg_quarter`**: on gln's `SelbergClassical` (`Statement.lean`, from their `SelbergBoundClassicalForms`), every nonzero
Maass cusp form of weight `0` on `Γ₀(N)` with character `χ`, for every `N ≥ 1` (the tree's `RH.GLnWaves.IsMaassForm`, gln's
`Classical2.IsMaassForm`: smooth, `−y²Δf = μ f`, modular, of moderate growth, with vanishing constant terms at every cusp), has
Laplace eigenvalue `μ` real and `μ ≥ ¼`. The discrete-series alternative of `Hyperbolic.real` needs `2 ≤ l ≤ |k| = 0`, so it does
not occur. So no such form has `λ < ¼`: the spectrum of the Laplacian on the cusp forms of `Γ₀(N)\ℍ` lies in `[¼, ∞)`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois.Congruence

/-- **Selberg's ¼ at every level**, on constantterm/gln. -/
theorem selberg_quarter (H : SelbergClassical) {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) (μ : ℂ)
    (f : UpperHalfPlane → ℂ) (hf : RH.GLnWaves.IsMaassForm χ μ f) (hne : f ≠ 0) : μ.im = 0 ∧ 1 / 4 ≤ μ.re := by
  obtain ⟨hR, hQ⟩ := H
  have h0 : IsMaassForm 0 χ μ f := ((hQ N hN).zero χ μ f).2 hf
  obtain ⟨hF, hfam⟩ := (hQ N hN).forms 0 χ μ f
  have hform := hF.1 h0
  have hfam0 : family f ≠ 0 := fun h => hne (hfam.1 h)
  obtain ⟨𝔞, h𝔞⟩ : ∃ 𝔞, family f 𝔞 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hfam0 (funext hc)
  let w : RealPlace ℚ := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rcases hR _ _ _ w (hform.maass 𝔞) h𝔞 with h | ⟨l, h2, hl, -, -⟩
  · exact h
  · simp at hl; omega

end RH.GLnGalois.Congruence

#print axioms RH.GLnGalois.Congruence.selberg_quarter
