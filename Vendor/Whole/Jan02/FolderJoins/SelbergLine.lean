import Vendor.Whole.Jan01.GLnSelberg.Quarter
import Vendor.Nov01.PathsCasimir

/-!
# Selberg's ¼ is the line `Re s = ½` at the infinite place, at every level

Tom, 2027-01-02: "compare folders and lean and see where there are missing joins".

**What the tree had, not joined.** `RH.GLnGalois.Congruence.selberg_quarter` (join 909): on constantterm/gln's `SelbergClassical`, every Maass
cusp form on `Γ₀(N)`, every level and character, has a real eigenvalue `μ ≥ ¼`. No file used it. `RH.Paths.Casimir.casimir_floor_iff`
(1 November): `s(1 − s)` is real and at least `¼` exactly when `Re s = ½`, which was written for the zeros of `ζ`.

* **`maass_on_line`**: a Maass cusp form of any level with eigenvalue `s(1 − s)` has `Re s = ½`.
* **`energy_real`**: its eigenvalue is `¼ + γ²` with `γ ≥ 0` real. On the tree's table `energy² = Δ − ¼` (`RH.GravityLaw.Root.generator_sq`),
  so `γ` is the energy of the wave, and no cover `Γ₀(N)` has a wave of imaginary energy.
* **`no_growing_wave`**: a solution `e^{aτ} f` of the Wheeler–DeWitt equation `(∂_τ² + Δ − ¼) Φ = 0` of `RH.GravityLaw` has `Re a = 0`.

**Triviality check.** The content is Selberg's bound, which is gln's; the rest is the algebra of `s(1 − s)`. New is that the two are one
statement here. **Not here.** An operator `energy` on `L²` of a cover: `generator_sq` is for the table itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FolderJoins

open RH.Thesis.GraphCasimir (casimir)

/-- **Every Maass cusp form of every level is on the line `Re s = ½`.** -/
theorem maass_on_line (H : RH.GLnGalois.Congruence.SelbergClassical) {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) {s : ℂ}
    {f : UpperHalfPlane → ℂ} (hf : RH.GLnWaves.IsMaassForm χ (casimir s) f) (hne : f ≠ 0) : s.re = 1 / 2 :=
  (RH.Paths.Casimir.casimir_floor_iff s).1 (RH.GLnGalois.Congruence.selberg_quarter H hN χ _ f hf hne)

/-- **The energy of every wave of every level is real**: `μ = ¼ + γ²`, `γ ≥ 0`. -/
theorem energy_real (H : RH.GLnGalois.Congruence.SelbergClassical) {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) {μ : ℂ}
    {f : UpperHalfPlane → ℂ} (hf : RH.GLnWaves.IsMaassForm χ μ f) (hne : f ≠ 0) :
    ∃ γ : ℝ, 0 ≤ γ ∧ μ = 1 / 4 + (γ : ℂ) ^ 2 := by
  obtain ⟨him, hre⟩ := RH.GLnGalois.Congruence.selberg_quarter H hN χ μ f hf hne
  refine ⟨√(μ.re - 1 / 4), Real.sqrt_nonneg _, ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  apply Complex.ext
  · simp
  · simp [him]

/-- **No wave of any level grows or dies in the time `τ`**: if `e^{aτ} f` solves `(∂_τ² + Δ − ¼) Φ = 0`, that is `a² + μ − ¼ = 0`,
then `a` is imaginary. -/
theorem no_growing_wave (H : RH.GLnGalois.Congruence.SelbergClassical) {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) {μ a : ℂ}
    {f : UpperHalfPlane → ℂ} (hf : RH.GLnWaves.IsMaassForm χ μ f) (hne : f ≠ 0) (ha : a ^ 2 + μ - 1 / 4 = 0) : a.re = 0 := by
  obtain ⟨γ, -, rfl⟩ := energy_real H hN χ hf hne
  have h : a ^ 2 + (γ : ℂ) ^ 2 = 0 := by linear_combination ha
  have h1 : (a - γ * Complex.I) * (a + γ * Complex.I) = 0 := by linear_combination h - (γ : ℂ) ^ 2 * Complex.I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2]; simp
  · rw [eq_neg_of_add_eq_zero_left h2]; simp

end RH.FolderJoins

#print axioms RH.FolderJoins.maass_on_line
#print axioms RH.FolderJoins.energy_real
#print axioms RH.FolderJoins.no_growing_wave
