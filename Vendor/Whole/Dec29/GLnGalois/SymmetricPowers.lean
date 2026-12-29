import Vendor.Whole.Dec29.GLnGalois.Delta
import Vendor.Whole.Dec29.GLnWaves.Eigenform

/-!
# The symmetric powers of every form of squarefree level, from constantterm/gln

Tom, 2026-12-29: "okay lets mine it then".

On `EigenformRepresentation` (`Statement.lean`, a hypothesis here), for a classical eigenform of squarefree level `N` with trivial character,
holomorphic or Maass, and every `m ≥ 1`, the completed `L`-function of its `m`-th symmetric power is entire and every zero is on `Re s = ½`
(`symmetricPower_zeros`). It covers every wave of the billiard (`wave_symmetricPower_zeros`) and `Δ` (`delta_symmetricPower_zeros`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open GeneralLinearForms.MainStatements₂
open RH.GLnWaves (Kind IsEigenform Complete roots)
open scoped UpperHalfPlane

/-- **The Riemann hypothesis for every symmetric power of a form of squarefree level**, on constantterm/gln's theorem: there is a newform of
level `M ∣ N` with the form's eigenvalues at the primes `p ∤ N`, and for every `m ≥ 1` an entire `Λ` with the Euler product of the `m`-th
symmetric power, its functional equation, and every zero on `Re s = ½`. -/
theorem symmetricPower_zeros (hR : EigenformRepresentation) {κ : Kind} {N : ℕ} (hN : Squarefree N) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : IsEigenform κ (1 : DirichletCharacter ℂ N) f a) :
    ∃ (M : ℕ) (b : ℕ → ℂ) (e : ℕ), M ∣ N ∧ (∀ p : ℕ, p.Prime → ¬p ∣ N → a p = b p) ∧ ∀ m ≥ 1, ∃ (Λ : ℂ → ℂ) (ε : ℂ),
      (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ M) b p)) (κ.shifts e m) (M ^ m) ε Λ := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hR _ _ _ _ _ h
  obtain ⟨hM, hc⟩ := hS.character
  have : NeZero N := ⟨hN.ne_zero⟩
  have hψ : ψ = 1 := DirichletCharacter.changeLevel_injective hM (hc.trans (map_one (DirichletCharacter.changeLevel hM)).symm)
  subst hψ
  refine ⟨M, b, e, hM, hS.eigenvalues, fun m hm => ?_⟩
  obtain ⟨Λ, hz, hΛ⟩ := hS.symmetricPowers (hN.squarefree_of_dvd hM) rfl m hm
  exact ⟨Λ, _, hz, hΛ⟩

/-- At level one the newform is the form's own system of eigenvalues. -/
theorem symmetricPower_zeros_one (hR : EigenformRepresentation) {κ : Kind} {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : IsEigenform κ (1 : DirichletCharacter ℂ 1) f a) :
    ∃ (b : ℕ → ℂ) (e : ℕ), (∀ p : ℕ, p.Prime → b p = a p) ∧ ∀ m ≥ 1, ∃ (Λ : ℂ → ℂ) (ε : ℂ), (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ 1) b p)) (κ.shifts e m) 1 ε Λ := by
  obtain ⟨M, b, e, hM, hb, hL⟩ := symmetricPower_zeros hR squarefree_one h
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  exact ⟨b, e, fun p hp => (hb p hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)).symm, fun m hm => by simpa using hL m hm⟩

/-- **Every symmetric power of every wave of the billiard** has an entire completed `L`-function with every zero on `Re s = ½`, on
constantterm/gln's theorem. -/
theorem wave_symmetricPower_zeros (hR : EigenformRepresentation) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : RH.BilliardBound.HeckeWave ψ s lam) :
    ∃ (b : ℕ → ℂ) (e : ℕ), (∀ p : ℕ, p.Prime → b p = RH.GLnWaves.unit lam p) ∧ ∀ m ≥ 1, ∃ (Λ : ℂ → ℂ) (ε : ℂ),
      (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ 1) b p)) ((Kind.maass s.im).shifts e m) 1 ε Λ :=
  symmetricPower_zeros_one hR (RH.GLnWaves.isEigenform h)

/-- **Every symmetric power of `Δ`**, the same. -/
theorem delta_symmetricPower_zeros (hR : EigenformRepresentation) :
    ∃ (b : ℕ → ℂ) (e : ℕ), (∀ p : ℕ, p.Prime → b p = aDelta p) ∧ ∀ m ≥ 1, ∃ (Λ : ℂ → ℂ) (ε : ℂ),
      (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ 1) b p)) ((Kind.hol 11).shifts e m) 1 ε Λ :=
  symmetricPower_zeros_one hR isEigenform_delta

end RH.GLnGalois
