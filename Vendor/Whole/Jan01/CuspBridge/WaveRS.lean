import Vendor.Whole.Jan01.CuspBridge.SatJoin
import Vendor.Whole.Jan01.CuspBridge.SatakeUnique
import Vendor.Whole.Jan01.CuspBridge.Irred
import Vendor.Whole.Jan01.OpenAILanglands.GrandRH

/-!
# Cusp bridge, part B6 (core): OpenAI's Rankin–Selberg zeros read off at a wave's own Satake parameters

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B6.

OpenAI's `GrandRiemannHypothesisStatement` (`OpenAILanglands/GrandRH.lean`) gives, for the cusps of its atlases, its own finite
set `S` and Satake parameters `α` (`SatakeAway`), and `IncompleteRH` for `α ⊗ β`. Here:

* `incompleteRH_congr`: `IncompleteRH S α` depends on `α` only off `S`.
* `satakeAway_eq`: if a cusp has `SatakeAway π S α` and `SatakeMatch π v (a v)` at every `v`, then `α v = a v` off `S`
  (`SatakeUnique.satakeMatch_unique`, on `Cusp.unitary`, `Cusp.irred`).
* `pair_of_satake`: for two cusps of OpenAI's atlases with known Satake parameters `a`, `b` at every finite place, there is a
  finite `S` with `IncompleteRH S (a ⊗ b)`.
* `wave_pair` (main): the same with `hcusp` discharged by `Irred.globalRep_cusp_of`, so on OpenAI's grand Riemann
  hypothesis and gln's two named statements alone.
* `wave_pair_of_cusp`: for two waves of the billiard, whose gln cusps give cusps of every sound atlas (the input `hcusp`, proved
  for `n ≥ 2` in `Irred.lean`), the incomplete Rankin–Selberg `L`-function `L^S(s, ψ₁ × ψ₂)` with the waves' own phases
  `e^{±iθ_p}` has its zeros in `Re s > 0` on `Re s = ½`, and its poles in `Re s > 0` simple on `Re s = 1`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspBridge.WaveRS

open NumberField IsDedekindDomain
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂

/-- `IncompleteRH S α` sees `α` only off `S`. -/
theorem incompleteRH_congr {F : Type} [Field F] [NumberField F] {S : Finset (OAI.NumberTheory.Langlands.FinPlace F)}
    {α α' : OAI.NumberTheory.Langlands.FinPlace F → Multiset ℂ} (h : ∀ v ∉ S, α v = α' v) (hα : IncompleteRH S α) : IncompleteRH S α' := by
  obtain ⟨L, k, h1, h2, h3, h4⟩ := hα
  refine ⟨L, k, fun s hs => ?_, h2, h3, h4⟩
  obtain ⟨hD, hL, hP⟩ := h1 s hs
  refine ⟨fun v hv => by simpa only [h v hv] using hD v hv, hL, ?_⟩
  convert hP using 3 with v
  simp only [h v.val v.property]

/-- Off `S`, OpenAI's Satake parameters of a cusp are any Satake parameters it has. -/
theorem satakeAway_eq {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) {π : Global C n} (hπ : A.Cusp π) {S : Finset (OAI.NumberTheory.Langlands.FinPlace F)} {α a : OAI.NumberTheory.Langlands.FinPlace F → Multiset ℂ}
    (hα : A.SatakeAway π S α) (ha : ∀ v, A.SatakeMatch π v (a v)) : ∀ v ∉ S, α v = a v := fun v hv =>
  SatakeUnique.satakeMatch_unique A hA π hπ.unitary hπ.irred v (hα v hv) (ha v)

/-- **OpenAI's Rankin–Selberg zeros at given Satake parameters**: two cusps of the atlases of
`GrandRiemannHypothesisStatement` with Satake parameters `a`, `b` at every finite place. -/
theorem pair_of_satake {F : Type} [Field F] [NumberField F] {C : Completions F} (A : ∀ n, Atlas C n)
    (h1 : ∀ n, n ≠ 0 → (A n).Sound ∧ ∃ π, (A n).Cusp π)
    (h2 : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ π τ, (A n).Cusp π → (A m).Cusp τ →
        ∃ S α β, (A n).SatakeAway π S α ∧ (A m).SatakeAway τ S β)
    (h4 : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ π τ S α β, (A n).Cusp π → (A m).Cusp τ →
        (A n).SatakeAway π S α → (A m).SatakeAway τ S β →
        IncompleteRH S (fun v => (α v).bind fun a => (β v).map fun b => a * b))
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {π τ} (hπ : (A n).Cusp π) (hτ : (A m).Cusp τ)
    {a b : OAI.NumberTheory.Langlands.FinPlace F → Multiset ℂ} (ha : ∀ v, (A n).SatakeMatch π v (a v)) (hb : ∀ v, (A m).SatakeMatch τ v (b v)) :
    ∃ S : Finset (OAI.NumberTheory.Langlands.FinPlace F), IncompleteRH S (fun v => (a v).bind fun x => (b v).map fun y => x * y) := by
  obtain ⟨S, α, β, hα, hβ⟩ := h2 n m hn hm π τ hπ hτ
  refine ⟨S, incompleteRH_congr (fun v hv => ?_) (h4 n m hn hm π τ S α β hπ hτ hα hβ)⟩
  rw [satakeAway_eq (A n) (h1 n hn).1 hπ hα ha v hv, satakeAway_eq (A m) (h1 m hm).1 hτ hβ hb v hv]

open RH.GLnGalois RH.BilliardBound RH.PrimeLayer in
/-- **Rankin–Selberg for two waves, given that gln's cusps are OpenAI cusps.** On OpenAI's grand Riemann hypothesis and
constantterm/gln's two named statements: for two waves of the billiard there is a finite set `S` of primes such that
`L^S(s, ψ₁ × ψ₂)`, with the waves' own phases, satisfies `IncompleteRH`. The input `hcusp` is `Irred.lean`'s theorem. -/
theorem wave_pair_of_cusp (H : RH.OpenAILanglands.GrandRiemannHypothesisStatement)
    (hR : EigenformRepresentationVector) (hT : RepresentationRamanujan)
    (hcusp : ∀ (σ : CuspidalRep ℚ), 2 ≤ σ.n → ∀ (C : Completions ℚ) (A : Atlas C σ.n) (hA : A.Sound),
      A.Cusp (globalRep σ A hA))
    {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}
    (h₁ : RH.BilliardBound.HeckeWave ψ₁ s₁ lam₁) (h₂ : RH.BilliardBound.HeckeWave ψ₂ s₂ lam₂) :
    ∃ S : Finset (OAI.NumberTheory.Langlands.FinPlace ℚ),
      IncompleteRH S (fun v => (wavePhases lam₁ v).bind fun x => (wavePhases lam₂ v).map fun y => x * y) := by
  obtain ⟨C, A, h1, h2, -, h4⟩ := H ℚ
  obtain ⟨σ₁, hn₁, -, hs₁⟩ := SatJoin.wave_satakeMatch hR hT h₁
  obtain ⟨σ₂, hn₂, -, hs₂⟩ := SatJoin.wave_satakeMatch hR hT h₂
  have hne₁ : σ₁.n ≠ 0 := by omega
  have hne₂ : σ₂.n ≠ 0 := by omega
  have hA₁ := (h1 σ₁.n hne₁).1
  have hA₂ := (h1 σ₂.n hne₂).1
  exact pair_of_satake A h1 h2 h4 hne₁ hne₂ (hcusp σ₁ (by omega) C (A σ₁.n) hA₁) (hcusp σ₂ (by omega) C (A σ₂.n) hA₂)
    (fun v => hs₁ C (A σ₁.n) hA₁ v) (fun v => hs₂ C (A σ₂.n) hA₂ v)

open RH.GLnGalois RH.BilliardBound RH.PrimeLayer in
/-- **The Rankin–Selberg Riemann hypothesis for any two waves of the billiard**, on OpenAI's grand Riemann hypothesis and
constantterm/gln's two named statements, with nothing else assumed: there is a finite set `S` of primes such that
`L^S(s, ψ₁ × ψ₂) = ∏_{p ∉ S} ∏_{±,±} (1 − e^{i(±θ_p(ψ₁) ± θ_p(ψ₂))} p^{−s})⁻¹` has its zeros in `Re s > 0` on `Re s = ½`
and its poles in `Re s > 0` simple on `Re s = 1`. gln's cusps are OpenAI cusps by `Irred.globalRep_cusp_of`. -/
theorem wave_pair (H : RH.OpenAILanglands.GrandRiemannHypothesisStatement)
    (hR : EigenformRepresentationVector) (hT : RepresentationRamanujan)
    {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}
    (h₁ : RH.BilliardBound.HeckeWave ψ₁ s₁ lam₁) (h₂ : RH.BilliardBound.HeckeWave ψ₂ s₂ lam₂) :
    ∃ S : Finset (OAI.NumberTheory.Langlands.FinPlace ℚ),
      IncompleteRH S (fun v => (wavePhases lam₁ v).bind fun x => (wavePhases lam₂ v).map fun y => x * y) :=
  wave_pair_of_cusp H hR hT (fun σ hn C A hA => Irred.globalRep_cusp_of σ hn C A hA) h₁ h₂

end RH.CuspBridge.WaveRS

#print axioms RH.CuspBridge.WaveRS.incompleteRH_congr
#print axioms RH.CuspBridge.WaveRS.satakeAway_eq
#print axioms RH.CuspBridge.WaveRS.pair_of_satake
#print axioms RH.CuspBridge.WaveRS.wave_pair_of_cusp
#print axioms RH.CuspBridge.WaveRS.wave_pair
