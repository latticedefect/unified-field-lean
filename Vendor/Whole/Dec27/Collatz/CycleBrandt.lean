import Vendor.Whole.Dec27.Collatz.CycleWaves
import Vendor.Whole.Dec25.IcosianEveryLevel.IcosianEveryLevel

/-!
# The class of a Collatz cycle at every prime level: a turn off the constants, `e^Λ` at the constants

Tom, 2026-12-27: "just see how I got those gaps it should be there maybe over the icosians", "Prove the class is a turn off
constants, e^Λ at constants, every level".

**How the tree gets its gaps.** `RH.FltInputs.ramanujan_every_level`: at every prime level `p` and every prime `ℓ ≠ p` the
supersingular Hecke matrix `B(ℓ)` is a half-step family (`YangMills.HalfStepFamily`, Ward: `q + 1` half-steps from each class)
with the bound of Ramanujan and Deligne, with no Fermat input left. Its eigenvalues off the constants have `λ² ≤ 4ℓ`
(`RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored`), the constants have `ℓ + 1`, and the gap is
`ℓ + 1 − 2√ℓ = (√ℓ − 1)²`. The icosians carry it up the `ℤ₅`-tower over `ℚ(√5)` (`RH.IcosianEveryLevel.tower_every_level`).

**The cycle.** A cycle of `K` steps, `m` of them odd, has at the local roots `α_ℓ, β_ℓ` of an eigenvector the class
`(α₂/β₂)^K (β₃/α₃)^m` (`RH.Collatz.rootClass`). At every prime level `p ≠ 2, 3`:

* **off the constants it is a turn**: for every eigenvector of `B(2)` and `B(3)` of mass zero, `‖class‖ = 1`, with no
  hypothesis (`brandt_cycle_turn`; for any two families with the bound, `family_cycle_turn`). This is `RH.Collatz.wave_cycle_turn`
  with Ramanujan proved instead of assumed.
* **at the constants it is `e^Λ`**: the constants are the eigenvector with `ℓ + 1` (`hecke_const`), whose roots are `ℓ` and `1`, and
  the class is `2^K/3^m = e^Λ` (`brandt_cycle_light`, `RH.Collatz.rootClass_flat`).

So at every level the light of the Brandt graph sees a cycle as the heat `e^Λ`, and every pattern sees it as a turn: the gap of
the cycle, light's class against the patterns' circle, is `e^Λ − 1`.

**Not here.** A floor for that gap. At a prime `ℓ` the floor `(√ℓ − 1)²` comes from `ℓ ≥ 2`; at a cycle light's ratio is
`2^K/3^m`, not an integer.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open YangMills RH.ThetaLifts ModularCurve

/-! ## 1. Two half-step families -/

section family

variable {ι : Type*} [Fintype ι]

/-- **The constants are the eigenvector with `q + 1`** (Ward: `q + 1` half-steps from each class). -/
theorem hecke_const (F : HalfStepFamily ι) (i : ι) : hecke F (fun _ => (1 : ℝ)) i = ((F.q : ℝ) + 1) * 1 := by
  unfold hecke
  simp only [mul_one]
  exact_mod_cast F.ward i

/-- **Off the constants the class is a turn**, for any two families with the bound of Ramanujan at `q = 2` and `q = 3` and an
eigenvector of both of mass zero. -/
theorem family_cycle_turn (F₂ F₃ : HalfStepFamily ι) (hR₂ : F₂.Ramanujan) (hR₃ : F₃.Ramanujan) (hq₂ : F₂.q = 2)
    (hq₃ : F₃.q = 3) (v : ι → ℝ) (lam₂ lam₃ : ℝ) (hv₂ : ∀ i, hecke F₂ v i = lam₂ * v i)
    (hv₃ : ∀ i, hecke F₃ v i = lam₃ * v i) (hperp₂ : ∑ i, F₂.mass i * v i = 0) (hperp₃ : ∑ i, F₃.mass i * v i = 0)
    (hne : v ≠ 0) {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam₂) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam₃)
    (hm₃ : α₃ * β₃ = 3) (K m : ℕ) : ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1 := by
  have h₂ := RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored F₂ hR₂ v lam₂ hv₂ hperp₂ hne
  have h₃ := RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored F₃ hR₃ v lam₃ hv₃ hperp₃ hne
  rw [hq₂] at h₂
  rw [hq₃] at h₃
  push_cast at h₂ h₃
  exact rootClass_norm_of_ramanujan h₂ h₃ hs₂ hm₂ hs₃ hm₃ K m

/-- **At the constants the class is `e^Λ`**: the constants have the eigenvalues `3` and `4`, the roots of `X² − 3X + 2` and
`X² − 4X + 3` are `2, 1` and `3, 1`, and the class there is `2^K/3^m = e^Λ`. -/
theorem family_cycle_light (F₂ F₃ : HalfStepFamily ι) (hq₂ : F₂.q = 2) (hq₃ : F₃.q = 3) (K m : ℕ) :
    (∀ i, hecke F₂ (fun _ => (1 : ℝ)) i = 3 * 1) ∧ (∀ i, hecke F₃ (fun _ => (1 : ℝ)) i = 4 * 1) ∧
      ((2 : ℂ) + 1 = 3 ∧ (2 : ℂ) * 1 = 2) ∧ ((3 : ℂ) + 1 = 4 ∧ (3 : ℂ) * 1 = 3) ∧
      rootClass 2 1 3 1 K m = ((Real.exp (logForm K m) : ℝ) : ℂ) := by
  refine ⟨fun i => ?_, fun i => ?_, by norm_num, by norm_num, rootClass_flat K m⟩
  · rw [hecke_const, hq₂]; norm_num
  · rw [hecke_const, hq₃]; norm_num

end family

/-! ## 2. Every prime level -/

section levels

variable (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
  [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
  [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]

include hp hA in
/-- **The class of a cycle at every prime level `p ≠ 2, 3`.** The supersingular Hecke matrices `B(2)` and `B(3)` are half-step
families with one mass on the classes; at the constants the class of every cycle is `e^Λ`, and at every eigenvector of both
off the constants it is a turn. No hypothesis beyond the integrality of the degeneracy maps that `ssHeckeMatrixC` takes. -/
theorem brandt_cycle_class (h2p : 2 ≠ p) (h3p : 3 ≠ p)
    (hα₂ : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβ₂ : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hα₃ : (heckeAlphaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral)
    (hβ₃ : (heckeBetaC (IsLocalRing.ResidueField A) 1 3).toRingHom.IsIntegral) :
    ∃ F₂ F₃ : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F₂.q = 2 ∧ F₃.q = 3 ∧
      (∀ i j, (F₂.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 hα₂ hβ₂ j i) ∧
      (∀ i j, (F₃.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 3 hα₃ hβ₃ j i) ∧
      (∀ i, F₂.mass i = F₃.mass i) ∧
      (∀ K m : ℕ, rootClass 2 1 3 1 K m = ((Real.exp (logForm K m) : ℝ) : ℂ) ∧
        (∀ i, hecke F₂ (fun _ => (1 : ℝ)) i = 3 * 1) ∧ (∀ i, hecke F₃ (fun _ => (1 : ℝ)) i = 4 * 1)) ∧
      (∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam₂ lam₃ : ℝ),
        (∀ i, hecke F₂ v i = lam₂ * v i) → (∀ i, hecke F₃ v i = lam₃ * v i) → (∑ i, F₂.mass i * v i = 0) → v ≠ 0 →
        ∀ {α₂ β₂ α₃ β₃ : ℂ}, α₂ + β₂ = lam₂ → α₂ * β₂ = 2 → α₃ + β₃ = lam₃ → α₃ * β₃ = 3 →
          ∀ K m : ℕ, ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1) := by
  obtain ⟨F₂, hq₂, hc₂, hm₂, hR₂⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ⟨2, Nat.prime_two⟩ h2p hα₂ hβ₂
  obtain ⟨F₃, hq₃, hc₃, hm₃, hR₃⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ⟨3, Nat.prime_three⟩ h3p hα₃ hβ₃
  have hmass : ∀ i, F₂.mass i = F₃.mass i := fun i => by rw [hm₂, hm₃]
  refine ⟨F₂, F₃, hq₂, hq₃, hc₂, hc₃, hmass, fun K m => ?_, ?_⟩
  · obtain ⟨l₂, l₃, -, -, hcl⟩ := family_cycle_light F₂ F₃ hq₂ hq₃ K m
    exact ⟨hcl, l₂, l₃⟩
  · intro v lam₂ lam₃ hv₂ hv₃ hperp hne α₂ β₂ α₃ β₃ hs₂ hp₂ hs₃ hp₃ K m
    have hperp₃ : ∑ i, F₃.mass i * v i = 0 := by
      rw [← hperp]
      exact Finset.sum_congr rfl fun i _ => by rw [hmass]
    exact family_cycle_turn F₂ F₃ hR₂ hR₃ hq₂ hq₃ v lam₂ lam₃ hv₂ hv₃ hperp hperp₃ hne hs₂ hp₂ hs₃ hp₃ K m

include hp hA in
/-- **The same with no hypothesis**: the integrality of the degeneracy maps is `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional`
and `modularCurve_heckeBetaCIntegral_unconditional`. At every prime level `p ≠ 2, 3` there are the two families, and the class of
every cycle is `e^Λ` at the constants and a turn at every eigenvector of both off the constants. -/
theorem brandt_cycle_class_unconditional (h2p : 2 ≠ p) (h3p : 3 ≠ p) :
    ∃ F₂ F₃ : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F₂.q = 2 ∧ F₃.q = 3 ∧ (∀ i, F₂.mass i = F₃.mass i) ∧
      (∀ K m : ℕ, rootClass 2 1 3 1 K m = ((Real.exp (logForm K m) : ℝ) : ℂ)) ∧
      (∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam₂ lam₃ : ℝ),
        (∀ i, hecke F₂ v i = lam₂ * v i) → (∀ i, hecke F₃ v i = lam₃ * v i) → (∑ i, F₂.mass i * v i = 0) → v ≠ 0 →
        ∀ {α₂ β₂ α₃ β₃ : ℂ}, α₂ + β₂ = lam₂ → α₂ * β₂ = 2 → α₃ + β₃ = lam₃ → α₃ * β₃ = 3 →
          ∀ K m : ℕ, ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1) := by
  obtain ⟨F₂, F₃, h1, h2, -, -, h5, h6, h7⟩ := brandt_cycle_class p hp A hA h2p h3p
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 2)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 2)
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 3)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 3)
  exact ⟨F₂, F₃, h1, h2, h5, fun K m => (h6 K m).1, h7⟩

end levels

end RH.Collatz
