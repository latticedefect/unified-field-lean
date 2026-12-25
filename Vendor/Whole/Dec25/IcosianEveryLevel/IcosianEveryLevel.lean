import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Nov21.IcosianTower.IcosianTower
import Vendor.Whole.Nov21.ThetaLifts.ThetaLifts

/-!
# The icosian rung and the icosian tower at every prime level

Tom, 2026-12-25: "what else are you missing". A scan for one object defined under two names found that ym_gap's half-step on
the classes (`YangMills.IcosianBaseChange.step`, `.lake/ym_gap/YMGap/IcosianBaseChange.lean`) is, letter for letter, the
Hecke operator of the theta lifts, `RH.ThetaLifts.hecke`. ym_gap's file assumes `WeilEveryLevel`, the bound of Ramanujan and
Deligne at every prime level, and says it is open there; the shtuka side has that bound as
`RH.FltInputs.ramanujan_every_level`, with no Fermat input left. This module joins them.

* `hecke_eq_step`: the two operators are one expression.
* `normCoeff_hecke`, `mass_hecke`: the operator is symmetric for the masses and keeps the observables of mass zero.
* **`rung_two`** (ym_gap's proof, on `hecke`): for a family with the bound, `‖(B² − 2q) u‖² ≤ (2q)² ‖u‖²` on mass zero.
* **`icosian_every_level`**: this for the supersingular Hecke matrix `B(ℓ)` at every prime level `p` and every prime `ℓ ≠ p`.
  At `ℓ = 2` the operator is `B² − 4`, the base change to the icosians' field `ℚ(√5)`, where 2 is inert, and the bound is
  `2√4` (`icosian_two_every_level`).
* **`tower_every_level`**: at every odd prime level, every eigenvalue of `B(2)` off the constants stays inside the bound at
  every layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)` (`RH.IcosianTower.towerRung`).

What is new and what is not. For one eigenvalue the step `λ² ≤ 4q ⟹ (λ² − 2q)² ≤ 4q²` is one line, and the eigenvalue bound at
every level was already here (`RH.FltInputs.ExponentEveryLevel.rung_every_level`). New are the operator inequality, for every
observable of mass zero and not only eigenvectors, and the tower at every level and layer with no hypothesis. ym_gap's
`WeilEveryLevel` itself speaks of every finite set of `j`-invariants closed under 2-isogeny; that such a set is the
supersingular one is not proved here, and the theorems below are about the supersingular places.
-/

set_option autoImplicit false

namespace RH.IcosianEveryLevel

open YangMills RH.ThetaLifts RH.IcosianTower ModularCurve

section family

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The theta lifts' Hecke operator is ym_gap's half-step**, `(B u)_i = Σ_j count i j · u_j`: the right side is the body of
`YangMills.IcosianBaseChange.step`. -/
theorem hecke_eq_step : hecke F = fun (u : ι → ℝ) i => ∑ j, (F.count i j : ℝ) * u j := rfl

/-- `B` is symmetric for the masses (Eichler's balance). -/
theorem normCoeff_hecke (u v : ι → ℝ) : normCoeff F (hecke F u) v = normCoeff F u (hecke F v) := by
  simp only [normCoeff, hecke, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := F.balance i j
  linear_combination (u j * v i) * h

/-- `B` keeps the observables of mass zero: `Σ m_i (B u)_i = (q + 1) Σ m_i u_i`. -/
theorem mass_hecke (u : ι → ℝ) : ∑ i, F.mass i * hecke F u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
  have h := normCoeff_hecke F u (fun _ => 1)
  simp only [normCoeff, hecke, mul_one] at h
  simp only [hecke]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (∑ j, (F.count i j : ℝ)) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  rw [hw]; ring

/-- **The second rung of a family with the bound.** On the observables of mass zero,
`Σ m_i ((B² u)_i − 2q u_i)² ≤ 4q² Σ m_i u_i²`: the operator `B² − 2q` is inside the bound at norm `q²`. Expanding the square,
the cross term is `−4q ‖B u‖²` by symmetry, and the bound applied to `B u` pays for it. -/
theorem rung_two (hR : F.Ramanujan) (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * (hecke F (hecke F u) i - 2 * F.q * u i) ^ 2 ≤ 4 * (F.q : ℝ) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
  set w := hecke F u with hwdef
  have hw : ∑ i, F.mass i * w i = 0 := by rw [hwdef, mass_hecke, hu, mul_zero]
  have h1 : ∑ i, F.mass i * hecke F w i ^ 2 ≤ 4 * (F.q : ℝ) * ∑ i, F.mass i * w i ^ 2 := hR w hw
  have h2 : normCoeff F (hecke F w) u = ∑ i, F.mass i * w i ^ 2 := by
    rw [normCoeff_hecke, ← hwdef]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ∑ i, F.mass i * (hecke F w i - 2 * F.q * u i) ^ 2 =
      ∑ i, F.mass i * hecke F w i ^ 2 - 4 * F.q * normCoeff F (hecke F w) u +
        4 * (F.q : ℝ) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    simp only [normCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h2]
  linarith

/-- **The bound up the tower, for a family at 2.** Every eigenvalue of `B` off the constants stays inside the bound at every
layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)`. -/
theorem tower_of_family (hR : F.Ramanujan) (hq : F.q = 2) (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, hecke F v i = lam * v i)
    (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) : towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) := by
  have h := RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored F hR v lam hv hperp hne
  rw [hq] at h
  exact towerRung_sq_le lam (by push_cast at h; linarith) n

end family

section levels

variable (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
  [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
  [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]

include hp hA

/-- **The second rung at every prime level and every Hecke prime.** For primes `ℓ ≠ p`, on the supersingular places of level 1
mod `p`, with `B` the transposed supersingular Hecke matrix at `ℓ` and the masses `1 / w`: on the observables of mass zero,
`‖(B² − 2ℓ) u‖² ≤ (2ℓ)² ‖u‖²`. No hypothesis beyond the setting: the bound is `RH.FltInputs.ramanujan_every_level`. -/
theorem icosian_every_level (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ u, (∑ i, F.mass i * u i = 0) →
        ∑ i, F.mass i * (hecke F (hecke F u) i - 2 * (ℓ : ℕ) * u i) ^ 2 ≤
          4 * ((ℓ : ℕ) : ℝ) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  exact ⟨F, hq, hc, hm, fun u hu => by simpa [hq] using rung_two F hR u hu⟩

/-- **The icosian rung at every odd prime level**, ym_gap's `icosian_rung_of_weil` on the supersingular places, with no bound
assumed: `‖(B² − 4) u‖² ≤ 16 ‖u‖²` on mass zero, the base change of `B(2)` to `ℚ(√5)` inside `2√4`. -/
theorem icosian_two_every_level (h2p : 2 ≠ p)
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = 2 ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 hαc hβc j i) ∧
      ∀ u, (∑ i, F.mass i * u i = 0) →
        ∑ i, F.mass i * (hecke F (hecke F u) i - 4 * u i) ^ 2 ≤ 16 * ∑ i, F.mass i * u i ^ 2 := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ⟨2, Nat.prime_two⟩ h2p hαc hβc
  refine ⟨F, hq, hc, fun u hu => ?_⟩
  have h := rung_two F hR u hu
  rw [hq] at h
  norm_num at h ⊢
  exact h

/-- **Every level, every layer.** At every odd prime level `p`, every eigenvalue `λ` of the supersingular Hecke matrix `B(2)`
off the constants satisfies `(towerRung λ n)² ≤ 4 · 2^{2·5ⁿ}` at every layer `n` of the cyclotomic `ℤ₅`-tower over `ℚ(√5)`: the
bound of Ramanujan and Deligne at the inert prime above 2, of norm `2^{2·5ⁿ}`. It is ym_gap's `tower_of_weil` on the
supersingular places, with no bound assumed. -/
theorem tower_every_level (h2p : 2 ≠ p)
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = 2 ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 hαc hβc j i) ∧
      ∀ (v : _ → ℝ) (lam : ℝ), (∀ i, hecke F v i = lam * v i) → (∑ i, F.mass i * v i = 0) → v ≠ 0 →
        ∀ n : ℕ, towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ⟨2, Nat.prime_two⟩ h2p hαc hβc
  exact ⟨F, hq, hc, fun v lam hv hperp hne n => tower_of_family F hR hq v lam hv hperp hne n⟩

end levels

end RH.IcosianEveryLevel

#print axioms RH.IcosianEveryLevel.rung_two
#print axioms RH.IcosianEveryLevel.icosian_every_level
#print axioms RH.IcosianEveryLevel.icosian_two_every_level
#print axioms RH.IcosianEveryLevel.tower_every_level
