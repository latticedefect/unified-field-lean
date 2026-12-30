import Vendor.Whole.Dec30.WaveSystem.TrackK1.Consequences
import Vendor.Whole.Dec30.OpenEnd.EveryLevel

/-!
# Wave system, Track K1, module 12: the bound-state theorem at every prime level

## Hits used

* `Vendor/Whole/Dec23/FltInputs/EveryLevel.lean`: **`RH.FltInputs.ramanujan_every_level`** (at every prime level `p`, every
  prime `ℓ ≠ p`, the supersingular Hecke step is a half-step family with `q = ℓ` and the Ramanujan bound; no FLT hypothesis).
* `OpenEnd/EveryLevel.lean`: **`RH.OpenEnd.EveryLevel.stepC`** (the family's step over `ℂ`; `Family.Bc F = stepC F` by
  definition), `photon`, `open_end_every_level`.
* Modules 5–7: **`bound_real`**, **`vacuum_zero`**, **`rootMultiplicity_vacuum`**, **`rootMultiplicity_vacuum_Ps`**,
  **`none_above_vacuum`**, **`below_unique_z`**, **`below_exists_z`**, **`below_none_z`**, **`above_unique_z`**,
  **`above_exists_z`**, **`above_none_z`**, **`isEigenZ_of_resonance_nonreal`**.

## The theorem

**`bound_states_every_level`**: at every prime level `p` and every Hecke prime `ℓ ≠ p`, the supersingular network opened at any
class `c` into Serre's ray of `𝔽_ℓ(t)` has: every bound state real; the vacuum `z = 1/√ℓ` a bound state and a simple pole of
the echo; no bound state above the vacuum's energy; at most one bound state below the band, present if `Pz(−1) < 0` and absent
if `Pz(−1) > 0`; at most one between the band and the vacuum, present if `Pz(1) > 0` and absent if `Pz(1) < 0`; and every
non-real resonance an eigenvalue of the compressed wave operator.

What it teaches: J2's theorem at one cell of one level is the shadow of a statement about every supersingular network, and what
it needs of number theory is exactly the Ramanujan bound at that level, which the tree has at every level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial Complex ModularCurve
open scoped ComplexConjugate

theorem Bc_eq_stepC {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) :
    Family.Bc F = RH.OpenEnd.EveryLevel.stepC F := rfl

/-- **The bound-state theorem at every prime level.** -/
theorem bound_states_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      Family.Bc F = RH.OpenEnd.EveryLevel.stepC F ∧
      ∀ c, (∀ z : ℂ, ‖z‖ < 1 → eval z (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 → z.im = 0) ∧
        eval (Family.tq F)⁻¹ (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 ∧
        rootMultiplicity (Family.tq F)⁻¹ (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 1 ∧
        rootMultiplicity (Family.tq F)⁻¹ (TrackJ2.Ps (Family.Bc F) c (Family.tq F)) = 0 ∧
        (∀ x : ℝ, 0 ≤ x → x < 1 / √(F.q : ℝ) → eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) ≠ 0) ∧
        (∀ x y : ℝ, -1 < x → x < 0 → -1 < y → y < 0 → eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 →
          eval (y : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 → x = y) ∧
        ((eval (-1 : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F))).re < 0 →
          ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0) ∧
        (0 < (eval (-1 : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F))).re →
          ¬ ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0) ∧
        (∀ x y : ℝ, 1 / √(F.q : ℝ) < x → x < 1 → 1 / √(F.q : ℝ) < y → y < 1 →
          eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 →
          eval (y : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0 → x = y) ∧
        (0 < (eval (1 : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F))).re →
          ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0) ∧
        ((eval (1 : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F))).re < 0 →
          ¬ ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Family.Bc F) c (Family.tq F)) = 0) ∧
        (∀ u : ℂ, RH.OpenEnd.Dop (Family.Bc F) c (F.q : ℂ) u = 0 → 1 / √(F.q : ℝ) < ‖u‖ →
          (1 / (Family.tq F * u)).im ≠ 0 →
          (TrackJ2.netModel (Family.Bc F) c (Family.tq F)).IsEigenZ (conj (1 / (Family.tq F * u)))) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hq2 : 2 ≤ F.q := by rw [hq]; exact ℓ.2.two_le
  refine ⟨F, hq, hc, rfl, fun c => ⟨fun z hz h => Family.bound_real F hR hq2 c hz h, Family.vacuum_zero F hR hq2 c,
    Family.rootMultiplicity_vacuum F hR hq2 c, Family.rootMultiplicity_vacuum_Ps F hR hq2 c,
    fun x h0 h1 => Family.none_above_vacuum F hR hq2 c h0 h1,
    fun x y hx1 hx0 hy1 hy0 => Family.below_unique_z F hR hq2 c hx1 hx0 hy1 hy0,
    Family.below_exists_z F hR hq2 c, Family.below_none_z F hR hq2 c,
    fun x y hx1 hx2 hy1 hy2 => Family.above_unique_z F hR hq2 c hx1 hx2 hy1 hy2,
    Family.above_exists_z F hR hq2 c, Family.above_none_z F hR hq2 c,
    fun u hu hout him => Family.isEigenZ_of_resonance_nonreal F hR hq2 c hu hout him⟩⟩

end RH.WaveSystem.TrackK1
