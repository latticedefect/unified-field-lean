import Vendor.Whole.Jan02.NightQuantum.EveryLevelKO
import Vendor.Whole.Jan01.ThesisCh11.QM

/-!
# Only what is the same everywhere can be known together with the energy

**Tom's idea** (thesis, chapter 11): the place on the network and the rate of its flips do not commute. `RH.ThesisCh11.position_not_commute` has it for one function of the place, the number of the cell at 167. Here it is for every function and every network.

* **`commutes_iff`**: a function `f` of the place commutes with a step `B` exactly if `f` is the same at the two ends of every way of `B`.
* **`only_constant`**: on a network with Ramanujan's bound (and two ways on or more, `q ≥ 2`) that is so only for a function that is the same at every place.
* **`only_constant_every_level`**: on the supersingular curves of every prime `p`, with the step at every prime `ℓ ≠ p`, without a hypothesis on the network.
* `place_167`: the chapter's case, from `commutes_iff`.

**What was there**, used by name: that such a network is in one piece (`RH.NightQuantum.EveryLevelKO.arrows_alone`, from `RH.EdgeModes.connected_of_ramanujan`) and the counts of every level (`RH.FltInputs.ramanujan_every_level`). Beside it: `RH.NightLight.DiracNorm.lip_is_norm`, where the size of a commutator, that with Dirac's operator, is how steep the function is.

**What it teaches.** A function of the place that commutes with the step tells nothing about where one is, and the reason is that the network is in one piece. So no function that tells two places apart is kept in time.

**What it is not.** A bound of the kind `Δx Δp ≥ ħ/2`. It says which functions commute, and not by how much the others fail to.

**Triviality check.** The entry of `fB − Bf` at `(i, j)` is `(f_i − f_j) B_ij`. The content is that the network is in one piece at every level, which was there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.PlaceEnergy

open Matrix EveryLevelKO

/-- **A function of the place commutes with a step exactly if it is the same at the two ends of every way.** -/
theorem commutes_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R] (B : Matrix ι ι R) (f : ι → R) :
    diagonal f * B = B * diagonal f ↔ ∀ i j, B i j ≠ 0 → f i = f j := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [diagonal_mul, mul_diagonal, mul_comm (B i j), ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero]
  tauto

/-- **On a network with Ramanujan's bound only a constant commutes with the step.** -/
theorem only_constant {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q) (f : ι → ℂ) :
    diagonal f * B F = B F * diagonal f ↔ ∀ i j, f i = f j := by
  rw [commutes_iff]
  refine ⟨fun h i j => ?_, fun h i j _ => h i j⟩
  refine arrows_alone F hR hq f (funext fun e => ?_) i j
  rw [d_mulVec, Pi.zero_apply, sub_eq_zero]
  refine (h e.1.1 e.1.2 ?_).symm
  have := e.2.2
  simp only [B]
  exact_mod_cast this

open ModularCurve in
/-- **At every prime level only what is the same at every curve commutes with the Hecke step.** -/
theorem only_constant_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (f : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) : diagonal f * hecke p A ℓ = hecke p A ℓ * diagonal f ↔ ∀ i j, f i = f j := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  have e : hecke p A ℓ = B F := by ext x y; simp only [hecke, B, ← hc]; push_cast; rfl
  rw [e]
  exact only_constant F hR (by rw [hq]; exact ℓ.2.two_le) f

/-- The chapter's case at 167: the number of the cell. -/
theorem place_167 : ¬(diagonal (fun i : Fin 15 => (i : ℤ)) * RH.Connect.BrandtGolden.brandt167 = RH.Connect.BrandtGolden.brandt167 * diagonal fun i : Fin 15 => (i : ℤ)) := by
  rw [commutes_iff]
  intro h
  have := h 0 1 (by decide)
  norm_num at this

end RH.NightQuantum.PlaceEnergy

#print axioms RH.NightQuantum.PlaceEnergy.commutes_iff
#print axioms RH.NightQuantum.PlaceEnergy.only_constant
#print axioms RH.NightQuantum.PlaceEnergy.only_constant_every_level
#print axioms RH.NightQuantum.PlaceEnergy.place_167
