import Vendor.Whole.Jan01.FrontPage.World
import Vendor.Whole.Jan01.CascadeScout.Worlds

/-!
# Two worlds: the primes, and the quantum lattice of gravity

* **`World.ofEnergies`**: every list of energies is the list of a world, on the square-summable sequences.
* **`primes`**: the world with the energies `log 1, log 2, log 3, …`. It can be warm only below the temperature `1`, and its sum is `ζ(β)` (`primes_warm`).
* **`gravity T n hε`**: the quantum lattice of gravity, `n + 2` tables in a ring at the coupling `ε`, with its own levels. It can be warm at every temperature (`gravity_warm`).

Used by name: `RH.ThermalFlow.primes_kms` (its parts `bcZ_summable_iff`, `bcZ_eq_zeta`), `gravity_clock`, `levels_lattice`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FrontPage

open RH.ThermalFlow RH.BostConnes RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

/-- **Every list of energies is the list of a world.** -/
def World.ofEnergies {ι : Type} [Nonempty ι] (E : ι → ℝ) : World.{0, 0} where
  Level := ι
  Space := lp (fun _ : ι => ℂ) 2
  level := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  energy := E
  clock := (exists_clock (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ι => ℂ) 2))) E).choose
  turns := (exists_clock _ E).choose_spec

/-- **The gas of primes**: the energy of `n` is `log n`. -/
def primes : World.{0, 0} := World.ofEnergies logE

/-- **The primes can be warm only below the temperature `1`, and their sum is `ζ`.** -/
theorem primes_warm (β : ℝ) : (primes.Bounded β ↔ 1 < β) ∧ (1 < β → ((part primes.energy β : ℝ) : ℂ) = riemannZeta β) := by
  constructor
  · show Summable (wt logE β) ↔ _
    rw [wt_logE]; exact bcZ_summable_iff β
  · intro h
    show ((part logE β : ℝ) : ℂ) = _
    rw [part, wt_logE]; exact bcZ_eq_zeta h

/-- **The quantum lattice of gravity**: tables in a ring at the coupling `ε`. -/
def gravity {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : World where
  Level := ℕ
  Space := HN (n + 1)
  level := eigB T (n + 1) hε
  energy := levN T n ε
  clock := (gravity_clock T n hε).choose
  turns := (gravity_clock T n hε).choose_spec

/-- **Gravity can be warm at every temperature.** -/
theorem gravity_warm {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ} (hβ : 0 < β) : (gravity T n hε).Bounded β :=
  (levels_lattice T n hε).summable β hβ

end RH.FrontPage

#print axioms RH.FrontPage.primes_warm
#print axioms RH.FrontPage.gravity_warm
