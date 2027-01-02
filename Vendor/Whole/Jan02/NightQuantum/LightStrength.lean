import Vendor.Whole.Jan01.ThesisCh12.Maxwell

/-!
# Light keeps its energy in a strength that changes from place to place

**Tom's idea** (thesis, chapter 12, §12.2.1a): the strength `Z` of the electric field's energy is itself a field, and what light loses to it is `¼ F² ∇Z`.

`Z` stands before the field's energy, and it may differ from place to place. Let Maxwell's equation with it in, `∇_μ(Z F^{μν}) = 0`, hold at a place where there is no charge.

* `loses`: what the stress of light loses there is `−¼ F² ∂_ν Z`.
* **`keeps_iff`**: so it is kept there exactly if `F² = 0` or `Z` has no slope.
* `square_is`: `F² = 2(B² − E²)`. So `F² = 0` exactly where the electric and the magnetic field are equally strong: `equal_iff`.
* **`light_keeps`**: there nothing is lost, whichever way `Z` changes. **`rest_loses`**: where there is an electric field and no magnetic one, it is kept only if `Z` has no slope.
* `there_is_one`: for every field, every `Z ≠ 0` and every slope of `Z` there are first derivatives of the field that obey both of Maxwell's equations at the place. So none of this is about nothing.

**Used by name.** `RH.ThesisCh12.Maxwell.maxwell_div`. With `Z = 1` and a charge it was used in `RH.OneLagrangian.light_pays`: there light pays for the force on the charge.

**Beside `RH.NightSpace.ChangingStrength.ray_iff`.** There a stream of light is given, kept by itself, and a strength is laid on it: it is then kept only if the strength changes across the stream. Here the field obeys its own equation with `Z` in it, and for `F² = 0` every direction is allowed.

**What it teaches.** A change of the strength is paid for by what is at rest in the field and not by what runs at the speed of light.

**What it is not.** `F² = 0` is true of a wave of light, and of other fields too: any place where `E` and `B` are equally strong, at whatever angle. Flat space, at one place. `Z` has no law of its own here.

**Triviality check.** Two lines from `maxwell_div`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.LightStrength

open RH.ThesisCh12.Maxwell

/-- Maxwell's equation without a charge, with the strength `Z` in it, at one place: `a` is the field, `d` its first derivatives, `dZ` the slope of `Z`. -/
def Free (a : Fin 6 → ℝ) (d : Fin 4 → Fin 6 → ℝ) (Z : ℝ) (dZ : Fin 4 → ℝ) : Prop := ∀ ρ, ∑ μ, e μ * (dZ μ * asym a μ ρ + Z * Dt d μ μ ρ) = 0

variable {a : Fin 6 → ℝ} {d : Fin 4 → Fin 6 → ℝ} {Z : ℝ} {dZ : Fin 4 → ℝ}

/-- What the stress of light loses. -/
theorem loses (h : Free a d Z dZ) (ν : Fin 4) : ∑ μ, e μ * dT (asym a) (Dt d) Z dZ μ μ ν = -(1 / 4 * F2 (asym a) * dZ ν) := by
  rw [maxwell_div]; simp only [h _, mul_zero, Finset.sum_const_zero, zero_sub]

/-- **It is kept exactly if `F² = 0` or the strength has no slope.** -/
theorem keeps_iff (h : Free a d Z dZ) : (∀ ν, ∑ μ, e μ * dT (asym a) (Dt d) Z dZ μ μ ν = 0) ↔ F2 (asym a) = 0 ∨ dZ = 0 := by
  simp only [loses h, neg_eq_zero]
  constructor
  · intro k
    by_cases f : F2 (asym a) = 0
    · exact Or.inl f
    · exact Or.inr (funext fun ν => (mul_eq_zero.1 (k ν)).resolve_left (mul_ne_zero (by norm_num) f))
  · rintro (f | f) ν <;> simp [f]

/-- `F²` is twice the magnetic field's square less the electric field's. -/
theorem square_is (a : Fin 6 → ℝ) : F2 (asym a) = 2 * ((a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2) - (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) := by
  simp [F2, asym, e, Fin.sum_univ_four]; ring

theorem equal_iff (a : Fin 6 → ℝ) : F2 (asym a) = 0 ↔ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 := by
  rw [square_is]; constructor <;> intro h <;> linarith

/-- **Where the two fields are equally strong, as in a wave of light, nothing is lost**, whichever way the strength changes. -/
theorem light_keeps (h : Free a d Z dZ) (eq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2) (ν : Fin 4) :
    ∑ μ, e μ * dT (asym a) (Dt d) Z dZ μ μ ν = 0 := (keeps_iff h).2 (Or.inl ((equal_iff a).2 eq)) ν

/-- **An electric field alone keeps its energy only where the strength has no slope.** -/
theorem rest_loses (h : Free a d Z dZ) (no_magnetic : a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) (electric : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≠ 0) :
    (∀ ν, ∑ μ, e μ * dT (asym a) (Dt d) Z dZ μ μ ν = 0) ↔ dZ = 0 := by
  rw [keeps_iff h, or_iff_right]
  rw [equal_iff, no_magnetic.1, no_magnetic.2.1, no_magnetic.2.2]
  intro k; exact electric (by rw [k]; norm_num)

/-- **There are such fields**, for every field at the place, every `Z ≠ 0` and every slope. -/
theorem there_is_one (a : Fin 6 → ℝ) {Z : ℝ} (hZ : Z ≠ 0) (dZ : Fin 4 → ℝ) : ∃ d, Free a d Z dZ := by
  let c : Fin 4 → ℝ := fun ρ => (∑ μ, e μ * (dZ μ * asym a μ ρ)) / Z
  refine ⟨![![c 1, c 2, c 3, 0, 0, 0], ![c 0, 0, 0, 0, 0, 0], 0, 0], fun ρ => ?_⟩
  fin_cases ρ <;> simp [c, Dt, asym, e, Fin.sum_univ_four] <;> field_simp <;> ring

end RH.NightQuantum.LightStrength

#print axioms RH.NightQuantum.LightStrength.keeps_iff
#print axioms RH.NightQuantum.LightStrength.light_keeps
#print axioms RH.NightQuantum.LightStrength.rest_loses
#print axioms RH.NightQuantum.LightStrength.there_is_one
