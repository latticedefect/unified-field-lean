import Vendor.Whole.Dec25.PenroseFocusing.Focusing
import Vendor.Whole.Jan01.LeadJoins.Entropy

/-!
# A horizon is a viscous fluid (Damour 1979): `η = 1/16π`, `ζ = −1/16π`, and `η/s = 1/4π`

new-physics `fresh_start` 35:450–456, 984–1006; the second reading, item 8 (`dag/plans/2027-01-01_fresh_start_joins_todo.md`).

**The equation.** Along the generators of a horizon, with surface gravity `κ` (the generator is not affine), the expansion
`θ`, the shear `σ` (in the tree's normalisation `2σ² = σ_ab σ^ab`) and the flux of matter `T` obey Raychaudhuri's equation
`θ' = κθ − θ²/2 − 2σ² − 8πT`. At `κ = 0` it is the tree's `RH.PenroseFocusing.penrose_focusing`, with `R = 8πT`.

* **`horizon_fluid`**: with the surface density `Σ = −θ/8π` and the pressure `P = κ/8π`, Raychaudhuri's equation is
  `Σ' + θΣ = −Pθ + ζθ² + 2η σ_abσ^ab + T` with **`η = 1/16π`** and **`ζ = −1/16π`**: the energy balance of a two-dimensional
  viscous fluid, with shear viscosity `η` and bulk viscosity `ζ`, heated by what falls in.
* **`viscosities_unique`**: no other constants make that hold for every expansion and shear.
* **`focusing_is_fluid`**: every bundle of `penrose_focusing` is such a fluid with no pressure.
* **`eta_over_s`**: with the entropy a quarter of the area (`RH.LeadJoins.entropy_quarter`), `η/s = 1/4π`: the
  Kovtun–Son–Starinets value.

**What it teaches.** The area law's `1/4` and Raychaudhuri's `1/2` fix one number, `η/s = 1/4π`; the bulk viscosity is
negative, so a horizon's expansion is unstable on its own, which is its teleological behaviour.

**Triviality.** Algebra on Raychaudhuri's equation, which stays a hypothesis here, as in `penrose_focusing`. New are the
fluid's two constants, their uniqueness, and the join to the tree's entropy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HorizonFluid

open Real Set

/-- The shear viscosity of a horizon. -/
def eta : ℝ := 1 / (16 * π)

/-- The bulk viscosity of a horizon. -/
def zeta : ℝ := -(1 / (16 * π))

/-- **Damour's horizon fluid**: Raychaudhuri's equation is the energy balance of a viscous fluid with `η = 1/16π`,
`ζ = −1/16π`, surface density `−θ/8π` and pressure `κ/8π`. -/
theorem horizon_fluid {θ σ T : ℝ → ℝ} {κ s : ℝ}
    (hd : HasDerivAt θ (κ * θ s - θ s ^ 2 / 2 - 2 * σ s ^ 2 - 8 * π * T s) s) :
    HasDerivAt (fun u => -θ u / (8 * π)) (-(κ / (8 * π)) * θ s + zeta * θ s ^ 2 + 2 * eta * (2 * σ s ^ 2) + T s
      - θ s * (-θ s / (8 * π))) s := by
  have hp : (8 * π) ≠ 0 := by positivity
  refine (hd.neg.div_const (8 * π)).congr_deriv ?_
  unfold zeta eta
  field_simp
  ring

/-- **No other viscosities**: if `−(−θ²/2 − 2σ²)/8π − θ²/8π = Zθ² + 2H(2σ²)` for every `θ` and `σ`, then `H = 1/16π` and
`Z = −1/16π`. -/
theorem viscosities_unique (Z H : ℝ) :
    (∀ θ σ : ℝ, -(-(θ ^ 2) / 2 - 2 * σ ^ 2) / (8 * π) - θ ^ 2 / (8 * π) = Z * θ ^ 2 + 2 * H * (2 * σ ^ 2)) ↔
      Z = zeta ∧ H = eta := by
  have hp : (8 * π) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    unfold zeta eta
    constructor
    · field_simp at h1 ⊢; linarith
    · field_simp at h2 ⊢; linarith
  · rintro ⟨rfl, rfl⟩ θ σ
    unfold zeta eta
    field_simp
    ring

/-- **A focusing bundle is a fluid with no pressure**: under `penrose_focusing`'s equation `θ' = −θ²/2 − 2σ² − R`, the density
`−θ/8π` obeys the horizon fluid's balance with `κ = 0` and the flux `R/8π`. -/
theorem focusing_is_fluid {θ σ R : ℝ → ℝ} {s : ℝ} (hd : HasDerivAt θ (-(θ s ^ 2) / 2 - 2 * σ s ^ 2 - R s) s) :
    HasDerivAt (fun u => -θ u / (8 * π)) (-((0 : ℝ) / (8 * π)) * θ s + zeta * θ s ^ 2 + 2 * eta * (2 * σ s ^ 2) +
      R s / (8 * π) - θ s * (-θ s / (8 * π))) s := by
  have hp : (8 * π) ≠ 0 := by positivity
  refine horizon_fluid (T := fun u => R u / (8 * π)) (κ := 0) ?_
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- **`η/s = 1/4π`**: with the entropy a quarter of the area (`RH.LeadJoins.entropy_quarter`), the entropy per unit area is
`1/4`, and the shear viscosity over it is `1/4π`. -/
theorem eta_over_s {S : ℝ × ℝ → ℝ} (h : ∀ x ∈ RH.GravityLaw.Horizon.subExtremal, HasFDerivAt S (RH.LeadJoins.heatForm x) x) {c : ℝ}
    (hc : 1 < c) (hs : ∀ x ∈ RH.GravityLaw.Horizon.subExtremal, S (c * x.1, c ^ 2 * x.2) = c ^ 2 * S x) {x : ℝ × ℝ}
    (hx : x ∈ RH.GravityLaw.Horizon.subExtremal) (hA : RH.FabricEntropy.area x.1 (RH.GravityLaw.Horizon.spin x) ≠ 0) :
    eta / (S x / RH.FabricEntropy.area x.1 (RH.GravityLaw.Horizon.spin x)) = 1 / (4 * π) := by
  rw [RH.LeadJoins.entropy_quarter h hc hs x hx]
  unfold eta
  field_simp
  ring

end RH.HorizonFluid
