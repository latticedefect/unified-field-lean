import Vendor.Whole.Dec25.ToricCode.PlaneWitness
import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw

/-!
# The flat sheet costs the string tension per face

`RH.ToricCode.planeFlux_term` (`PlaneWitness`) says the term of the 4D flux sum `RH.CubeGlue.flux_sum` at a wrapped plane
with flux `a` on each of its `L²` faces is `κ_a(β)^{L²}`. Seth's `κ_a(β)` is the record's Wilson ratio `W_a(β/2)`
(`RH.MigdalJoin.kappa_eq_decayRatio`; his `β` is twice the record's), and `RH.WilsonLoops` has the area law of that ratio
and its string tension `σ_a(β) = −log W_a(β)` (`tension`, `wilson_area_law`, `wilson_area_law_exp`). Joined:

* **`planeFlux_term_eq_exp_tension`**: the flat sheet's term is `e^{−σ_a(β/2) · L²}`: the tension times the area.
  `kappa_one_pow_sq` is the case of flux `1`, `κ₁^{L²} = e^{−σ₁ · L²}`.
* **`planeFlux_term_eq_wilson_loop`**: it is the ratio of a planar Wilson loop of spin `a/2` through `L²` plaquettes,
  `((wilsonLaw (β/2)).pow (L² − 1)).ratio a`. A closed sheet of flux of area `A` in the flux sum and a Wilson loop that
  encloses the area `A` carry the same number.
* **`planeFlux_term_bridge`**: at the bridge coupling of `q`, `β = 2 β*(q)`, the flat sheet with flux `1` costs
  `(√q/2 / ((q + 1)/4))^{L²}`: the spin of the hole of `q`, which is the Ramanujan bound `2√q` over the trivial
  eigenvalue `q + 1`, to the power of the area (`RH.PenroseProcess.wilson_factor_eq_spin`,
  `RH.WilsonLoops.tension_one_couplingStar`).

What it is and is not. The tension is defined as `−log W_a`, so the exponential form is that definition read through
`wilson_area_law_exp`, not a new estimate. What is joined is the object: the number that `RH.WilsonLoops` attaches to a
loop, and `RH.PenroseProcess` to the hole of a prime, is the cost of one flat sheet of flux in the 4D flux sum. Nothing
here bounds the other sheets of `RH.CentreFlux.fluxZ_eq_oddWrap`; in two dimensions, where the plane is the whole
lattice, the bound is `RH.PenroseProcess.torus_stiffness_le_tension`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue YMCentre.Toy2D RH.WilsonLoops RH.ClassGaugeBridge

variable {L : ℕ} [NeZero L]

/-- `κ_a(β)^{n+1}` is the ratio of a planar Wilson loop of spin `a/2` through `n + 1` plaquettes, at the record's
coupling `β/2`. -/
theorem kappa_pow_eq_wilson_loop {β : ℝ} (hβ : 0 < β) (a n : ℕ) :
    kappa β a ^ (n + 1) = ((wilsonLaw (β / 2)).pow n).ratio a := by
  rw [RH.MigdalJoin.kappa_eq_decayRatio hβ, wilson_area_law]

/-- `κ_a(β)^{n+1} = e^{−σ_a(β/2) (n + 1)}`: `RH.WilsonLoops.wilson_area_law_exp`. -/
theorem kappa_pow_eq_exp_tension {β : ℝ} (hβ : 0 < β) (a n : ℕ) :
    kappa β a ^ (n + 1) = Real.exp (-(tension a (β / 2) * ((n : ℝ) + 1))) := by
  rw [kappa_pow_eq_wilson_loop hβ, wilson_area_law_exp (half_pos hβ)]

/-- `κ_a(β)^{L²} = e^{−σ_a(β/2) · L²}`. -/
theorem kappa_pow_sq {β : ℝ} (hβ : 0 < β) (a : ℕ) :
    kappa β a ^ (L ^ 2) = Real.exp (-(tension a (β / 2) * (L : ℝ) ^ 2)) := by
  obtain ⟨n, hn⟩ : ∃ n, L ^ 2 = n + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (NeZero.ne L))
  have h : ((n : ℝ) + 1) = (L : ℝ) ^ 2 := by exact_mod_cast hn.symm
  rw [hn, kappa_pow_eq_exp_tension hβ, h]

/-- **`κ₁^{L²} = e^{−σ₁ · L²}`**, with `σ₁ = RH.WilsonLoops.tension 1 (β/2)` the fundamental string tension. -/
theorem kappa_one_pow_sq {β : ℝ} (hβ : 0 < β) :
    kappa β 1 ^ (L ^ 2) = Real.exp (-(tension 1 (β / 2) * (L : ℝ) ^ 2)) := kappa_pow_sq hβ 1

/-- **The flat sheet costs the string tension times its area**: the term of the 4D flux sum at a wrapped plane with flux
`a` is `e^{−σ_a(β/2) · L²}`. -/
theorem planeFlux_term_eq_exp_tension (q : Pair) (y : LatticeSite L) (a : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a)
      = Real.exp (-(tension a (β / 2) * (L : ℝ) ^ 2)) := by
  rw [planeFlux_term, kappa_pow_sq hβ]

/-- **The flat sheet's term is a planar Wilson loop**: the ratio of the loop of spin `a/2` through `L²` plaquettes. -/
theorem planeFlux_term_eq_wilson_loop (q : Pair) (y : LatticeSite L) (a : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∏ p, (((planeFlux q y a p : ℕ) : ℝ) + 1) * kappa β (planeFlux q y a p)) * fluxAmp (planeFlux q y a)
      = ((wilsonLaw (β / 2)).pow (L ^ 2 - 1)).ratio a := by
  obtain ⟨n, hn⟩ : ∃ n, L ^ 2 = n + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (NeZero.ne L))
  rw [planeFlux_term, hn, Nat.add_sub_cancel, kappa_pow_eq_wilson_loop hβ]

/-- **At the bridge coupling of `q` the flat sheet with flux `1` costs the spin of the hole of `q` to the power of the
area**: `(√q/2 / ((q + 1)/4))^{L²}`, the Ramanujan bound `2√q` over the trivial eigenvalue `q + 1`, per face. -/
theorem planeFlux_term_bridge {q : ℝ} (hq : 1 < q) (r : Pair) (y : LatticeSite L) :
    (∏ p, (((planeFlux r y 1 p : ℕ) : ℝ) + 1) * kappa (2 * couplingStar q) (planeFlux r y 1 p))
        * fluxAmp (planeFlux r y 1)
      = (√q / 2 / ((q + 1) / 4)) ^ (L ^ 2) := by
  have hβ : 0 < 2 * couplingStar q := by
    have := RH.WilsonTorus.couplingStar_pos hq
    positivity
  rw [planeFlux_term, RH.MigdalJoin.kappa_eq_decayRatio hβ, mul_div_cancel_left₀ _ (two_ne_zero),
    RH.PenroseProcess.wilson_factor_eq_spin hq]

end RH.ToricCode
