import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Dec29.FormalConjectures.CriterionDoors
import Vendor.Whole.Dec24.JensenHyperbolic.Polya
import Vendor.Whole.Dec25.SymSqEntire.Order
import Vendor.Whole.Dec25.SymSqEntire.Shimura.Proved
import Vendor.Whole.Jan01.BoundaryPoisson.HeightZeta
import Vendor.Whole.Dec25.YmGapSupplied.TwoWidth
import Vendor.Whole.Dec24.SixteenEuler.BarnesWallLock
import Vendor.Whole.Dec30.ShannonGravity.MatterFlip
import Vendor.Whole.Jan01.LightVortex.PrimeReturn
import Vendor.Whole.Dec29.GLnGalois.Bound

/-!
# Supplied: theorems of the tree that took a proved statement as a hypothesis, with the proof put in

The audit of 2027-01-01 (`dag/plans/2027-01-01_unified_audit.md`, section B) read every theorem whose hypothesis is a named
statement with no parameters, proved somewhere in the tree, and found these never given the proof. Each is one line here.

From the Riemann hypothesis, `RH.riemann_hypothesis`:
* **`weil_positivity`**: Weil's positivity criterion, in Formal Conjectures' words (`FCWeilPositive`): the explicit formula is
  nonpositive on every `g ⋆ g̃`.
* **`li_positivity`**: Li's criterion, in Formal Conjectures' words (`FCLiPositive`): every Li coefficient `λ_n`, `n > 0`, is positive.
* **`xi_laguerrePolya_proved`**: `Ξ` is a Taylor limit of real-rooted polynomials, the Laguerre–Pólya form the Jensen polynomials use.
* **`height_poles_on_line`**: the poles of the height zeta `4ζ(s − 1)/ζ(s)` of `P¹(ℚ)` in the strip lie on `Re s = ½`.
* **`psiPow_proved`**: von Koch's `|ψ(x) − x| ≤ C x^{½ + ε}` in the form of Schultz's two-width route.
* **`bwLockOnLine`**: the Barnes–Wall lock `ZBW + (16320/3617) LF16` vanishes only on the line.

From the symmetric square, `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`:
* **`rankinDivisible`**: at every zero of `ξ` the Rankin–Selberg integral of every odd Hecke wave vanishes at least to the order of `ξ`.

From constantterm/gln's accepted statements (named here, as everywhere in the tree; `RH.GLnGalois.deligneBound_of_gln`):
* **`matter_never_rests_gln`**, **`lehmer_iff_never_closes_gln`**: the two theorems on Deligne's bound for `τ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Supplied

/-- **Weil's positivity criterion holds** (Formal Conjectures' form). -/
theorem weil_positivity : RH.FormalConjectures.FCWeilPositive :=
  RH.FormalConjectures.fcWeil_of_rh RH.riemann_hypothesis

/-- **Li's criterion holds**: every Li coefficient is positive (Formal Conjectures' form). -/
theorem li_positivity : RH.FormalConjectures.FCLiPositive :=
  RH.FormalConjectures.fcLi_of_rh RH.riemann_hypothesis

/-- **`Ξ` in the Laguerre–Pólya class**, in the Taylor form of the Jensen polynomials. -/
theorem xi_laguerrePolya_proved :
    ∃ R : ℕ → Polynomial ℂ, (∀ N, RH.JensenHyperbolic.WRR (R N)) ∧
      ∀ k, Filter.Tendsto (fun N => (k.factorial : ℂ) * (R N).coeff k) Filter.atTop
        (nhds ((RH.Hammer.JensenClosed.RH.Jensen.γ k : ℝ) : ℂ)) :=
  RH.JensenHyperbolic.xi_laguerrePolya RH.riemann_hypothesis

/-- **The height zeta of `P¹(ℚ)` has its poles in the strip on the line.** -/
theorem height_poles_on_line {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (s - 1) ≠ 0 ∧ s.re = 1 / 2 :=
  RH.BoundaryPoisson.poles_on_line RH.riemann_hypothesis h0 h1 hz

/-- **von Koch's bound**, in the form of Schultz's two-width route. -/
theorem psiPow_proved : RH.YmGapSupplied.PsiPow := RH.YmGapSupplied.psiPow_of_rh RH.riemann_hypothesis

/-- **The Barnes–Wall lock is on the line.** -/
theorem bwLockOnLine : RH.LeechLock.BWLockOnLine := RH.SixteenEuler.tieOut_bwLock RH.riemann_hypothesis

/-- **The Rankin–Selberg integral of every odd Hecke wave vanishes at every zero of `ξ`, at least to its order.** -/
theorem rankinDivisible : RH.GravityLaw.SymSqEntireProof.RankinDivisible :=
  RH.GravityLaw.SymSqEntireProof.rankinDivisible_of_symSqEntire RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire

/-- **Matter never rests**, on constantterm/gln's accepted statements. -/
theorem matter_never_rests_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan)
    {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ |(RH.Rank16Holonomy.tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → RH.BilliardBound.W), (∀ z : UpperHalfPlane, RH.RingFlux.flux ℓ • z = ModularGroup.S • z) →
        ∀ z : UpperHalfPlane, RH.HoleComplexTime.HorizonPt (RH.MatterFlip.matterM p) (RH.MatterFlip.matterA p) z →
          IsLeast (RH.RingFlux.energies ℓ z) ((2 * u) ^ 2 / (n + 1)) :=
  RH.MatterFlip.matter_never_rests (RH.GLnGalois.deligneBound_of_gln hR hT) hp h0

/-- **Lehmer's conjecture is that the turn of no prime closes**, on constantterm/gln's accepted statements. -/
theorem lehmer_iff_never_closes_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → Irrational (RH.DeltaUniverse.satake_angle p / Real.pi) :=
  RH.LightVortex.lehmer_iff_never_closes (RH.GLnGalois.deligneBound_of_gln hR hT)

end RH.Supplied
