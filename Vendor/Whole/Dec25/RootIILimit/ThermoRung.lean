import Vendor.Whole.Dec25.RootIILimit.ThermoFlip
import Vendor.Whole.Dec24.GravityLaw.HoleBilliard
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke

/-!
# The thermodynamics of the photon hole read off its Gowdy metric

**Used by name.** `HoleBilliard.period`, `rung_cycle`, `rungPath`, `rung_hyp` (`Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean`);
`HorizonHecke.photon_cost`, `degree` (`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`); `outer_reading_iff`
(`ThermoFirstLaw.lean`), `tort_shift` (`ThermoFlip.lean`).

**New here.**
* **`rung_thermal_step`**: for the hole of a prime `p`, one turn of its closed path on the table, `τ ↦ τ + ℓ(p)`, moves `r*` by `ℓ(p)/2π` thermal periods
  `β₊`.
* **`photon_reading`**: for the hole of `q > 1` (`M = (q + 1)/4`, `a = √q/2`) every reading has energy `E = (q − 1)/2` and four times the mass is `q + 1`; so
  `1/(q + 1)` is one over the mass charge, and `E/(2μ) = 1 − 2/(q + 1)`.
* `photon_cost_reading`: at `q = degree d` that number is the photon's cost per flip `(d − 2)/(2(d − 1))`.

**Triviality check.** `photon_reading` is the reading of the hole at special parameters. That the cost per flip is one over the mass charge is a
matching of numbers: it rests on the normalisation `M = (q + 1)/4` of the photon hole, and `photon_cost` is itself the arithmetic of `degree d`. No
theorem here derives the cost from the energy of a step of the path.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.GravityLaw.HoleBilliard
open RH.KerrComplexTime (kp omp)
open RH.FabricEntropy (area angMom)
open RH.FlipTemperature (beta)
open RH.GravityLaw.Bogoliubov (tort)
open scoped Topology

/-- **One turn of the closed path of the hole of `p` is `ℓ(p)/2π` thermal periods of `r*`**; the path closes up under the cycle at the same step. -/
theorem rung_thermal_step {p : ℕ} (hp : p.Prime) {Z₀ : ℝ} (hZ : |Z₀| < ((p : ℝ) - 1) / 4) :
    Tendsto (fun t => dist (cycle hp • rungPath p Z₀ t) (rungPath p Z₀ (t + period hp))) atTop (𝓝 0) ∧
      Tendsto (fun t => tort (((p : ℝ) + 1) / 4) (√p / 2) (rK (((p : ℝ) + 1) / 4) (((p : ℝ) - 1) / 4) (pt (t + period hp) Z₀)) -
        tort (((p : ℝ) + 1) / 4) (√p / 2) (rK (((p : ℝ) + 1) / 4) (((p : ℝ) - 1) / 4) (pt t Z₀))) atTop
        (𝓝 (-(period hp / (2 * π) * beta (kp (((p : ℝ) + 1) / 4) (√p / 2))))) := by
  obtain ⟨hM, hk, hkM⟩ := rung_hyp hp
  exact ⟨rung_cycle hp hZ, tort_shift hM hk hkM hZ _⟩

/-- **The reading of the photon hole of `q > 1`.** -/
theorem photon_reading {q : ℝ} (hq : 1 < q) {κ Ω E A J μ : ℝ}
    (h : GowdyReading (kerrP ((q + 1) / 4) (√q / 2) ((q - 1) / 4)) (kerrQ ((q + 1) / 4) (√q / 2) ((q - 1) / 4))
      (kerrLam ((q + 1) / 4) (√q / 2) ((q - 1) / 4)) ((q - 1) / 4) κ Ω E A J μ) :
    E = (q - 1) / 2 ∧ 4 * μ = q + 1 ∧ 1 / (4 * μ) = 1 / (q + 1) ∧ E / (2 * μ) = 1 - 2 * (1 / (4 * μ)) := by
  have hs : √q ^ 2 = q := Real.sq_sqrt (by linarith)
  obtain ⟨-, -, h3, -, -, h6⟩ := (outer_reading_iff (M := (q + 1) / 4) (a := √q / 2) (k := (q - 1) / 4) (by linarith) (by linarith)
    (by rw [div_pow √q, hs]; ring)).1 h
  have h0 : q + 1 ≠ 0 := by linarith
  subst h3 h6
  refine ⟨by ring, by ring, by congr 1; ring, ?_⟩
  field_simp
  ring

/-- At `q = degree d` one over the mass charge is the photon's cost per flip. -/
theorem photon_cost_reading {d : ℝ} (hd : 2 < d) {κ Ω E A J μ : ℝ}
    (h : GowdyReading (kerrP ((RH.HorizonHecke.degree d + 1) / 4) (√(RH.HorizonHecke.degree d) / 2) ((RH.HorizonHecke.degree d - 1) / 4))
      (kerrQ ((RH.HorizonHecke.degree d + 1) / 4) (√(RH.HorizonHecke.degree d) / 2) ((RH.HorizonHecke.degree d - 1) / 4))
      (kerrLam ((RH.HorizonHecke.degree d + 1) / 4) (√(RH.HorizonHecke.degree d) / 2) ((RH.HorizonHecke.degree d - 1) / 4))
      ((RH.HorizonHecke.degree d - 1) / 4) κ Ω E A J μ) :
    1 / (4 * μ) = (d - 2) / (2 * (d - 1)) := by
  have hq : 1 < RH.HorizonHecke.degree d := by
    unfold RH.HorizonHecke.degree
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [(photon_reading hq h).2.2.1, RH.HorizonHecke.photon_cost hd]

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.rung_thermal_step
#print axioms RH.GravityLaw.RootIILimit.photon_reading
#print axioms RH.GravityLaw.RootIILimit.photon_cost_reading
