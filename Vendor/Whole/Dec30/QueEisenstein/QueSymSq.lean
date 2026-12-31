import Vendor.Whole.Dec30.QueEisenstein.EisPartQue

/-!
# Quantum unique ergodicity forces the symmetric square to decay on the critical line

**The headline.** For every complete basis of Hecke waves `ψ_j` of the modular billiard and every smooth profile `h`,
`∫_ℝ M h(−½ − it) R_j(½ + it) / Λ(1 + 2it) dt → 0` as `j → ∞` (`SymSqLineSmooth`), given quantum unique ergodicity and the
contour identity `MellinShift`. Here `R_j = HeckeWave.rsR` is the completed Rankin–Selberg function of `ψ_j`, which is
`ζ(w) L(w, Sym² ψ_j)` times its archimedean factor; so the statement is a decay of the symmetric-square `L`-functions of the
waves on the line `Re w = ½`, averaged against the Mellin transform of a profile. It is obtained from the physics: the
classical limit of the billiard's high-energy states is the Liouville measure (Lindenstrauss, with Soundararajan's no
escape of mass), and the unfolded Eisenstein test reads that limit off as the residue at `w = 1` plus the line integral; the
residue is the whole limit, so the line integral must vanish.

**Hits used by name.**
* `SymSqLineSmooth`, `MellinShift`, `ProfileApprox`, `SmoothProfile`, `unfolded`, `profMean`, `lineIntegrand`,
  `unfolded_ne_top`, `profMean_ne_top`, `toReal_target`, `eisCoeffSmooth_of_line`, `eisCoeff_of_smooth`
  (`Vendor/Whole/Dec25/LimitsAreArea/AfterSymSq.lean`); `eisensteinPart_iff_coeff`, `eisensteinPart_iff_R`,
  `inv_volume_tile_ne_top` (`Vendor/Whole/Dec25/LimitsAreArea/`).
* `integral_sq` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`): `‖ψ_j‖² = 1`, i.e. `rsM (ψ j) = 1`.
* `eisensteinPartR_of_que`, `eisensteinPartR_of_lindenstrauss` (`EisPartQue.lean`); `profileApprox` (`ProfileApprox.lean`).

**New.**
* **`symSqLineSmooth_of_que`**: `QuantumUniqueErgodicity → MellinShift → SymSqLineSmooth`, through
  `symSqLineSmooth_of_coeff` (`EisensteinCoeff → MellinShift → SymSqLineSmooth`).
* `symSqLineSmooth_of_lindenstrauss`: the same from `VagueLimitsAreArea`.
* `eisensteinPartR_of_lineSmooth`: `SymSqLineSmooth → MellinShift → EisensteinPartR` (the analytic route, with
  `profileApprox` in place of the Prop `ProfileApprox`); so on the analytic route `EisensteinPartR ↔ SymSqLineSmooth` once
  `MellinShift` holds (`eisensteinPartR_iff_lineSmooth : MellinShift → (EisensteinPartR ↔ SymSqLineSmooth)`).

**What it teaches.** The ergodic and the analytic routes to the Eisenstein part meet in one identity: the unfolded
Eisenstein test is `‖ψ‖²·mean + (1/π)·(line integral)`. Read left to right (analytic route) a bound on the symmetric square on
the critical line gives equidistribution; read right to left (ergodic route) equidistribution gives the bound. The statement on
`L(½ + it, Sym² ψ_j)` that number theory obtains only from subconvexity or the Riemann hypothesis for `Sym²` (neither is in the
tree; `GLnWaves` is degree two) comes here from measure rigidity of the geodesic flow.

**What is not here.** `MellinShift` itself (`MellinShift.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit
  RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology

/-- The equidistributed Rankin–Selberg integrals and `MellinShift` give the symmetric square on the line:
`∫ M h(−½ − it) R_j(½ + it)/Λ(1 + 2it) dt → 0` for every wave basis and every smooth profile. -/
theorem symSqLineSmooth_of_coeff (hC : EisensteinCoeff) (hM : MellinShift) : SymSqLineSmooth := by
  intro b ψ s lam hb h hh
  have hlim := hC b ψ s lam hb h hh.test
  have hfin : ∀ j, unfolded (ψ j) h ≠ ⊤ := fun j => unfolded_ne_top (hb j).wave hh.test
  have hL : ((volume : Measure ℍ) tile)⁻¹ * profMean h ≠ ⊤ :=
    ENNReal.mul_ne_top inv_volume_tile_ne_top (profMean_ne_top hh.test)
  have hR : Tendsto (fun j => (unfolded (ψ j) h).toReal) atTop
      (𝓝 (((volume : Measure ℍ).real tile)⁻¹ * (profMean h).toReal)) := by
    have := (ENNReal.tendsto_toReal_iff hfin hL).2 hlim
    rwa [toReal_target] at this
  set c : ℝ := ((volume : Measure ℍ).real tile)⁻¹ * (profMean h).toReal with hc
  have e : ∀ j, ∫ t : ℝ, lineIntegrand (hb j).wave h t = (Real.pi : ℂ) * (((unfolded (ψ j) h).toReal - c : ℝ) : ℂ) := by
    intro j
    have h1 := (hM (ψ j) (s j) (lam j) (hb j).wave h hh).2
    have hm : rsM (ψ j) = 1 := integral_sq hb j
    rw [hm, one_mul] at h1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [Complex.ofReal_sub, h1, hc]
    field_simp
    ring
  simp only [e]
  have h2 : Tendsto (fun j => (((unfolded (ψ j) h).toReal - c : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (by simpa using hR.sub_const c)
  simpa using h2.const_mul (Real.pi : ℂ)

/-- **Quantum unique ergodicity forces the symmetric-square line integrals to vanish in the limit**, given `MellinShift`. -/
theorem symSqLineSmooth_of_que (hQ : QuantumUniqueErgodicity) (hM : MellinShift) : SymSqLineSmooth :=
  symSqLineSmooth_of_coeff (eisensteinPartR_iff_coeff.1 (eisensteinPartR_of_que hQ)) hM

/-- The same from Lindenstrauss's theorem (with Soundararajan's no escape of mass, proved in the tree). -/
theorem symSqLineSmooth_of_lindenstrauss (hV : VagueLimitsAreArea) (hM : MellinShift) : SymSqLineSmooth :=
  symSqLineSmooth_of_que (limitsAreArea_iff_que.1 (limitsAreArea_of_vague hV)) hM

/-- **The analytic route**: the symmetric square on the line and the contour identity give the Eisenstein part
(`ProfileApprox` is proved, `profileApprox`). -/
theorem eisensteinPartR_of_lineSmooth (hS : SymSqLineSmooth) (hM : MellinShift) : EisensteinPartR :=
  eisensteinPart_iff_R.1 (eisensteinPart_iff_coeff.2 (eisCoeff_of_smooth (eisCoeffSmooth_of_line hS hM) profileApprox))

/-- **Given the contour identity, the Eisenstein part is the symmetric square on the line.** -/
theorem eisensteinPartR_iff_lineSmooth (hM : MellinShift) : EisensteinPartR ↔ SymSqLineSmooth :=
  ⟨fun hE => symSqLineSmooth_of_coeff (eisensteinPartR_iff_coeff.1 hE) hM, fun hS => eisensteinPartR_of_lineSmooth hS hM⟩

end RH.QueEisenstein
