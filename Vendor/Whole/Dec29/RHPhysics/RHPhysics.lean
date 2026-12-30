import Vendor.Whole.Dec24.AlpogePortErh.PortErh
import Vendor.Dec13.TieOut
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_eq_zero_of_rh
import Vendor.Whole.Dec27.PastExtremal.Serre
import Vendor.Whole.Dec29.ThesisCh14.WeilTarget

/-!
# RH is proved: what it gives physics, stated in one place

Tom, 2026-12-29: "I was looking at the RH from the physics. now RH is proved -> physics", "make that explicity in the lean so I
can build on the transistion to physics". The thesis (chapter 14 and the RH work behind it) went from physics to RH: it showed
statements about horizons, flips, heat and gases equivalent to RH. The tree proves RH (`RH.AlpogePortErh.riemann_hypothesis`),
so each of those statements now holds outright. This file states them in full, by physical name, as theorems with no
hypothesis. Each is the record's equivalence (`RH.TieOut.*`, `Vendor/Dec13/TieOut.lean`) with the proved root put in. Build
on these names.

**The horizon.**
* `hawking_page_confined`: every rung `D > 2` whose Hawking–Page fugacity is at most 1 is definite (confined).
* `kerr_corner_temperature`: every rung whose Kerr corner temperature is at most the `D = 4` value is definite.
* `resonances_at_inner_horizon`: every scattering pole in `0 < Re s < ½` sits at `Re 2s = r₋`, the inner horizon of the
  `D = 4` Kerr cell.
* `zero_horizons_coincide`: at every nontrivial zero `ρ` of `ζ`, the two horizons `|2^{−ρ}|` and `|2^{ρ−1}|` are equal.
* `kerr_zeros_in_gap`: at every nontrivial zero, the slit variable is real and in `[e^{−2 arsinh 1}, e^{2 arsinh 1}]`, the
  bootstrap window.

**Flips and heat.**
* `flips_below_one_loop`, `prime_flips_below_one_loop`: on every photon-free window, the flip term and the prime flips are
  at most the one-loop floor.
* `heat_step_pays`: the heat step pays its heat at every integer `n ≥ 4`.
* `helicity_nonneg`: no zero of the strip is anti-aligned: its helicity is `≥ 0`.

**The gas and the positivity.**
* `lee_yang_approximants`: `ξ` on the line is a locally uniform limit of entire functions with only real zeros.
* `de_bruijn_newman_critical`: the de Bruijn–Newman constant is exactly `0`: the zeros are a gas at exactly the critical point
  of the heat flow (Λ ≥ 0 is Rodgers–Tao, `DeBruijnNewman.debruijn_newman_constant_nonneg`; Λ ≤ 0 is RH).
* `weil_positive`: the complete Weil distribution is of positive type (`RH.ThesisCh14.weil_positive`).

**The Hecke step in momentum.** With `λ = 2√q cos θ`, `θ` is the momentum of a mode on the `(q + 1)`-regular tree.
* **`dispersion`**: the energy above the vacuum is `(q + 1) − 2√q cos θ = (√q − 1)² + 4√q sin²(θ/2)`: a rest mass, the gap
  floor, plus a lattice kinetic term. Unconditional.
* **`every_momentum`**: on Serre's equidistribution (`RH.PastExtremal.SerreMoments q`, the cited theorem the tree names), every
  momentum `θ` is realised to within any `ε` by a cusp mode of some Ramanujan network of degree `q`.
* **`gap_floor_exact`**: on the same, the floor `(√q − 1)²` is the exact infimum of the gaps: no cusp mode is below it
  (Deligne's side, `networkVals_band`), and modes come within any `ε` of it, at zero momentum.

**What this file does not do.** It derives nothing new about `ζ`: each RH statement is the record's own equivalence with the
root supplied, and the physical names are the record's readings of those statements. `every_momentum` and `gap_floor_exact`
rest on `SerreMoments`, Serre's theorem as the tree names it, not proved here.
-/

set_option autoImplicit false

namespace RH.Physics

/-- The proved Riemann hypothesis, the root everything here stands on. -/
theorem rh : RiemannHypothesis := RH.AlpogePortErh.riemann_hypothesis

/-! ## The horizon -/

/-- **Confinement at the Hawking–Page point**: every rung `D > 2` with Hawking–Page fugacity at most 1 is definite. -/
theorem hawking_page_confined :
    ∀ (D : ℝ), 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D :=
  RH.TieOut.HawkingPage.rh_iff_confined_rungs rh

/-- **The Kerr corner temperature**: every rung whose corner temperature is at most the `D = 4` value is definite. -/
theorem kerr_corner_temperature :
    ∀ (D : ℝ),
      2 < D →
        RH.KerrComplexTime.km (D / 4) (√(D - 1) / 2) / (2 * Real.pi) ≤
            RH.KerrComplexTime.km (4 / 4) (√(4 - 1) / 2) / (2 * Real.pi) →
          RH.FoldOrbits.RungDefinite D :=
  RH.TieOut.KerrComplexTime.rh_iff_corner_temperature rh

/-- **Resonances at the inner horizon**: every scattering pole in `0 < Re s < ½` has `Re 2s = r₋` of the `D = 4` cell. -/
theorem resonances_at_inner_horizon :
    ∀ (s : ℂ),
      0 < s.re →
        s.re < 1 / 2 →
          RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
            (2 * s).re = RH.KerrComplexTime.rm (4 / 4) (√(4 - 1) / 2) :=
  RH.TieOut.KerrComplexTime.rh_iff_resonances_inner_horizon rh

/-- **The two horizons coincide at every zero**: `|2^{−ρ}| = |2^{ρ−1}|`. -/
theorem zero_horizons_coincide :
    ∀ (s : ℂ),
      riemannZeta s = 0 → (¬∃ (n : ℕ), s = -2 * ((↑n : ℂ) + 1)) → s ≠ 1 → ‖(↑2 : ℂ) ^ (-s)‖ = ‖(↑2 : ℂ) ^ (s - 1)‖ :=
  RH.TieOut.HorizonWindow.rh_iff_zero_horizons_coincide_vendored rh

/-- **The zeros sit in the bootstrap window**: the slit variable of every nontrivial zero is real, in
`[e^{−2 arsinh 1}, e^{2 arsinh 1}]`. -/
theorem kerr_zeros_in_gap :
    ∀ (ρ : ℂ),
      RH.Thesis.IsNontrivialZero ρ →
        (RH.Bootstrap.Kerr.slitVar ρ).im = 0 ∧
          Real.exp (-(2 * Real.arsinh 1)) ≤ (RH.Bootstrap.Kerr.slitVar ρ).re ∧
            (RH.Bootstrap.Kerr.slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1) :=
  RH.TieOut.Bootstrap.Kerr.rh_iff_zeros_in_gap rh

/-! ## Flips and heat -/

/-- **The flips stay below the one-loop floor** on every photon-free window. -/
theorem flips_below_one_loop :
    ∀ (x : ℝ),
      1 < x →
        ∀ (g : ℝ → ℝ),
          RH.Thesis.IsWindow x g →
            RH.Thesis.poleMoment g = 0 → RH.Counting.B.flipTerm x g ≤ RH.HawkingPage.oneLoopFloor g :=
  RH.TieOut.HawkingPage.rh_iff_flips_le_oneLoopFloor rh

/-- **The prime flips stay below the one-loop floor** on every photon-free window. -/
theorem prime_flips_below_one_loop :
    ∀ (x : ℝ),
      1 < x →
        ∀ (g : ℝ → ℝ),
          RH.Thesis.IsWindow x g →
            RH.Thesis.poleMoment g = 0 → RH.HawkingPage.primeFlips x g ≤ RH.HawkingPage.oneLoopFloor g :=
  RH.TieOut.HawkingPage.rh_iff_primeTrace_le_oneLoop rh

/-- **The heat step pays its heat** at every integer `n ≥ 4`. -/
theorem heat_step_pays : ∀ (n : ℕ), 4 ≤ n → RH.HeatStep.PaysHeatAt (↑n : ℝ) :=
  RH.TieOut.HeatStep.rh_iff_paysHeat rh

/-- **No anti-aligned zero**: every zero of the strip has helicity `≥ 0`. -/
theorem helicity_nonneg : ∀ (ρ : ℂ), RH.FoldOrbits.StripZero ρ → 0 ≤ RH.Helicity.helicity ρ :=
  RH.TieOut.Helicity.rh_iff_no_antiAligned_vendored rh

/-! ## The gas and the positivity -/

/-- **Lee–Yang**: `ξ` on the line is a locally uniform limit of entire functions with only real zeros. -/
theorem lee_yang_approximants :
    ∃ (F : ℕ → ℂ → ℂ),
      (∀ (k : ℕ), Differentiable ℂ (F k)) ∧
        (∀ (k : ℕ) (z : ℂ), F k z = 0 → z.im = 0) ∧
          TendstoLocallyUniformly F RH.ConnectLeeYang.xiLine Filter.atTop :=
  RH.TieOut.ConnectLeeYang.rh_iff_realRooted_approximants_vendored rh

/-- **Exact criticality**: the de Bruijn–Newman constant is `0`. -/
theorem de_bruijn_newman_critical : RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT = 0 :=
  RH.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_eq_zero_of_rh rh

/-- **Weil positivity**: the complete Weil distribution is of positive type. -/
theorem weil_positive : ∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
    0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re :=
  RH.ThesisCh14.weil_positive

/-! ## The Hecke step in momentum -/

/-- **The dispersion of the Hecke step**: with `λ = 2√q cos θ`, the energy above the vacuum `q + 1` is the rest mass
`(√q − 1)²` plus the lattice kinetic term `4√q sin²(θ/2)`. -/
theorem dispersion {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    (q + 1) - 2 * √q * Real.cos θ = (√q - 1) ^ 2 + 4 * √q * Real.sin (θ / 2) ^ 2 := by
  have hs : √q ^ 2 = q := Real.sq_sqrt hq
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [hc]
  linear_combination (-1 : ℝ) * hs

/-- **Every momentum is realised** (on Serre's equidistribution): for every `θ` and `ε > 0` some Ramanujan network of degree
`q` has a cusp mode whose energy above the vacuum is within `ε` of `(√q − 1)² + 4√q sin²(θ/2)`. -/
theorem every_momentum {q : ℕ} (hq : 2 ≤ q) (hS : RH.PastExtremal.SerreMoments q) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ RH.PastExtremal.networkVals q,
      |((q : ℝ) + 1 - l) - ((√(q : ℝ) - 1) ^ 2 + 4 * √(q : ℝ) * Real.sin (θ / 2) ^ 2)| < ε := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hband : RH.WaveDoors.Band (2 * √(q : ℝ) * Real.cos θ) q := by
    unfold RH.WaveDoors.Band
    have hs : √(q : ℝ) ^ 2 = q := Real.sq_sqrt hq0
    have hc := Real.cos_sq_le_one θ
    have hc0 := sq_nonneg (Real.cos θ)
    nlinarith
  have hcl := RH.PastExtremal.networkDense_of_serre hq hS _ hband
  obtain ⟨l, hl, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  refine ⟨l, hl, ?_⟩
  rw [← dispersion hq0 θ]
  rw [Real.dist_eq] at hd
  have : (q : ℝ) + 1 - l - ((q : ℝ) + 1 - 2 * √(q : ℝ) * Real.cos θ) = 2 * √(q : ℝ) * Real.cos θ - l := by ring
  rw [this]
  exact hd

/-- **The gap floor is exact** (on Serre's equidistribution): every cusp mode of a Ramanujan network of degree `q` lies at
least `(√q − 1)²` below the vacuum, and modes come within any `ε` of it, at zero momentum. -/
theorem gap_floor_exact {q : ℕ} (hq : 2 ≤ q) (hS : RH.PastExtremal.SerreMoments q) :
    (∀ l ∈ RH.PastExtremal.networkVals q, (√(q : ℝ) - 1) ^ 2 ≤ (q : ℝ) + 1 - l) ∧
      ∀ ε > 0, ∃ l ∈ RH.PastExtremal.networkVals q, (q : ℝ) + 1 - l < (√(q : ℝ) - 1) ^ 2 + ε := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨fun l hl => ?_, fun ε hε => ?_⟩
  · have hb := (RH.WaveDoors.band_iff_abs hq0).1 (RH.PastExtremal.networkVals_band hl)
    have hl2 : l ≤ 2 * √(q : ℝ) := (abs_le.1 hb).2
    have := dispersion hq0 0
    simp only [Real.cos_zero, mul_one, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at this
    linarith
  · obtain ⟨l, hl, hd⟩ := every_momentum hq hS 0 hε
    refine ⟨l, hl, ?_⟩
    simp only [zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hd
    linarith [(abs_lt.1 hd).2]

end RH.Physics
