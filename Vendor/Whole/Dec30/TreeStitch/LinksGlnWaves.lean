import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec25.WaveDoors.Gauge
import Vendor.Whole.Dec26.RootInputs.BornIsRamanujan
import Vendor.Whole.Dec26.RootInputs.PrimeSumDoor
import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Vendor.Whole.Dec27.CMTorus.HodgeJoins
import Vendor.Whole.Dec27.Collatz.CycleCircle
import Vendor.Whole.Dec27.Collatz.CycleWaves
import Vendor.Whole.Dec30.TwinLink.OneChain
import Vendor.Whole.Dec30.WindowAverage.FrobeniusWindow
import Vendor.Whole.Dec30.TreeStitch.LinksDef

/-!
# Ramanujan's bound for the billiard's waves, fed to the theorems that still asked for it

Tom, 2026-12-30: "if you have a list of everything you connceted they may be impactful or close open gas"; "if I cited an
accepted lean proof as a hypotheiss it should be proved or we claim it".

`RamanujanPetersson` (Ramanujan's bound for every odd Hecke wave of the modular table) is proved on constantterm/gln's
accepted theorems (`RH.GLnWaves.ramanujan_of_gln`; its two statements are hypotheses here, since gln's build is deferred).
Fourteen theorems in ten folders still took it as a hypothesis. Each is supplied here.

* `hohenberg_kohn_of_gln`: **Hohenberg–Kohn for the waves.** Two Hecke waves with the same density at every prime have the
  same Hecke eigenvalues and the same spectral parameter up to `s ↦ 1 − s`, and are proportional.
* `wave_adelic_of_gln`, `wave_adelic_rp_of_gln`, `hy_level_waves_of_gln`, `symTrivial_two_of_gln`: Hartnoll–Yang's glued
  factor is a pure phase on the half line for every wave and every finite set of primes, a wave with all of this exists,
  the level count of the waves, and the trivial bound on the symmetric square.
* `symPowBorn_of_gln`, `bornSeq_summable_of_gln`: Born positivity at every rung `k`, and the Born sequences are square summable
  against `n^{−σ}`, `σ > 1`.
* `waveExponent_sixth_of_gln`: every wave has the exponent `1/6` at the cubes and higher powers of primes, the input of the
  prime-sum door (`RH.PrimeLayer`).
* `wave_ratio_le_weight_of_gln`: every Hecke eigenvalue over `p + 1` is below the gauge weight at the matched coupling.
* `rp_hodge_of_gln`: every eigenvalue of a wave's step at a prime is a curve state (CMTorus).
* `wave_cycle_circle_of_gln`, `wave_cycle_turn_of_gln`: the root class of a Collatz cycle built from a wave's Satake roots at
  2 and 3 is a class on the circle, of modulus 1.
* `twin_chain_beam_of_gln`, `frobenius_window_of_gln`: every wave's eigenvalue at a prime is a Frobenius angle
  `2√p cos(γ log p)`, and its Gaussian window average is `e^{−H² log² p/2}` times it.
-/

set_option autoImplicit false

namespace RH.TreeStitch.LinksGlnWaves

open RH.GLnWaves (EigenformSource MaassCoefficients ramanujan_of_gln)
open RH.BilliardBound (HeckeWave)

/-- **Hohenberg–Kohn for the billiard's waves**, on constantterm/gln's theorems: the densities at the primes fix the wave. -/
theorem hohenberg_kohn_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ}
    {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    (hd : ∀ p : ℕ, p.Prime → ∃ σ : ℝ, 0 < σ ∧ RH.DensityFunctional.density lam₁ σ p = RH.DensityFunctional.density lam₂ σ p) :
    (∀ p : ℕ, p.Prime → lam₁ p = lam₂ p) ∧ (s₂ = s₁ ∨ s₂ = 1 - s₁) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z :=
  RH.DensityFunctional.hohenberg_kohn_rp (ramanujan_of_gln hE hC) h₁ h₂ hd

theorem wave_adelic_of_gln (hE : EigenformSource) (hC : MaassCoefficients) :
    type_of% (RH.GravityLaw.WaveRamanujan.wave_adelic_of_rp (ramanujan_of_gln hE hC)) :=
  RH.GravityLaw.WaveRamanujan.wave_adelic_of_rp (ramanujan_of_gln hE hC)

theorem wave_adelic_rp_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    type_of% (RH.GravityLaw.WaveRamanujan.wave_adelic_rp (ramanujan_of_gln hE hC) h S hS) :=
  RH.GravityLaw.WaveRamanujan.wave_adelic_rp (ramanujan_of_gln hE hC) h S hS

theorem hy_level_waves_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ → ℂ) (s : ι → ℂ) (lamW : ι → ℕ → ℂ) (hW : ∀ i, HeckeWave (ψ i) (s i) (lamW i)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) {σ : ℝ} (hσ : 1 < σ) :
    type_of% (RH.GravityLaw.WaveRamanujan.hy_level_waves (ramanujan_of_gln hE hC) ψ s lamW hW hS hne hσ) :=
  RH.GravityLaw.WaveRamanujan.hy_level_waves (ramanujan_of_gln hE hC) ψ s lamW hW hS hne hσ

theorem symTrivial_two_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) (p : ℕ) [Fact p.Prime] {α β : ℂ} (hs : α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ))
    (hm : α * β = 1) : RH.BilliardBound.SymTrivial p α β 2 :=
  RH.GravityLaw.WaveRamanujan.symTrivial_two_rp (ramanujan_of_gln hE hC) h p hs hm

/-- Born positivity at every rung of the symmetric-power tower. -/
theorem symPowBorn_of_gln (hE : EigenformSource) (hC : MaassCoefficients) (k : ℕ) : RH.ColeyProblems.SymPowBorn k :=
  RH.ColeyProblems.symPowBorn_of_rp (ramanujan_of_gln hE hC) k

theorem bornSeq_summable_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => ‖RH.ColeyProblems.bornSeq lam k n‖ ^ 2 * (n : ℝ) ^ (-σ) :=
  RH.ColeyProblems.bornSeq_summable (ramanujan_of_gln hE hC) h k hσ

/-- Every wave has the exponent `1/6` at the cubes and higher powers of primes. -/
theorem waveExponent_sixth_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) : RH.PrimeLayer.WaveExponent lam (1 / 6) :=
  RH.PrimeLayer.waveExponent_of h (RH.TreeStitch.LinksDef.ramanujanExponent_sixth_of_gln hE hC)

theorem wave_ratio_le_weight_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) :
    |(lam p).re| / (p + 1) ≤ RH.YangMillsTheta.weight 1 (RH.YangMillsTheta.matchedCoupling p) :=
  RH.WaveDoors.wave_ratio_le_weight (ramanujan_of_gln hE hC) h hp

theorem rp_hodge_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (hw : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {l : ℝ} (hl : l ∈ (RH.PastExtremal.waveStep lam p).vals) :
    RH.CMTorus.HodgeRing.CurveState (RH.PastExtremal.waveStep lam p) l :=
  RH.CMTorus.HodgeRing.rp_hodge (ramanujan_of_gln hE hC) hw hp hl

theorem wave_cycle_circle_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3)
    (hm₃ : α₃ * β₃ = 3) (K m : ℕ) :
    ∃ θ₂ θ₃ : ℝ, RH.Collatz.rootClass α₂ β₂ α₃ β₃ K m = RH.Collatz.circleClass θ₂ θ₃ K m :=
  RH.Collatz.wave_cycle_circle_of_rp (ramanujan_of_gln hE hC) h hs₂ hm₂ hs₃ hm₃ K m

theorem wave_cycle_turn_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3)
    (hm₃ : α₃ * β₃ = 3) (K m : ℕ) : ‖RH.Collatz.rootClass α₂ β₂ α₃ β₃ K m‖ = 1 :=
  RH.Collatz.wave_cycle_turn_of_rp (ramanujan_of_gln hE hC) h hs₂ hm₂ hs₃ hm₃ K m

theorem twin_chain_beam_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (hw : HeckeWave F s lam) {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 0 < H) :
    type_of% (RH.TwinLink.twin_chain_beam (ramanujan_of_gln hE hC) hw hp hH) :=
  RH.TwinLink.twin_chain_beam (ramanujan_of_gln hE hC) hw hp hH

theorem frobenius_window_of_gln (hE : EigenformSource) (hC : MaassCoefficients) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 0 < H) :
    type_of% (RH.WindowAverage.frobenius_window (ramanujan_of_gln hE hC) h hp hH) :=
  RH.WindowAverage.frobenius_window (ramanujan_of_gln hE hC) h hp hH

end RH.TreeStitch.LinksGlnWaves

#print axioms RH.TreeStitch.LinksGlnWaves.hohenberg_kohn_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.wave_adelic_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.wave_adelic_rp_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.hy_level_waves_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.symTrivial_two_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.symPowBorn_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.bornSeq_summable_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.waveExponent_sixth_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.wave_ratio_le_weight_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.rp_hodge_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.wave_cycle_circle_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.wave_cycle_turn_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.twin_chain_beam_of_gln
#print axioms RH.TreeStitch.LinksGlnWaves.frobenius_window_of_gln
