import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit
import Vendor.Whole.Dec24.GravityLaw.BianchiNine
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# The open inputs of the folder

`OpenInputs`: one structure whose fields are the statements that the modules of `Vendor/Whole/Dec24/GravityLaw` define as propositions
and do not prove. `rootI_conditional`: what the modules prove from them, each hypothesis named.

Two further propositions of the folder are not fields. `RH.GravityLaw.ClassicalLimit.WaveLimitsExist` follows from two of the fields
(`OpenInputs.waveLimits`). `RH.GravityLaw.WaveRamanujan.DedekindFactor` is a property of one wave and a sufficient input for
`zeros_on_line` (`waveZerosOnLine_of_dedekindFactor`); no module needs it of every wave.

On the proof path: the exact Lean statements between what is proved here and the quantum theory of the whole metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open RH.GravityLaw RH.BilliardBound MeasureTheory Set Filter

open RH.GravityLaw.ManyPoints (WaveSystem ContinuumCore ContinuumExistence)
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson WaveZerosOnLine SymSqEntire)
open RH.GravityLaw.BianchiNine (Recollapse mixmasterMetric eulerSlab)

open scoped Topology

/-- The completed `L`-function `Λ` of every odd Hecke wave has no zero on the edge `Re w = 3/2` of its strip. -/
def WaveEdge : Prop := ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ w : ℂ, w.re = 3 / 2 → mellin (gx ψ) w ≠ 0

/-- **The open inputs**: one field for each statement that the folder leaves open and that its theorems take as a hypothesis about every
wave, every metric or every theory. -/
structure OpenInputs : Prop where
  /-- Module `WaveRamanujan`, target 2: `(Re λ_p)² ≤ 4p` for every odd Hecke wave and every prime. -/
  ramanujan : RamanujanPetersson
  /-- Module `WaveRamanujan`, target 3: the zeros of `Λ` of every wave in the open strip `½ < Re w < 3/2` have `Re w = 1`. -/
  zeros_on_line : WaveZerosOnLine
  /-- Module `WaveRamanujan`, target 3, the hypothesis of `zeros_on_line_of_edge`: `Λ` has no zero on `Re w = 3/2`. -/
  edge : WaveEdge
  /-- Module `WaveRamanujan`, target 4: the completed symmetric square of every wave is entire. -/
  symSq_entire : SymSqEntire
  /-- Module `ClassicalLimit`, target 3: every weak limit of the densities of a basis of waves is a multiple of the area
  (Lindenstrauss). -/
  limits_are_area : RH.GravityLaw.ClassicalLimit.LimitsAreArea
  /-- Module `ClassicalLimit`, target 3: no mass of the waves escapes into the cusp (Soundararajan). -/
  no_escape : RH.GravityLaw.ClassicalLimit.NoEscape
  /-- Module `BianchiNine`, target 3: a vacuum Bianchi IX metric on `t < t₀` has a volume that grows at some time. -/
  recollapse : Recollapse
  /-- Module `ManyPoints`, target 5: couplings and insertions of the circle of tables with two uniform bounds, every limit of which has
  signals of speed one, a spectrum that is not that of finitely many free fields, and a unique vacuum. -/
  continuum_core : ∀ T : WaveSystem ℕ, ContinuumCore T
  /-- Module `Root`, target 3: the circle of tables with its Hilbert space and unitary evolution exists in the continuum, and so does the
  quantised Gowdy wave map, one field for each `ħ > 0` with a unitary propagator, the light cones of the Gowdy metric and the decoupling
  at late times, whose classical limit is every vacuum Gowdy metric. -/
  whole_metric : RootII

/-- The convergence of the wave densities, the third proposition of the module `ClassicalLimit`, follows from two of the inputs. -/
theorem OpenInputs.waveLimits (h : OpenInputs) : RH.GravityLaw.ClassicalLimit.WaveLimitsExist :=
  RH.GravityLaw.ClassicalLimit.que_iff_limits.1
    (RH.GravityLaw.ClassicalLimit.que_of_lindenstrauss_soundararajan h.limits_are_area h.no_escape)

/-- **What the modules prove under named inputs.** From
* `RamanujanPetersson`: Hartnoll–Yang's glued factor over any finite set of primes is a pure phase on the half line, for every wave, and
  the symmetric square of the Satake parameters has the trivial bound;
* `WaveZerosOnLine` and `WaveEdge`: every zero of the completed `L`-function of every wave is on its centre line;
* `LimitsAreArea` and `NoEscape`: quantum unique ergodicity on the table;
* `Recollapse`: every vacuum Bianchi IX metric on `t < t₀` has a singularity of zero volume at `t → −∞`, and every sequence of lengths
  has a subsequence along which it has a limit in the sense of `BlowLimit`, so that `approach` applies to it;
* `ContinuumCore`: the continuum theory of the circle of tables exists. -/
theorem rootI_conditional (hRP : RamanujanPetersson) (hZ : WaveZerosOnLine) (hE : WaveEdge)
    (hL : RH.GravityLaw.ClassicalLimit.LimitsAreArea) (hN : RH.GravityLaw.ClassicalLimit.NoEscape) (hR : Recollapse)
    (hC : ∀ T : WaveSystem ℕ, ContinuumCore T) :
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
      (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
        ∀ w : ℂ, w.re = 1 / 2 → ‖RH.Glue.gammaR (1 + s.im * Complex.I) w /
          RH.Glue.gammaR (starRingEnd ℂ (1 + (s.im : ℂ) * Complex.I)) (1 - w) * ∏ p ∈ S, RH.Glue.gammaP (θ p) p w‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] (α β : ℂ), α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) → α * β = 1 → SymTrivial p α β 2) ∧
      ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1) ∧
    RH.GravityLaw.ClassicalLimit.QuantumUniqueErgodicity ∧
    (∀ (b : Fin 3 → ℝ → ℝ) (t₀ : ℝ), (∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) →
      IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀)) → Tendsto (fun t => ∑ i, b i t) atBot atBot ∧
        ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁ ∧ ∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X, BianchiNine.BlowLimit b t₁ (ℓ ∘ φ) X) ∧
    ∀ T : WaveSystem ℕ, ContinuumExistence T := by
  refine ⟨fun ψ s lam h => ⟨fun S hS => WaveRamanujan.wave_adelic_rp hRP h S hS,
      fun p _ α β hs hm => WaveRamanujan.symTrivial_two_rp hRP h p hs hm,
      WaveRamanujan.zeros_on_line_of_edge h (hZ ψ s lam h) (hE ψ s lam h)⟩,
    RH.GravityLaw.ClassicalLimit.que_of_lindenstrauss_soundararajan hL hN, fun b t₀ hb hV => ?_,
    fun T => ManyPoints.continuumExistence_of_core T (hC T)⟩
  obtain ⟨t₁, ht₁, h1⟩ := hR b t₀ hb hV
  exact ⟨BianchiNine.singular_of_recollapse hR hb hV, t₁, ht₁, h1, (BianchiNine.approach hb hV ht₁ h1).2.2.1⟩

end RH.GravityLaw.Root
