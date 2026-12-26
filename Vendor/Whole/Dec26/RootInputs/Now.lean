import Vendor.Whole.Dec24.GravityLaw.Root.OpenInputs
import Vendor.Whole.Dec25.WaveEdge.Edge
import Vendor.Whole.Dec25.NoEscape.Join
import Vendor.Whole.Dec25.SymSqEntire.Shimura.Proved
import Vendor.Whole.Dec25.RootIILimit.WindowStatement

/-!
# The open inputs of the roots, restated as they stand on 2026-12-26

Tom, 2026-12-26: "can we look at the root's open issue and see if we can solve them or need to restate anything".

`RH.GravityLaw.Root.OpenInputs` (`Vendor/Whole/Dec24/GravityLaw/Root/OpenInputs.lean`) has eight fields. Three are now theorems with
nothing assumed: `edge` (`RH.GravityLaw.Root.waveEdge`, `Vendor/Whole/Dec25/WaveEdge/Edge.lean`), `no_escape`
(`RH.GravityLaw.NoEscapeProof.noEscape`, `Vendor/Whole/Dec25/NoEscape/Join.lean`) and `symSq_entire`
(`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`, `Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean`). `rootI_conditional`
still takes the first two as hypotheses. And the field `whole_metric` is `RootII`, whose check (`notes/Root.verify.md`, third pass)
found its evolution clause empty: a field with `U = 1` meets it.

Restated here:
* **`RootIInputs`**: the four inputs of Root I that are open, `RamanujanPetersson`, `WaveZerosOnLine`, `LimitsAreArea` and
  `ContinuumCore T` for every `T`. **`openInputs_iff`**: `OpenInputs ↔ RootIInputs ∧ RootII`, so the eight fields are these four and
  the whole-metric statement, nothing else.
* **`RootIInputs.rootI`**: the conclusions of `rootI_conditional` from the four alone. Separately, each from its own input:
  `zeros_on_line_now` (every zero of every wave's `Λ` on `Re w = 1` from `WaveZerosOnLine` alone), `que_now` (quantum unique
  ergodicity from `LimitsAreArea` alone, which is `NoEscapeProof.que_of_limitsAreArea`).
* **`waveZerosOnLine_iff_right`**: with the reflection `w ↦ 2 − w`, `WaveZerosOnLine` is the statement that `Λ` has no zero with
  `1 < Re w < 3/2`, the form of grh-compact's `DirichletLNonvanishingRightOfHalf`.
* **Root II.** The repaired statements of `Vendor/Whole/Dec25/RootIILimit/` are ordered: `RootII'` gives both `RootII` and `RootIIRen`,
  and `RootIIWindow` gives `RootIIRen` (`rootII_ladder`). `RootIIRen` is the weakest of the statements that repair all three defects of
  the check (the evolution tied to the lattice evolutions through reference states, the insertions allowed a factor that grows with the
  number of points, the decoupling of the limit field stated). **`RootStatus`** is the list with `RootIIRen` in the place of `RootII`.

Used by name: `OpenInputs`, `rootI_conditional`, `WaveEdge` (`Root/OpenInputs.lean`); `RamanujanPetersson`, `WaveZerosOnLine`,
`zero_iff_reflect`, `zeros_on_line_of_edge` (`WaveRamanujan/`); `ClassicalLimit.LimitsAreArea`, `ClassicalLimit.NoEscape`,
`QuantumUniqueErgodicity`; `ManyPoints.ContinuumCore`, `ContinuumExistence`, `continuumExistence_of_core`; `waveEdge`, `noEscape`,
`que_of_limitsAreArea`, `symSqEntire`; `RootII` (`Root/Theory.lean`); `RootII'`, `RootIIRen`, `RootII'.rootII`, `RootII'.ren`
(`RootIILimit/Statement.lean`); `RootIIWindow`, `RootIIWindow.ren` (`RootIILimit/WindowStatement.lean`).

**Triviality check.** `openInputs_iff` and `RootIInputs.rootI` are bookkeeping: their content is that the three proved fields are
exactly the fields `OpenInputs` names (the same constants, no restatement in between). `waveZerosOnLine_iff_right` uses the functional
equation `Λ(w) = −Λ(2 − w)` of every wave; it is not an identity of the two sides. None of the four inputs of `RootIInputs` is proved or
refuted in the tree; `HeckeWave` has instances (`exists_waveBasis`), so none of them is vacuous.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open RH.GravityLaw RH.BilliardBound
open RH.GravityLaw.ManyPoints (WaveSystem ContinuumCore ContinuumExistence)
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson WaveZerosOnLine)
open RH.GravityLaw.RootIILimit (RootII' RootIIRen RootIIWindow)

/-! ## 1. Root I: the four open inputs -/

/-- **The inputs of Root I that are open on 2026-12-26**: the fields of `OpenInputs` other than the three proved ones and the statement of
the whole metric. -/
structure RootIInputs : Prop where
  /-- `(Re λ_p)² ≤ 4p` for every odd Hecke wave and every prime. -/
  ramanujan : RamanujanPetersson
  /-- The zeros of `Λ` of every wave in `½ < Re w < 3/2` have `Re w = 1`. -/
  zeros_on_line : WaveZerosOnLine
  /-- Every weak limit of the densities of a basis of waves is a multiple of the area (Lindenstrauss). -/
  limits_are_area : ClassicalLimit.LimitsAreArea
  /-- The core of the continuum theory of the circle of tables, for every Hilbert basis of waves. -/
  continuum_core : ∀ T : WaveSystem ℕ, ContinuumCore T

/-- **The eight fields of `OpenInputs` are the four open inputs of Root I and the statement of the whole metric**: the other three are
theorems. -/
theorem openInputs_iff : OpenInputs ↔ RootIInputs ∧ RootII :=
  ⟨fun h => ⟨⟨h.ramanujan, h.zeros_on_line, h.limits_are_area, h.continuum_core⟩, h.whole_metric⟩,
    fun ⟨h, h2⟩ => ⟨h.ramanujan, h.zeros_on_line, waveEdge, SymSqEntireProof.Shimura.symSqEntire, h.limits_are_area,
      NoEscapeProof.noEscape, h.continuum_core, h2⟩⟩

/-- **Every zero of every wave's `Λ` is on its centre line, from `WaveZerosOnLine` alone**: the edge is proved. -/
theorem zeros_on_line_now (hZ : WaveZerosOnLine) :
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 :=
  fun ψ s lam h => WaveRamanujan.zeros_on_line_of_edge h (hZ ψ s lam h) (waveEdge ψ s lam h)

/-- **Quantum unique ergodicity on the table from `LimitsAreArea` alone**: no mass escapes (`noEscape`). -/
theorem que_now (hL : ClassicalLimit.LimitsAreArea) : ClassicalLimit.QuantumUniqueErgodicity :=
  NoEscapeProof.que_of_limitsAreArea hL

/-- **What Root I gives from its four open inputs**: the conclusions of `rootI_conditional`, with the edge and the escape of mass
discharged. -/
theorem RootIInputs.rootI (h : RootIInputs) :
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
      (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
        ∀ w : ℂ, w.re = 1 / 2 → ‖RH.Glue.gammaR (1 + s.im * Complex.I) w /
          RH.Glue.gammaR (starRingEnd ℂ (1 + (s.im : ℂ) * Complex.I)) (1 - w) * ∏ p ∈ S, RH.Glue.gammaP (θ p) p w‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] (α β : ℂ), α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) → α * β = 1 → SymTrivial p α β 2) ∧
      ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1) ∧
    ClassicalLimit.QuantumUniqueErgodicity ∧
    ∀ T : WaveSystem ℕ, ContinuumExistence T :=
  rootI_conditional h.ramanujan h.zeros_on_line waveEdge h.limits_are_area NoEscapeProof.noEscape h.continuum_core

/-! ## 2. The zeros of the waves, in the form right of the line -/

/-- **`WaveZerosOnLine` is the absence of zeros right of the centre line**, in `1 < Re w < 3/2`: a zero `w` with `½ < Re w < 1` reflects
to the zero `2 − w` with `1 < Re (2 − w) < 3/2`. -/
theorem waveZerosOnLine_iff_right : WaveZerosOnLine ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ w : ℂ, 1 < w.re → w.re < 3 / 2 → mellin (gx ψ) w ≠ 0 := by
  constructor
  · intro hZ ψ s lam h w h1 h2 h0
    have := hZ ψ s lam h w (by linarith) h2 h0
    linarith
  · intro hR ψ s lam h w h1 h2 h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0' : mellin (gx ψ) (2 - w) = 0 := (WaveRamanujan.zero_iff_reflect h w).1 h0
      have hre : (2 - w).re = 2 - w.re := by simp
      exact hR ψ s lam h (2 - w) (by rw [hre]; linarith) (by rw [hre]; linarith) h0'
    · exact hR ψ s lam h w hgt h2 h0

/-! ## 3. Root II: which statement to carry -/

/-- **The repaired statements of the whole metric, in order**: `RootII'` gives the original `RootII` and `RootIIRen`; the window statement
gives `RootIIRen`. So `RootIIRen` is implied by each repair and is the one the list carries. -/
theorem rootII_ladder : (RootII' → RootII) ∧ (RootII' → RootIIRen) ∧ (RootIIWindow → RootIIRen) :=
  ⟨RootIILimit.RootII'.rootII, RootIILimit.RootII'.ren, RootIILimit.RootIIWindow.ren⟩

/-- **The open statements of the two roots on 2026-12-26**: the four inputs of Root I, and Root II in the form that repairs the three
defects of its check. -/
structure RootStatus : Prop where
  rootI : RootIInputs
  rootII : RootIIRen

/-- `RootII'` with the four inputs gives both lists. -/
theorem RootStatus.of_rootII' (h : RootIInputs) (h2 : RootII') : OpenInputs ∧ RootStatus :=
  ⟨openInputs_iff.2 ⟨h, RootIILimit.RootII'.rootII h2⟩, ⟨h, RootIILimit.RootII'.ren h2⟩⟩

end RH.GravityLaw.Root

#print axioms RH.GravityLaw.Root.openInputs_iff
#print axioms RH.GravityLaw.Root.zeros_on_line_now
#print axioms RH.GravityLaw.Root.que_now
#print axioms RH.GravityLaw.Root.RootIInputs.rootI
#print axioms RH.GravityLaw.Root.waveZerosOnLine_iff_right
#print axioms RH.GravityLaw.Root.rootII_ladder
#print axioms RH.GravityLaw.Root.RootStatus.of_rootII'
