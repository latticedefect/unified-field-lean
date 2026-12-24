import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.TubeCCS3
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.RGChain

/-!
# Abstract Six-Seam RG Bookkeeping (`YMSpec/Overview.lean`)

Separates the six abstract renormalization-group seam interfaces (`O-IR`, `O-T`, `O-UV`, `O-C`,
`O-GAP`, `O-CONT`) over an unconstrained carrier `YMLatticeModel` (`Action : Type`) and proves
with **zero `sorry` and zero custom axioms**:
1. `pullback_gap_iterR`: `k`-step inductive pullback of `0 < M.m0_lat S` along `iterR M.R`,
2. `abstract_rg_confinement_all_beta`: positivity of `OIR.ir.sigma (M.S_W β)` for all `β > 0`,
3. `abstract_rg_gap_all_beta`: positivity of `M.m0_lat (M.S_W β)` for all `β > 0`.

**Referee Honesty Warning (`AGENTS.md` Iron Law 1):**
`YMLatticeModel` is an **unconstrained abstract carrier** (`Action : Type` carries no gauge group,
lattice torus, or Wilson measure; a pure step-counter carrier `Action := ℕ` with `R := Nat.succ`,
`sigma n := 4 ^ n`, `m0_lat _ := 1` satisfies `OIR + OT + OUV + OC + OGAP` trivially, so
`Nonempty SixSeamWitness ↔ StatementsV3.ClayYangMillsSU2` via `SeamOCONT` alone). Therefore,
`abstract_rg_confinement_all_beta` and `abstract_rg_gap_all_beta` prove properties of abstract
`M.Action` predicates only, **not** concrete `StatementsV3` Wilson expectations (`0 / 6` seams
`PROVED`). For the concrete `StatementsV3` continuum/OS decomposition, see `YMSpec/OSReconstruction.lean`,
`YMSpec/OSSpectralBridge.lean`, and `clay_su2_of_continuum_and_gap_leaf` in `Main.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMSpec

open StatementsV3

/-- Abstract RG action-space and block-map carrier (`Action : Type` is unconstrained here). -/
structure YMLatticeModel where
  Action : Type
  /-- Abstract bare sector-family `S_β` for `β > 0`. -/
  S_W : ℝ → Action
  /-- Abstract factor-2 block map `ℛ`. -/
  R : Action → Action
  /-- `CCS-3` coordinate and two-zone polymer norm package on `Action`. -/
  norm : CCS3NormData Action
  /-- Abstract exponential clustering rate functional `m₀(S)` on `Action`. -/
  m0_lat : Action → ℝ

/-- Abstract Seam 1 (`O-IR`, package `YMIRBasin`): exit-basin predicate (`σ > 0`, `σ(R S) = 4 σ(S)`)
and base positivity `0 < m0_lat S` on `Basin`. -/
structure SeamOIR (M : YMLatticeModel) where
  ir : IRBasinClause M.Action M.R
  m0_pos_on_basin : ∀ (S : M.Action), ir.Basin S → 0 < M.m0_lat S

/-- Abstract Seam 2 (`O-T`, package `YMCrossover`): finite-step contraction across `Tube` into `Basin`. -/
structure SeamOT (M : YMLatticeModel) (OIR : SeamOIR M) where
  tube : TubeContractionClause M.Action M.R OIR.ir.Basin
  maxTubeSteps : ℕ
  span_bound : tube.gMax - tube.gMin < (maxTubeSteps : ℝ) * tube.eta

/-- Abstract Seam 3 (`O-UV`, package `YMUVChain`): multiscale entry `R^{mUV(β)} (S_W β) ∈ Tube`
for `β ≥ beta0`. -/
structure SeamOUV (M : YMLatticeModel) (OIR : SeamOIR M) (OT : SeamOT M OIR) where
  beta0 : ℝ
  beta0_pos : 0 < beta0
  mUV : ℝ → ℕ
  uv_entry : ∀ (β : ℝ), beta0 ≤ β → OT.tube.Tube (iterR M.R (mUV β) (M.S_W β))

/-- Abstract Seam 4 (`O-C`, package `YMUVChain` / `YMCrossover`): corridor entry for `0 < β < beta0`. -/
structure SeamOC (M : YMLatticeModel) (OIR : SeamOIR M) (OT : SeamOT M OIR)
    (OUV : SeamOUV M OIR OT) where
  corridor_entry :
    ∀ (β : ℝ), 0 < β → β < OUV.beta0 →
      ∃ (mC : ℕ), OT.tube.Tube (iterR M.R mC (M.S_W β)) ∨ OIR.ir.Basin (iterR M.R mC (M.S_W β))

/-- Abstract Seam 5 (`O-GAP`, package `YMCentre` / `YMCrossover`): single-step pullback of `0 < m0_lat`
across `M.R`. -/
structure SeamOGAP (M : YMLatticeModel) where
  pullback_gap_step : ∀ (S : M.Action), 0 < M.m0_lat (M.R S) → 0 < M.m0_lat S

/-- Abstract Seam 6 (`O-CONT`): continuum/OS reconstruction interface producing
`StatementsV3.WightmanMassGapQFT 2` from abstract `sigma` and `m0_lat` positivity. -/
structure SeamOCONT (M : YMLatticeModel) (OIR : SeamOIR M) where
  reconstruct :
    (∀ (β : ℝ), 0 < β → 0 < OIR.ir.sigma (M.S_W β)) →
    (∀ (β : ℝ), 0 < β → 0 < M.m0_lat (M.S_W β)) →
      WightmanMassGapQFT 2

/-- Bundle of the six abstract `YMLatticeModel` seam structures. -/
structure SixSeamWitness where
  model : YMLatticeModel
  OIR : SeamOIR model
  OT : SeamOT model OIR
  OUV : SeamOUV model OIR OT
  OC : SeamOC model OIR OT OUV
  OGAP : SeamOGAP model
  OCONT : SeamOCONT model OIR

/-- `k`-step inductive pullback of `0 < M.m0_lat` along `iterR M.R`. -/
theorem pullback_gap_iterR (M : YMLatticeModel) (OGAP : SeamOGAP M) :
    ∀ (k : ℕ) (S : M.Action), 0 < M.m0_lat (iterR M.R k S) → 0 < M.m0_lat S := by
  intro k
  induction k with
  | zero =>
    intro _ h0
    exact h0
  | succ n ih =>
    intro S hsucc
    exact ih S (OGAP.pullback_gap_step (iterR M.R n S) hsucc)

/-- Abstract RG confinement bookkeeping on `M.Action`: every `β > 0` reaches `W.OIR.ir.Basin` in
finitely many `M.R` steps and satisfies `0 < W.OIR.ir.sigma (W.model.S_W β)`. Applies to the
abstract carrier `M.Action`, not concrete `StatementsV3` Wilson expectations. -/
theorem abstract_rg_confinement_all_beta (W : SixSeamWitness) :
    ∀ (β : ℝ), 0 < β →
      (∃ (M_steps : ℕ), W.OIR.ir.Basin (iterR W.model.R M_steps (W.model.S_W β))) ∧
        0 < W.OIR.ir.sigma (W.model.S_W β) :=
  thm_tube_confinement_all_beta
    W.model.R W.model.S_W W.OIR.ir W.OT.tube W.OT.maxTubeSteps W.OT.span_bound
    W.OUV.beta0 W.OUV.mUV W.OUV.uv_entry W.OC.corridor_entry

/-- Abstract RG gap-pullback bookkeeping on `M.Action`: every `β > 0` satisfies
`0 < W.model.m0_lat (W.model.S_W β)`. Applies to the abstract carrier `M.Action`, not concrete
`StatementsV3` Wilson expectations. -/
theorem abstract_rg_gap_all_beta (W : SixSeamWitness) :
    ∀ (β : ℝ), 0 < β → 0 < W.model.m0_lat (W.model.S_W β) := by
  intro β hβ
  rcases (abstract_rg_confinement_all_beta W β hβ).1 with ⟨M_steps, hBasin⟩
  have hGapM : 0 < W.model.m0_lat (iterR W.model.R M_steps (W.model.S_W β)) :=
    W.OIR.m0_pos_on_basin (iterR W.model.R M_steps (W.model.S_W β)) hBasin
  exact pullback_gap_iterR W.model W.OGAP M_steps (W.model.S_W β) hGapM

end YMSpec

end
