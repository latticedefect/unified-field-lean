module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M46456.lean`, readable `P/AbcPolynomialMethod/PrimitiveElementConstants/MatrixIndepConditionFilterPrimesData.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M57832  -- PORT: their `P.M57832`
public import AlpogeP05.P.M63347  -- PORT: their `P.M63347`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

structure v818032 (X : w213904) (R : w913560) extends v232698 R where
  exact : ∀ᶠ p in R.w113581, X p.2 (A.res p.2) R.n (ζ p) (w374330 p.1)
  normal : ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) a,
    w369767 (fun ω α => E α ω) →
      (ζ p E a).v008408 = ProbabilityTheory.gaussianReal 0 (w903466.w225675 (ζ p E a) ^ 2).toNNReal

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
