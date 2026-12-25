-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M38318.lean`, readable `P/AbcPolynomialMethod/NullSpaceVanishing/DepCharP.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M35199  -- PORT: their `P.M35199`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def w171972 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], w424983 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w424983 d n M) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ'

def w106873 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → w714063 l M ≤ w714063 l' M') ∧
  ∀ l M, w714063 l M ≤ (8 * M + 8) ^ (3 ^ l)

end w439130.w949381

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
