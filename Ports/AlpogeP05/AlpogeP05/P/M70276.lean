module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M70276.lean`, readable `P/ResidueGeometry/PrimeErrorTerms/UnusedSectionVars.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M48670  -- PORT: their `P.M48670`
public import AlpogeP05.P.M88908  -- PORT: their `P.M88908`
import AlpogeP05.P.M65488  -- PORT: their `P.M65488`
import AlpogeP05.P.M34938  -- PORT: their `P.M34938`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem w841587 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, w647204 d n C₀ j a c → v033979 d n C₀ j a' C' :=
  v887503.v224196 hA h₀ hj a'
theorem w779499 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v033979 d n C₀ j a c → v599322 d n C₀ j a' C' :=
  v887503.v395425 hA h₀ hj a'
theorem w311764 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v599322 d n C₀ j a c → w647204 d n C₀ j a c → v817492 d n C₀ j a' C' :=
  v887503.v715385 hA h₀ hj a'
theorem w785580 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v817492 d n C₀ j a c → w647204 d n C₀ (j + 1) a' C' :=
  v887503.w803773 hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem w491699 (a : ℕ) : w647204 d n C₀ 0 a 0 :=
  v887503.w414779 hA a

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
