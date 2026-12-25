module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M24562.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/RepresentsColumnFunctional.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M53727  -- PORT: their `P.M53727`
public import AlpogeP05.P.M69452  -- PORT: their `P.M69452`
public import AlpogeP05.P.M09732  -- PORT: their `P.M09732`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

variable {N : Type} [w855532 N] [DecidableEq N]

structure w915910 (N : Type) [w855532 N] [DecidableEq N] where
  M : w322504.{0} ℚ
  mass : M.v296260 = 1
  F : w142571 N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 N) (a : κ → ℝ)
    (g : Equiv.Perm (v257026 N)), (∀ i, (x i).v887503) → w663204 g →
    w322504.w553964 (w104239 v fun i => (F ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (F (x i)).step (a i))
  normal : w159699 w142571.v887503 F
  add : ∀ (I I' : Finset N) (x x' : w142571 N), x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : w313321 w142571.v887503 F
  Δ : ℕ → w473935 N
  w071617 : w988133 w142571.v887503 (w445076 F) Δ

def v827334.w879574 (m : v827334) : w915910 w656522 :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.w071617⟩

structure v208099 (Q : w142571 N → Prop) (J : w473935 N) (M : w322504.{0} ℚ) (F : w142571 N → M.F) : Prop where
  mass : M.v296260 = 1
  zero : F w142571.v665726 = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q → w445076 F s = J s

def w437487 {K : Type} [Field K] {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def w647159 {K : Type} [Field K] {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
