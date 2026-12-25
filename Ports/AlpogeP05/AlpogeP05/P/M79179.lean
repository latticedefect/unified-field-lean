module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M79179.lean`, readable `P/Framework/PrimePowerFiltrations/AsymptoticGeometry/GaussianGeometryIsDense.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M28661  -- PORT: their `P.M28661`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ
  w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace w080701
variable {K : Type} [Field K] (W : w058570 K) {Γ Δ : Type}

theorem w027568 : ∀ (g : w328301) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y := W.w527087
instance : SMulCommClass w328301 ℝ≥0 W.M.F := ⟨w027568 W⟩

def w851296 (Z : w131897 → Γ) : W.M.F := W.F (w142571.F (Setoid.ker Z))
def w457746 (I : Finset v642603) : W.M.F := W.F (w142571.w747705 ⊤ I)
def w036615.top (B : w036615) : W.M.F := W.F (w142571.F B.v910903)
def w036615.v480196 (B : w036615) : W.M.F := B.g • w457746 W B.I
def w850409 (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.w056596 W.v160903 Unit
def w516530 (I : Finset v642603) : Set (W.M.Sub Unit) := {U | ∃ I', Disjoint I I' ∧ U ∈ w127576 w142571.v818032 W.F I'}
def w788341 (I : Finset v642603) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop := S ∈ W.M.w056596 (w516530 W I) ι
def w117804 (I : Finset v642603) (y : W.M.F) : Prop := ∀ t, w788341 W I (y.step t)
def w036615.w932892 (B : w036615) (y : W.M.F) : Prop := w117804 W B.I (B.g⁻¹ • y)
def w523772 {L : Type} [w694147 L] (x : w560912 L) : Prop := ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.v008408 ∧
  ∫ t, t ^ (2 * k) ∂x.v008408 ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * w225675 x ^ (2 * k)

end w080701
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
