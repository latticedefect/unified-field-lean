module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M64412.lean`, readable `P/Framework/PointHyperplaneModels/SL2Representations/IsMaxOrderIndexSet.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M84332  -- PORT: their `P.M84332`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701

section w850933
variable {k : Type} [Field k] {ι : Type}
def w555703 (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def w465446 (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def w698702 (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ := b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def w161648 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if w465446 l f g = 0 then a else min (a : ℤ) (2 * w698702 b (w555703 f g) (w465446 l f g) - a)
def w057002 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, w161648 (a v) (b v) (l v) f g - 2 * w555703 f g
def w203314 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := w057002 a N id id f g
open Classical in
def v455516 (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def w689577 (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (v455516 (f.coeff (w555703 f g)) (g.coeff (w555703 f g))) fun v => v455516 (f.eval v) (g.eval v)
def w912014 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → w203314 a N f' g' ≤ w203314 a N f g
end w850933

section Split
variable {k : Type} [Field k] {ι : Type}
def w590808 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, w465446 (l v) x y = 0 ∨ 2 * n v ≤ w698702 (b v) D (w465446 (l v) x y)
def w630136 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def w070878 (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
