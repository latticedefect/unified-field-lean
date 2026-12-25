module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M93477.lean`, readable `P/ResidueGeometry/PrimeErrorTerms/LeAddRightGood.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M68131  -- PORT: their `P.M68131`
public import AlpogeP05.P.M59450  -- PORT: their `P.M59450`
public import AlpogeP05.P.M62512  -- PORT: their `P.M62512`
public import AlpogeP05.P.M63347  -- PORT: their `P.M63347`
public import AlpogeP05.P.M22662  -- PORT: their `P.M22662`
public import AlpogeP05.P.M38226  -- PORT: their `P.M38226`
public import AlpogeP05.P.M61676  -- PORT: their `P.M61676`
public import AlpogeP05.P.M75410  -- PORT: their `P.M75410`
public import AlpogeP05.P.M40987  -- PORT: their `P.M40987`
public import AlpogeP05.P.M68977  -- PORT: their `P.M68977`
public import AlpogeP05.P.M32970  -- PORT: their `P.M32970`
public import AlpogeP05.P.M71132  -- PORT: their `P.M71132`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

def v232698.w454235 {R : w913560} (S : v232698 R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.v860484 (w220534 c)) :
    w370565 R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { tow678855 := S.v319415
    w260479 := S.w260479 hn
    good := S.v392561 hn
    w343230 := S.w833695
    S := S.w744042
    w210876 := S.w813241
    w118274 := S.w118274
    w992900 := S.w992900 a c
    w140549 := S.w140549
    w375343 := S.w375343
    w786942 := S.w786942 hac hc
    w166576 := S.w166576
    w803620 := S.v463399 h hc
    κ₁ := S.κ₁
    w413790 := S.w413790 hn }

end w357961.w075803

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
