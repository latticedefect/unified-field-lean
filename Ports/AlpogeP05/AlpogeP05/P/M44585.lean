module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M44585.lean`, readable `P/Framework/SubmoduleSystems/L2Filtrations/TopComapBoundConstData.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M53332  -- PORT: their `P.M53332`
public import AlpogeP05.P.M10674  -- PORT: their `P.M10674`
import AlpogeP05.P.M68411  -- PORT: their `P.M68411`
public import AlpogeZeros.PortShim  -- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
theorem v257266 : v767560 (w560912 L) := w927665.v257266
instance : v767560 (w560912 L) := v257266
theorem w955736 (x : w560912 L) : v563462 1 x = x := by ext a; simp [w994537]
theorem w374550 (s t : ℝ≥0) (x : w560912 L) : v563462 (s * t) x = v563462 s (v563462 t x) := w927665.w374550 s t x
theorem w276333 (x : w560912 L) : v563462 0 x = const 0 := by ext a; simp [w994537]
theorem w352072 (t : ℝ≥0) (x y : w560912 L) : dist (v563462 t x) (v563462 t y) = t * dist x y := w927665.w352072 t x y
theorem w731190 (s t : ℝ≥0) (x : w560912 L) :
    dist (v563462 s x) (v563462 t x) = |(s:ℝ) - t| * dist x (const 0) := w927665.w731190 s t x
instance : w903466 (w560912 L) where
  zero := const 0
  smul := v563462
  one_smul := w955736
  mul_smul := w374550
  zero_smul' := w276333
  w889043 := w352072
  w373261 := w731190
theorem v974325 : (0 : w560912 L) = const 0 := rfl
theorem v050755 (t : ℝ≥0) (x : w560912 L) : t • x = v563462 t x := rfl
theorem w767154 (a : ℝ) : (0 : w560912 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem w927538 {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open w903466
def w880964 (x x' : w560912 L) : Prop := x ⊞₂ x' = 0
def w911999 (x x' : w560912 L) (S : L) : Prop := w530770 (v777704 S) x + w530770 (v777704 S) x' = 0
def w746031 (x x' z : w560912 L) : Prop := ∀ a, w911999 x x' (z.step a)
structure w469112 {J : Type} (x x' : J → w560912 L) : Prop where
  w224517 : ∀ j, w880964 (x j) (x' j)
  w990904 : ∀ i j, w746031 (x i) (x' i) (x j) ∧ w746031 (x i) (x' i) (x' j)
end w560912

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
