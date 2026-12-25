module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M21843.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/SubUZero.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M52620  -- PORT: their `P.M52620`
public import AlpogeP05.P.M47425  -- PORT: their `P.M47425`
public import AlpogeP05.P.M54380  -- PORT: their `P.M54380`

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

structure w733841 (Q : w142571 N → Prop) (f : w473935 N) where
  T : v556251
  U : w142571 N → T.Sub Unit
  U_zero : U w142571.v665726 = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.tow738040.v893965 fun p : {x // Q x} × ℝ => T.w857491 p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q →
    T.tow738040.w907786 (v747052.Sub.v814383 s.v fun i => T.w857491 (-s.β i) (U (s.x i))) = f s

structure v354363 (Q : w142571 N → Prop) (J f : w473935 N) : Prop where
  w727006 : v602443 Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q → f s ≤ J s

variable {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N}
theorem w887255.v586620 (h : w887255 Q J Δ) : v354363 Q J J := ⟨h.w727006, fun _ _ => le_rfl⟩
theorem w887255.w025881 (h : w887255 Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : v354363 Q J (Δ ℓ) :=
  ⟨h.w071617.w727006 ℓ hℓ, h.w071617.le ℓ hℓ⟩

def w478303 (Q : w142571 N → Prop) (f : w473935 N) : Prop :=
  ∀ (I : Finset N) (x x' : w142571 N) (ϑ : ℝ), Q x → Q x' → w142571.w882850 I x x' →
    f (w911996.v908891 x x' ϑ) = ϑ + w480239 (w142571.w368385 I x x') ϑ

namespace w733841
variable (R : w733841 Q f)
def w025756 (x : w142571 N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.w857491 (Real.exp t * β) (R.U (x.v563462 (Real.exp t)))
def w617739 (x : w142571 N) (β : ℝ) : R.T.Sub Unit := R.T.w891779 (Set.range (R.w025756 x β))
def w752587 {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : w911996 N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  v747052.Sub.v814383 s.v fun i => R.w617739 (s.x i) (b - s.β i)

end w733841

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
