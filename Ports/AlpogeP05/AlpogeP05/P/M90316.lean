module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M90316.lean`, readable `P/Framework/PrimePowerFiltrations/StableGLAndDigitModels/MatrixIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M13756  -- PORT: their `P.M13756`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem w630676 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v
theorem w089869 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (v343061 (K := w702044 p) p), P (Function.invFun (v343061 p) w) := fun w hw => by
  obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hw
  rw [w630676]
  exact h v w573381
theorem w996528 (h : ∀ v ∈ C, z v = z' v) (s) : v812354 p C z s = v812354 p C z' s := w771558 p _ _ _ _ (w089869 h)
theorem w516692 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  simpa only [v812354, Finset.sum_map, w630676] using
    w269580 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) u
theorem w158315 (z : OnePoint (ZMod p) → M.F) (s) : v812354 p ∅ z s = 0 :=
  w196176.1 (le_antisymm (w575052 p _ _ _) (w603083 _))
theorem w929056 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : v812354 p C z s = z a := by
  rw [v812354, w144377 p _ _ (N := {v343061 p a}) (by simpa using ha), w077843, w630676]
  intro w hw w713276
  obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hw
  rw [w630676]
  exact h0 v w573381 fun e => w713276 (by simp [e])

variable {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ C, w560912.w746031 n n' (z v))
include hn hk
theorem w028698 (s) : w560912.w746031 n n' (v812354 p C z s) := w275538 p _ _ _ hn (w089869 hk)
theorem w476190 (c : ℝ≥0) (s) : v812354 p C (fun v => z v ⊞₂ c • n) s = v812354 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [v812354, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    w406516 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) hn (w089869 hk) fun _ => c
theorem w494516 (s) : w530770 n (v812354 p C z s) = ∑ v ∈ C, w530770 n (z v) := by
  have h₁ := w516692 C z s n
  have h₂ := w516692 C z s n'
  have h₃ := (hn.w584887 _).1 (w028698 hn hk s)
  have h₄ : ∑ v ∈ C, w530770 (z v) n + ∑ v ∈ C, w530770 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v w573381 => (hn.w584887 _).1 (hk v w573381)
  simp only [w044525 n]
  linarith

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
