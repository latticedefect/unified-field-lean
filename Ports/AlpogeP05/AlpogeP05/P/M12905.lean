module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M12905.lean`, readable `P/Framework/PrimePowerFiltrations/AsymptoticGeometry/ExistsSubfieldOnePoint.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M13756  -- PORT: their `P.M13756`
import AlpogeP05.P.M63016  -- PORT: their `P.M63016`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {Γ : Type} [Group Γ]

theorem w774941 (a : w696799 Γ M) (V : M.F) (h : ∀ g, a.w392085 g V = V) :
    ∃ (N : w322504.{0} (w702044 p)) (d : w322504.w976979 M N) (V' : N.F) (b : w696799 Γ N), w322504.w344565 d V V' ∧
      (∀ g, b.w392085 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.w779923 ι S) = d.w779923 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        w530770 V (v812354 p C z s) ≤ ∑ v ∈ C, w530770 V (z v) → d.w392085 (v812354 p C z s) = v812354 p C (fun v => d.w392085 (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, w779923, w163620, fix, -⟩ := M.w733367 V (w138473.toF a) h
  exact ⟨N, _, V', w138473.w527711 b, w779923, fix, fun g ι _ S => (w163620 g ι S).symm, fun C z s hz =>
    w138473.w317264 C z s D U hD hz⟩
theorem w484135 (V : M.F) :
    ∃ (N : w322504.{0} (w702044 p)) (d : w322504.w976979 M N) (V' : N.F), w322504.w344565 d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        w530770 V (v812354 p C z s) ≤ ∑ v ∈ C, w530770 V (z v) → d.w392085 (v812354 p C z s) = v812354 p C (fun v => d.w392085 (z v)) s := by
  obtain ⟨N, d, V', -, w779923, -, -, bot⟩ := w774941 (w138473.w527711 (w322504.w696799.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', w779923, bot⟩

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
