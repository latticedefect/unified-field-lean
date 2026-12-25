module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M68204.lean`, readable `P/GaussianGeometryEstimates/Ultralimits/ExistsValuationSubringInf.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M60457  -- PORT: their `P.M60457`
import AlpogeP05.P.M97878  -- PORT: their `P.M97878`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)

private theorem w951555 {u : ℕ → ℕ} (h : (v921748.inf u).v364617 R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.v115716 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.v115716 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.w427555, (w913560.v860484.w457222 h.2.1).1.eventually_const_lt (half_lt_self pos),
    w913560.w508728.eventually_gt_atTop 0] with i hi w463900 w513829
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ w513829] at w463900
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [v921748.u] at w463900
  linarith

theorem w170206 (u : ℕ → ℕ) : ∃ v : S.w537143, (v921748.inf u).v364617 R → v.v602443 ∧ w681553 u v := by
  by_cases h : (v921748.inf u).v364617 R
  · obtain ⟨P⟩ := S.d.w740009 R.U R.hU u S.lam (S.w838450.mono_left R.hU) (S.w951555 h)
    obtain ⟨ι, hι, w219048, val⟩ := w505266 P
    exact ⟨w396198 P ι, fun _ => ⟨w452220 hι w219048 val, w440124 hι val⟩⟩
  · let : v767560 PUnit := { w323410 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul w675311 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, w427330 := fun _ _ => 0 }, fun h' => absurd h' h⟩
end v232698

end w357961.w075803

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
