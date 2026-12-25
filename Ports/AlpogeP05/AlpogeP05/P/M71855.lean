module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M71855.lean`, readable `P/Framework/GaussianModelRealization/FlatEvaluations/MoveHcolsMatrix.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M81527  -- PORT: their `P.M81527`
public import AlpogeP05.P.M69998  -- PORT: their `P.M69998`
public import AlpogeP05.P.M15269  -- PORT: their `P.M15269`
public import AlpogeP05.P.M74161  -- PORT: their `P.M74161`
public import AlpogeP05.P.M56179  -- PORT: their `P.M56179`
public import AlpogeP05.P.M65924  -- PORT: their `P.M65924`
public import AlpogeP05.Backport.Convert  -- PORT: their pin's `convert`, which closes instance equalities (AlpogeP05/Backport/Convert.lean)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w786512 (F : Flat) (hF : F.w735106) : Nonempty (w525525 F) := by
  obtain ⟨r, hr, hs⟩ := w728565 F
  have h0 : w333854 r := ⟨hs, hr.move, hr.v113546, hr.add⟩
  obtain ⟨ρ⟩ := r.w273739
  obtain ⟨m⟩ := h0.w936078 ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (w778730 r I I') := fun _ _ hd => w752943 hF hr h0 hd
  refine ⟨⟨m.W.N, h0.v296260 m, m.F, h0.w632427 m, h0.v666667 m, h0.add' m, w903551 h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E w573381
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have w513829 := w517162 h0 m w.A s ⟨fun i => ⟨(w573381.1 i).1, (w573381.1 i).2.1⟩, w573381.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => w926334 (w819932 F.tov412880 (w420562 E j L)) s I j L) v706521
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (w072078 r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [w926334]
    · have := ((hr.w158275 hF s I E w573381 (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold w926334; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ), w926334 (w819932 F.tov412880 (w420562 E j L)) s I j L ∈ U := by
    filter_upwards [inner, w513829 (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
