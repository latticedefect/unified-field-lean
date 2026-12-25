module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M38440.lean`, readable `P/ResidueGeometry/AdaptedBases/MeasurableSpace.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M47387  -- PORT: their `P.M47387`
public import AlpogeP05.P.M25147  -- PORT: their `P.M25147`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory
noncomputable section
namespace w357961
variable {L : Type*} [w694147 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem w560912.w880964.w727204 {x x' : w560912 L} (h : w560912.w880964 x x') : w481926 {S | w560912.w911999 x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.w426676
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace w481926
variable (h : w481926 𝒟) (C : w420018 Ω L)

@[reducible] def w454229 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.w476128 ▸ h.bot, by rw [Set.compl_empty, C.w600719]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.w644102 fun i => (hE i).1]
      exact h.v763523 fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.w067334 fun i => (hE i).1.compl]
      exact h.v884146 fun i => (hE i).2.2

theorem w151324 {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (w807418 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.w454229 C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.w454229 C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.w644102 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.v763523 fun n => w807418 _

include h in
theorem w480638 {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (w807418 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  -- PORT: their `Measurable.of_eval` is our `measurable_pi_lambda` (the same implicit arguments, then the function)
  have w766448 : Measurable[h.w454229 C] g := @measurable_pi_lambda _ _ _ (h.w454229 C) _ g fun i =>
    h.w151324 C ((measurable_pi_apply i).comp hg) (up i) (w807418 i)
  exact (w766448 hF).2.1
end w481926

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
