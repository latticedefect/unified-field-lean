module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M18360.lean`, readable `P/Framework/ArakelovDegreeBounds/FiltrationHeights/SubInfBotEq.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M96269  -- PORT: their `P.M96269`
public import AlpogeP05.P.M60539  -- PORT: their `P.M60539`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w423731 (e : κ ≃ ι) (X : M.Sub κ) : w553964 (M := M) (X.v663963 (w996693 R e)) = w553964 X := by
  rw [w361357 (w996693 R e)]
  have h₁ : (X.v663963 (w996693 R e)).map (w996693 R e) = X := w998530 fun y => by
    simp only [w708436, w336600]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.v663963 (w996693 R e) ⊓ v747052.Sub.v663963 (w996693 R e) ⊥ = ⊥ := bot_unique fun x hx => v860310.2 <| by
    have : x ∘ e = 0 := v860310.1 (w336600.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, w629957, add_zero]

omit [Fintype κ] in
theorem w487361 [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem w669972 {t : Matrix κ ι R} (h : v747052.Sub.v663963 (M := M.tov747052) t ⊥ = ⊥) (A : M.Sub ι) :
    w553964 (M := M) (A.map t) = w553964 A := by
  rw [w361357 t A, h, inf_bot_eq, w629957, add_zero]

end w322504
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
