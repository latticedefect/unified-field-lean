module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M64527.lean`, readable `P/Framework/TensorValuations/LabelSpaceGeometry/ComapSubmoduleIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M00329  -- PORT: their `P.M00329`
import AlpogeP05.P.M78498  -- PORT: their `P.M78498`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology

namespace w357961

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : v412880 P} {O : w724855} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem v412880.v974137.w305413 (hF : F.v974137 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.v974137 O ∧ G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact w417094.v232698.w298382 ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem v412880.w402295 {P Z Ω : Type} [Fintype Ω] (F : v412880 P) (O : w724855) (hF : F.v974137 O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.v974137 O ∧ G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (v651840.w162646 F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : v651840.w727695 w fun G => G.v974137 O :=
    ⟨fun f h => v412880.v974137.v663963 h f, fun F σ h => v412880.v974137.w305413 h hw hw1 σ⟩
  exact (fin.v006164 F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end w357961

end AlpogeP05  -- PORT: see the namespace line
