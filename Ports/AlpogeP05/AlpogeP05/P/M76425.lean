module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M76425.lean`, readable `P/Framework/SubmoduleSystems/MeasuredSystems/OverValuationCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M03434  -- PORT: their `P.M03434`
public import AlpogeP05.P.M84607  -- PORT: their `P.M84607`
public import AlpogeP05.P.M93497  -- PORT: their `P.M93497`
import AlpogeP05.P.M68011  -- PORT: their `P.M68011`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w668624 (A B C : M.tov747052.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := w289466.w668624 M A B C
theorem w800780 (A B C : M.tov747052.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := w289466.w800780 M A B C
theorem w650781 (A B C : M.tov747052.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := w289466.w650781 M A B C
theorem w112482 (t : Matrix κ ι R) (A B : M.tov747052.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  w289466.w112482 M t A B
theorem w623030 (t : Matrix κ ι R) (A B : M.tov747052.Sub κ) : M.rel (A.v663963 t) (B.v663963 t) ≤ M.rel A B :=
  w289466.w623030 M t A B
end w924590
namespace w924590
variable {R : Type} [CommRing R]
theorem w188710 (M : w924590.{u} R) (h : M.v875870) : ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := w289466.w188710 M h
-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
def _root_.AlpogeP05.w357961.v747052.Hom.v527894 {M : v747052.{u} R} {N : w924590.{u} R} (φ : M.Hom N.tov747052) : Prop :=
  ∀ ι [Fintype ι] (B : N.tov747052.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem v875870.w645728 {M : w924590.{u} R} (h : M.v875870) {ι : Type} [Fintype ι]
    (A : ℕ → M.tov747052.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (w289466.w645728 h (w289466.v293805.2 hA)).imp fun _ => w289466.w373976.1
theorem w706256 {M : w924590.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.tov747052.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.v875870 :=
  w289466.w706256 fun ι _ A hA => (h ι A (w289466.v293805.1 hA)).imp fun _ => w289466.w373976.2
-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
theorem _root_.AlpogeP05.w357961.v747052.Hom.v527894.v973109 {M : v747052.{u} R} {N P : w961244.{u} R} {φ : M.Hom N.tov747052}
    (hφ : v747052.Hom.v527894 (N := N.tow924590) φ) (ψ : M.Hom P.tov747052) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tov747052.Hom P.tov747052, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := w289466.v230108 hφ h
theorem w624539 (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.tov747052.w775052)
    (A : M.tov747052.Sub ι) (B : M.tov747052.Sub κ) : M.rel (A.w499642 t ⊔ B) B = M.rel A (B.w747238 t) :=
  (w289466.w899563 M _ B).trans (w289466.w879838 M t A B)
theorem w985842 (M : w924590.{u} R) {ι : Type} [Fintype ι] (f : M.tov747052.w775052) (A B : M.tov747052.Sub ι) :
    M.rel (A.v945542 f ⊔ B) B = M.rel A (B.w884235 f) :=
  (w289466.w899563 M _ B).trans (w289466.w556302 M f A B)
theorem w867298 (M : w924590.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.tov747052.Sub ι) :
    M.rel (v747052.Sub.v361912 A) (v747052.Sub.v361912 B) = ∑ j, M.rel (A j) (B j) := w289466.w867298 M A B
theorem w372884 (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.tov747052.Sub κ) :
    M.rel (A.w581994 ι) (B.w581994 ι) = Fintype.card ι * M.rel A B := w289466.w372884 M A B
theorem w581068 (M : w924590.{u} R) :
    ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052), v747052.Hom.v527894 (N := N.tow924590) φ ∧
      ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := w289466.w149056 M
theorem w149056 (M : w924590.{u} R) : ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.w581068
  ⟨N, φ, h.2⟩
end w924590

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
