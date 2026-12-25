module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M48381.lean`, readable `P/Framework/ArakelovDegreeBounds/FiltrationHeights/RelBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M38654  -- PORT: their `P.M38654`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped ENNReal BigOperators
noncomputable section
namespace w357961
universe u

theorem w710691 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => v089970 W (Matrix.blockDiagonal t) x (k, j)) = v089970 W (t j) fun i => x (i, j) := by
  funext k
  simp [w830422, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem w029927 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (v361912 A).map (Matrix.blockDiagonal t) = v361912 fun j => (A j).map (t j) := by
  refine w998530 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact v089462.2 fun j => ⟨_, v089462.1 hx j, (w710691 t x j).symm⟩
  · choose x hx e using v089462.1 hy
    refine ⟨fun p => x p.2 p.1, v089462.2 hx, funext fun p => ?_⟩
    exact (congrFun (w710691 t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem w953800 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (v361912 B).v663963 (Matrix.blockDiagonal t) = v361912 fun j => (B j).v663963 (t j) :=
  w998530 fun x => by simp only [v205885, v089462, w710691]

omit [Fintype κ] in
theorem w893910 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => v089970 M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => v089970 M.W t x k) = ∑ i, v089970 M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [w830422]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end v747052.Sub

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open v747052 v747052.Sub

theorem w957219 (U : M.tov747052.Sub Unit) (V : J → M.tov747052.Sub Unit) {X : M.tov747052.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.w867298 fun _ => U]
  refine le_trans ?_ (M.w112482 (w051120 R (Prod.snd : Unit × J → J)) _ _)
  refine (M.w473026 (fun y hy => ?_) _).trans (M.w895721 _ ?_)
  · exact ⟨fun j => y ((), j), v998217.2 (v089462.1 hy), w120907 _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [w120907]
    exact v089462.2 (h x hx)
end w924590

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
