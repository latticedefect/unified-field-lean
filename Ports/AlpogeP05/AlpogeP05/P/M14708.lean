module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M14708.lean`, readable `P/Framework/GaussianModelRealization/TaggedFunctionalRealization/ComapSubmodule.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M28216  -- PORT: their `P.M28216`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w229177
open v747052 v747052.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : w141786 C R}
  {ι κ κ' μ ν ν' w568087 : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype w568087]

section one
variable (ρ : w256928 r)

theorem w022303 (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [w256928.high, w256928.low, ← w704815, ← w264848, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem w955926 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := w022303 ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [w256928.high, w256928.low, one] using h

theorem w983541 {M : w924590.{0} ℚ} (X P P' : M.tov747052.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.w961613, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.w961613, M.w961613]

theorem w902237 (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (w270753 q (ρ.U ∘ a) ⊓ w581994 p (ρ.K ∘ b)) (w581994 p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, w310298, w983541]

theorem w592097 (b₀ : w568087 → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).v663963 m = w581994 (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × w568087 → w568087)) :=
  w357087 m _
end one

variable (ρ : w256928 r) (ρ' : w256928 r') (b₀ : w568087 → R)

inductive w897359 : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      w897359 (w270753 q (ρ.U ∘ a) ⊓ w581994 p (ρ.K ∘ b)) (w270753 q (ρ'.U ∘ a) ⊓ w581994 p (ρ'.K ∘ b))

inductive v645707 : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : w897359 ρ ρ' X X') (m : Matrix μ ν ℚ) :
      v645707 (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem w897359.w530411 {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : w897359 ρ ρ' X X')
    (h' : w897359 ρ ρ' Y Y') : w897359 ρ ρ' (X.w530411 Y) (X'.w530411 Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, w080780, w379614, w353628] using
    w897359.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem w897359.w392535 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : w897359 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    w897359 ρ ρ' (X ⊓ w581994 p' (ρ.K ∘ b')) (X' ⊓ w581994 p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, w310298, inf_assoc] using
    w897359.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace v645707
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem v479243 (hA : v645707 ρ ρ' b₀ A A') (hB : v645707 ρ ρ' b₀ B B') : v645707 ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [w182493, ← sup_sup_distrib_right] using v645707.mk (b₀ := b₀) (h.w530411 h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : v645707 ρ ρ' b₀ A A') :
    v645707 ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.v732127, Sub.v708928, sup_assoc, sup_eq_right.2 (w458927 t _)] using
    v645707.mk (b₀ := b₀) h (t * m)

theorem v663963 (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : v645707 ρ ρ' b₀ A A')
    (hB : v645707 ρ ρ' b₀ B B') : v645707 ρ ρ' b₀ (A ⊓ B.v663963 t) (A' ⊓ B'.v663963 t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [w021342, w021342, w592097, w592097]
  exact .mk ((h.w530411 h').w392535 _ _) _

theorem v467638 (hA : v645707 ρ ρ' b₀ A A') (hB : v645707 ρ ρ' b₀ B B') : v645707 ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [w814341] using hA.v663963 1 hB

theorem w671802 (hA : v645707 ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end v645707

theorem w897359.w306537 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : w897359 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (w581994 p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (w902237 ρ a b b' q p p').le)

theorem v645707.w306537 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : v645707 ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, w592097]
  exact h.w306537 _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem w897359.v557380 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : w897359 ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (w581994 p' (ρ'.K ∘ b')) = c * ρ.M.rel X (w581994 p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [w902237, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, w902237]

theorem v645707.w137859 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : v645707 ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, w592097, w592097]
  exact h.v557380 hN _ _

theorem v645707.v557380 {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : v645707 ρ ρ' b₀ A A') (hB : v645707 ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.v479243 hB).w137859 hN
  rw [ρ.M.rel_add hB.w671802.1 le_sup_right, ρ'.M.rel_add hB.w671802.2 le_sup_right, hB.w137859 hN, mul_add,
    ρ.M.w899563, ρ'.M.w899563] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.w306537)).1 h

end w357961.v174784.w229177

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
