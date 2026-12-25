module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M27107.lean`, readable `P/Framework/BinaryFormFiltrations/SaturatedFamilies/TopHz.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M68084  -- PORT: their `P.M68084`
public import AlpogeP05.P.M77897  -- PORT: their `P.M77897`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143

section Lattice
variable {L : Type*} [w694147 L]

theorem w982359 {n n' z z' : w560912 L} (hn : w560912.w880964 n n') (hz : w560912.w880964 z z') (k : w560912.w746031 n n' z)
    (k' : w560912.w746031 n n' z') : w560912.w746031 z z' n ∧ w560912.w746031 z z' n' := by
  have h₁ := (hn.w584887 z).1 k
  have h₂ := (hn.w584887 z').1 k'
  have h₃ := hz.w572674 n
  have h₄ := hz.w572674 n'
  rw [hz.w584887, hz.w584887]
  rw [w044525 z n, w044525 z n'] at h₁
  rw [w044525 z' n, w044525 z' n'] at h₂
  constructor <;> linarith

theorem w631734 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [w919496.w391512 A B, w694147.w919790 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

variable [Infinite K]

theorem w749819 (x : w775528 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ w775528.w220534 Λ S) ≤ val (x ⊓ w775528.w220534 Λ A) + val (x ⊓ w775528.w220534 Λ B) :=
  le_of_tendsto_of_tendsto' (w775528.v691101 x (w775528.w220534 Λ S))
    ((w775528.v691101 x (w775528.w220534 Λ A)).add (w775528.v691101 x (w775528.w220534 Λ B))) h

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F F' : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w910729 (x : w775528 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (w500368 : w560912.w911999 c.z c.z' A) (w044747 : w560912.w911999 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ w775528.w220534 Λ S) = F (x ⊓ w775528.w220534 Λ A) ⊔ F (x ⊓ w775528.w220534 Λ B) :=
  w694147.w286926 F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (w749819 x fun t => w631734 (h t))
    (hAB.mono (hF.w647161 w500368 inf_le_right) (hF.w647161 w044747 inf_le_right))

theorem w329587 {n n' : M.F} (hn : w560912.w880964 n n') (hz : w560912.w746031 n n' c.z) (hz' : w560912.w746031 n n' c.z')
    {x : w775528 Λ M} (hx : ∀ t, w560912.w911999 n n' (x.1 t)) : w560912.w911999 n n' (F x) := by
  obtain ⟨k, k'⟩ := w982359 hn c.w224517 hz hz'
  refine (hn.w023243 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.w910729 x le_top le_top (hn.v538817 ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.w023243 _).1 (hx t) a ha
  rw [w775528.w070763, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.w647161 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.w647161 (k' (-a)) inf_le_right)))

end w746866

end w904492.w904143
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
