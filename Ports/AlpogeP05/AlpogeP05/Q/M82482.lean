module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M82482.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/ValuationLeOne.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.Q.M17382  -- PORT: their `Q.M17382`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

variable {T s s' : ℕ} {Var : Type}

noncomputable def w687516 (n k : ℕ) : Fin n → F := Function.invFun w733006 k
lemma w042790 {n k} (h : k < 2 ^ n) : w733006 (w687516 n k) = k :=
  Function.invFun_eq ⟨finFunctionFinEquiv.symm ⟨k, h⟩, by simp [w733006]⟩

variable {l : ℕ} {K : Type}

lemma w674535 {q j : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j} * q ≤ #S + q := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  have := card_le_card_of_injOn (s := {p ∈ S | p % q = j} ×ˢ range q) (t := S ∪ Ioc (S.max' h) (S.max' h + q))
    (fun x => x.1 + x.2) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      have := S.le_max' _ (mem_filter.1 h1).1
      have := mem_range.1 h2
      beta_reduce
      refine mem_union.2 (or_iff_not_imp_right.2 fun h3 => hS _ (mem_filter.1 h1).1 _ (S.max'_mem h) _ (by omega) ?_)
      rw [mem_Ioc] at h3; omega) fun x hx y hy (e : x.1 + x.2 = y.1 + y.2) => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h3, h4⟩ := mem_product.1 hy
      have : x.2 = y.2 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel
        ((mem_filter.1 h1).2.trans (mem_filter.1 h3).2.symm) (congrArg (· % q) e)) (mem_range.1 h2) (mem_range.1 h4)
      exact Prod.ext (by omega) this
  simpa using this.trans (card_union_le _ _)

end Comp

end AlpogeP05  -- PORT: see the namespace line
