module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M14729.lean`, readable `P/Framework/BinaryFormFiltrations/LocalConditionsAtPoints/RangeEqMul.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M30052  -- PORT: their `P.M30052`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w363058 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem w777085 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem w431374 {x : M.F} {R : ℕ} (h : w327685 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem w691524 {x : M.F} {c : ℕ} (h : w327685 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.v296260 - w553964 (x.step (c - j))) = w418327 x c := by
  rw [Finset.sum_sub_distrib, ← h.w499633, w418327]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem w341255 {x : M.F} {c : ℕ} (h : w327685 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.v296260 - w553964 (x.step (c - j))) = w287016 x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * w553964 (x.step (c - j)) =
      (2 * c - 1) * (x.v463997 + c * M.v296260) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * w553964 (x.step (c - j)) := by
    rw [h.w499633, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [w287016, h.w803044, e, w777085]
  push_cast
  ring

theorem w683273 {x : M.F} {c : ℕ} (h : w327685 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.v296260 - w553964 (x.step (c - j))) =
      q * w418327 x c - w287016 x c := by
  rw [w363058, ← w691524 h, ← w341255 h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [w431374 h (by linarith), w322504.v296260, sub_self, mul_zero]

end w097391
end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
