module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M29940.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/DistLePow.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M64211  -- PORT: their `P.M64211`
import AlpogeP05.P.M58648  -- PORT: their `P.M58648`
import AlpogeP05.P.M86073  -- PORT: their `P.M86073`
import AlpogeP05.P.M14695  -- PORT: their `P.M14695`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

private theorem w499501 {K : Set X} (h : w248633 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := w282220 u (proj K u) (proj K y) y
  have angle := (w158376 h y).2 _ (w441289 h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem w265641 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := w555814 x
theorem w837217 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (w901257 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := w885225 y n
theorem w820849 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : w063982 K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.w441289 S T _ (w441289 (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (w655158 (h.cc _) y mem) 2).trans (w499501 (h.cc S) y _)
theorem w561878 {γ : ℝ≥0 → X} {c : ℝ} (h : w375085 γ c) : w496661 (w427330 γ) := h.w472059
theorem w813468 {K : Set X} (h : w248633 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := w499501 h u y
theorem w042361 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (w901257 x n) (w901257 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := w260941 n
    have w570199 := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (w232291 _ _ _ _ hα).trans ?_
    linarith
theorem w134811 {K : Set X} (hK : w258758 K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    w901257 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (w260941 n)
theorem w724632 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (w901257 x n) = w901257 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w562676, w562676, w318740 hf _ _ (w260941 n), ih]
theorem w474567 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (w901257 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (w901257 x i) (x (i + 1)) ^ 2) :
    dist (w901257 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [w901257] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine w052058 n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (w860143 (w260941 n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end v767560

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
