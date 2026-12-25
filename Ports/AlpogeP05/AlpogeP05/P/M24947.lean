module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M24947.lean`, readable `P/ResidueGeometry/UnipotentAveraging/InjectiveData.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M36315  -- PORT: their `P.M36315`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} [Fintype ι]

theorem w555958 (a : K) : w904492.w004295 (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem w734484 (a : K) : (w904492.w004295 (a : OnePoint K)).det ≠ 0 := by simp [w555958]
theorem w318072 {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    w904492.w004295 (c v : OnePoint K) 0 0 * w904492.w004295 (c w : OnePoint K) 0 1 ≠
      w904492.w004295 (c v : OnePoint K) 0 1 * w904492.w004295 (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [w555958] using (h.ne hvw).symm
theorem w211319 (U : M.Sub Unit) : w904492.w327685 (w560912.v777704 U : M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num), w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]
def w609962 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : w904492.v999155 M k where
  g v := w904492.w004295 (c v : OnePoint K)
  det v := w734484 (c v)
  w560302 := w318072 h
  z v := w560912.v777704 (U v)
  R _ := 1
  int v := w211319 (U v)
def w582719 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def w784210 (hM : M.v296260 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((w609962 (ν ∘ σ) h fun v => w582719 ϑ r (z (σ v)) v).h hM).v892529 (s, 1)).v933416 (-(r * ϑ))
  else 0
open Classical in
def w180564 (hM : M.v296260 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((w609962 (ν ∘ σ) h fun v => w582719 ϑ r (z (σ v)) v).h hM).v201174
  else 0

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
