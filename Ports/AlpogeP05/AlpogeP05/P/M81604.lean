module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M81604.lean`, readable `P/Framework/PointHyperplaneModels/SL2Representations/SubBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M90152  -- PORT: their `P.M90152`
public import AlpogeP05.P.M33961  -- PORT: their `P.M33961`
import AlpogeP05.P.M05655  -- PORT: their `P.M05655`
import AlpogeP05.P.M54098  -- PORT: their `P.M54098`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem w182691.w161648 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) (G : w067741 M)
    (hG : ∀ i : ℤ, G.v494659 i = (L (0 : K)).step (i / p ^ j) ∧ G.v269580 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).v945542 (G.v688623 (w615494 K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have w224517 : w560912.w880964 (L (0 : K)) (L OnePoint.infty) :=
    w072085.w291200 (K := K) p ▸ hL.w224517 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).v008408 {a} = 0 := w072085.w291200 (K := K) p ▸ ha (0 : ZMod p)
  let S : w072085.w342987 M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => w322504.w347271 w224517 (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.w161648 p rfl ha₀ (v := (1, 1)) (by simp) (w072085.w348189 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem w583481 (G : w067741 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K 1 1 n)) ≤ P (j - n) :=
  ⟨w072085.w538411 G anti h, w072085.w073761 G h⟩
end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
