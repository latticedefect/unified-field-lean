module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M37047.lean`, readable `P/Framework/TensorValuations/LabelSpaceGeometry/TensorValuationSpec.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M00506  -- PORT: their `P.M00506`
public import AlpogeP05.Q.M92097  -- PORT: their `Q.M92097`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology

namespace w357961

namespace v412880
variable {P : Type} (F : v412880 P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    v921748.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.v881741 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.w198251 y (F.g y + 1), F.g y + 1, id,
    F.w017687 y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.w094915 y h0, mul_div_cancel₀ _ h0.ne']

theorem v990159 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  w451774.w207321.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem w098123 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := v921748.w411689 (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.v866139 b c, F.v866139 e a]
  exact this

end v412880

end w357961

end AlpogeP05  -- PORT: see the namespace line
