module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16614.lean`, readable `P/Framework/PointHyperplaneModels/ProjectiveLineConfigurations/BotIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M41336  -- PORT: their `P.M41336`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w388037
open w903466 w904492

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] {α : Type*} {l : Filter α}

theorem w823548 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem w279163 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (w903466.v984805.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem w369078 [v767560 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (w327532.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem w460202 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (w077985 p)

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w374423 {M' : w322504.{0} K} (d : w322504.w976979 M M') {z : M.F} {R : ℕ} (h : w327685 z R) :
    w327685 (d.w392085 z) R :=
  ⟨fun a => congrArg (d.w779923 Unit) (h.1 a), (congrArg (d.w779923 Unit) h.2.1).trans (d.w572680 Unit),
    (congrArg (d.w779923 Unit) h.2.2).trans (w560912.w309117 _ (d.w554937 Unit))⟩

end w357961.w080701.w388037

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
