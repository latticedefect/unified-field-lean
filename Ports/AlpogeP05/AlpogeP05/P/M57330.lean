module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M57330.lean`, readable `P/Framework/SubmoduleSystems/L2Filtrations/OnePointPartialOrder.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M74262  -- PORT: their `P.M74262`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] (Λ : w143928 K) {M : w322504.{0} K}

def w657597.at (𝔟 : w657597 M) (Λ : w143928 K) (f : ℕ) : OnePoint K → M.Sub Unit := fun s => 𝔟.v892529 (v749107 (Λ.v485831 f s))
def w623087 (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : w657597 M) (ε : ℝ) : Prop :=
  𝔟.w015542 ∧ ∀ s, w919496.v560712 (x s) (𝔟.at Λ f s) ≤ ε
def w738137 (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, w623087 Λ x f 𝔟 ε
def w775528 (Λ : w143928 K) (M : w322504.{0} K) : Type := {x : OnePoint K → M.Sub Unit // w738137 Λ x}

namespace w775528
variable {Λ}
instance : PartialOrder (w775528 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : w775528 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y := Subtype.ext (funext h)
theorem w708718 {𝔟 : w657597 M} (h : 𝔟.w015542) (f : ℕ) : w738137 Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [w919496.v560712, hε.le]⟩
def gen (Λ : w143928 K) (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : w775528 Λ M := ⟨_, w708718 h f⟩
def v857391 (x : w775528 Λ M) : ℝ := w322504.w553964 (x.1 OnePoint.infty)
def v201174 (x : w775528 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : w657597 M) (_ : w623087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.v201174 / Λ.Q f)
-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
def _root_.AlpogeP05.w357961.w904492.w657597.w407179 (𝔟 : w657597 M) (Λ : w143928 K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) / Λ.Q f
end w775528
end w904492
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
