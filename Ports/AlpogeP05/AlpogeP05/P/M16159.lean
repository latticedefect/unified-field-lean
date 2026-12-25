module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16159.lean`, readable `P/Framework/PrimePowerFiltrations/StableGLAndDigitModels/ZModOnePoint.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M73510  -- PORT: their `P.M73510`
public import AlpogeP05.P.M12905  -- PORT: their `P.M12905`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w075987 (W : w630197 p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) : W.M.F :=
  w381257 Finset.univ fun α => w532075 W n (E α)
def v957874 {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → w131897 → R) : w131897 → R := fun ω => ∑ α, a α * E α ω
def w020511 {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → ZMod p :=
  v957874 (fun α => w117678 p 0 (a α)) fun α => w117678 p i ∘ E α
def w501155 {n : ℕ} (q y : w583508 W n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (w339665 E₁ E₂ s) ⊞₂ y (w734374 E₁ E₂ s)
def w685730 (D : v873289 W) (η l : ℝ) (j : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) : W.M.F :=
  (w744239 D η l j).up (j + 1) E₁ ⊞₂ (w744239 D η l j).up (j + 1) E₂
def w551518 (D : v873289 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  v812354 p C (fun v => D.w173384 (γ * (1 - w609296 η l)) (w339665 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂) v)) s ⊞₂
    v812354 p C (fun v => D.w173384 (γ * w609296 η l) (w339665 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂) v)) s

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
