module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M15542.lean`, readable `P/Framework/GaussianModelRealization/PlanarTensorFamilies/AddIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M92157  -- PORT: their `P.M92157`
public import AlpogeP05.Backport.Convert  -- PORT: their pin's `convert`, which closes instance equalities (AlpogeP05/Backport/Convert.lean)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.v174784.w323304

variable {C R A B : Type}

theorem w700361 (a : Tag C) : a.v480196.v480196 = a := by simp [Tag.v480196]

theorem w050601 (r : w879198 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.v388146.v388146.N b a m = r.N b a m := by
  rw [w141786.w703749, w141786.w703749, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact w700361 _

theorem w329312 {r : w879198 C R} {τ t₀ : R} (h : r.w173425 τ t₀) : r.v388146.w170130 τ t₀ := by
  intro ι κ _ _ b a m c
  rw [w141786.w703749, w141786.w703749]
  convert h (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem w838632 (e : v879065 A) (c : ℝ) : (e.up c).v388146 = e.v388146.up c := rfl

theorem w528092 (e : v879065 A) (c t : ℝ) : (e.up c).v563462 t = (e.v563462 t).up (t * c) := by
  simp only [v879065.up, v879065.v563462, mul_add]
  rfl

theorem w429633 (e : v879065 A) (s t : ℝ) : (e.v563462 s).v563462 t = e.v563462 (t * s) := by
  simp only [v879065.v563462, smul_smul, mul_assoc]

theorem w374550 (e : v879065 A) (f : v879065 B) (t : ℝ) : (e.mul f).v563462 t = (e.v563462 t).mul (f.v563462 t) := by
  simp only [v879065.v563462, v879065.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem w542204 (e : v879065 A) (f : v879065 B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [v879065.up, v879065.mul]
  congr 1
  ring

end w357961.v174784.w323304

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
