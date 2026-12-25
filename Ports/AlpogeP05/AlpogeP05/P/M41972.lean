module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M41972.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/DistEqShift.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M56139  -- PORT: their `P.M56139`
public import AlpogeZeros.PortShim  -- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w529494
variable {L : Type*} [Lattice L] [w529494 L]

private theorem w038985 (F H : v887503 L) :
    IntegrableOn (fun β => val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (w282760 F H) (Ioi (-0)) := by rw [neg_zero]; exact w119537 F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : w529494.shift β (w529494.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, w535229]
  dsimp only
  rw [w282760, ← w413175 β, back, w919496.rel, inf_comm]

theorem w676761 (F H H' : v887503 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : v887503 L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ w529494.shift β F.pt)) (Ioi 0) :=
    fun H => w119537 H F
  have e₁ : EqOn (fun β => (val (w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt)) -
      (val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt)))
      (fun β => val (H.pt ⊓ w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ w529494.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ w529494.shift β F.pt)))
      (fun β => val (H.pt ⊓ w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((w038985 F H').sub (w038985 F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (w038985 F H') (w038985 F H), integral_sub (high H') (high H), sub_div,
    w704993, w704993]
  ring

end v887503
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
