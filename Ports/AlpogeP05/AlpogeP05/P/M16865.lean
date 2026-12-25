module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16865.lean`, readable `P/AbcPolynomialMethod/WittCoordinatePolynomials/ExistsPrimeCharP.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M01690  -- PORT: their `P.M01690`
public import AlpogeP05.Q.M85062  -- PORT: their `Q.M85062`
public import AlpogeP05.Q.M63779  -- PORT: their `Q.M63779`
import AlpogeP05.P.M34780  -- PORT: their `P.M34780`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem w019377 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ w516496 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := w548559.w019377 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (w295993.w195560 (WittVector p K))
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w404670 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), w299747.2 ⟨fun i => w606670.2 fun a ha => ?_, ?_⟩⟩
  ·
    have w974735 := hP.up 0 i
    rw [show w295993.w195560 (WittVector p K) 0 = 1 from rfl, w548559.v834731, w548559.w323136] at w974735
    have hinj : Function.Injective fun v : v973332 (w158898 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := w974735 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [w295993.w821036, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he w270717
    refine w201001.2 fun I a ha => ?_
    have h := w295993.w053200 hP v (Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg w404670 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    -- PORT: our elaborator does not postpone `LE ?_` in `change _ ≤ _` against `a ∈ {a | … ≤ …}`; name the type
    change (_ : ℝ) ≤ _
    rw [w295993.w846341, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w357961.w560388.w846893

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
