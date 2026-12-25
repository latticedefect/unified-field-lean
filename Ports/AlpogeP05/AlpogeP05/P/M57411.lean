-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M57411.lean`, readable `P/AbcPolynomialMethod/AbcNullCertificates/SubmoduleSubgroupEquiv.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M63488  -- PORT: their `P.M63488`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w439130.A
open w439130.v896959

theorem w705033 : w822858 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = w355979 m * (l + s + 1) + w354531 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : w500368 d r s l m κ = 100 * (Q * X) := by rw [w500368, hX, hQ]; ring
  have hK : w932453 r s l m = 36 * (r ^ 4 * (w355979 m * (l + s))) := by rw [w932453]; ring
  have hG : κ + 1 ≤ w354531 d κ (d + 1) := by
    rw [w354531]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : w354531 d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have w367731 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have w777271 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w802026 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have w216735 : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have w056727 : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : w355979 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have w552198 : r ^ 4 * (w355979 m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ w802026)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end w439130.A

end AlpogeP05  -- PORT: see the namespace line
