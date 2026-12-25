import Vendor.Whole.Dec25.HurwitzWalk.Shapes
import Vendor.Whole.Dec24.SpectralShtuka.SpectralJoins

/-!
# The Hurwitz walk, W3b: `RamanujanAtTwo` is the local Riemann hypothesis of the eigenforms

**Used by name.** `Shapes.lean`: `ramanujanAtTwo_iff_sq`. From `Vendor/Whole/Dec24/SpectralShtuka/SpectralJoins.lean`:
`RH.SpectralShtuka.conj_inv_ratio_iff_local_rh` (conjugation inverts the Satake ratio iff every zero of
`1 − a p^{−s} + p p^{−2s}` is on `Re s = ½`) and `RH.SpectralShtuka.conj_inv_ratio_iff` (iff `a² ≤ 4p`): the two steps of
`RH.SpectralShtuka.local_rh_iff_sq` (`SpectralLevels.lean`), taken here from `SpectralJoins` because importing
`SpectralLevels` beside the Eichler modules passed the 10 GB guard. `RH.PhotonRenorm.heckePoly`
(`Definitions/Def_RH_PhotonRenorm_HeckePoly.lean`).

**Here (new).** **`ramanujanAtTwo_iff_local_rh`**: at a prime `p`, `RamanujanAtTwo n p` holds exactly when for every
invariant eigenvalue `λ` every zero of the normalized local factor `1 − (λ/p^{n/2}) p^{−s} + p p^{−2s}` lies on
`Re s = ½`: the shape of `RH.SpectralShtuka.deligne_at_iff_local_rh` for `τ` (there `n = 10`, `λ/p⁵`).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset

/-- `RH.SpectralShtuka.local_rh_iff_sq`, by its two steps in `SpectralJoins`. -/
theorem local_rh_iff_sq' {a : ℝ} {p : ℕ} (hp : 1 < p) :
    (∀ s : ℂ, RH.PhotonRenorm.heckePoly a p s = 0 → s.re = 1 / 2) ↔ a ^ 2 ≤ 4 * p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self ((a : ℂ) ^ 2 - 4 * (p : ℝ))
  set α : ℂ := ((a : ℂ) + t) / 2
  set β : ℂ := ((a : ℂ) - t) / 2
  have hs : α + β = a := by simp only [α, β]; ring
  have hpr : α * β = ((p : ℝ) : ℂ) := by simp only [α, β]; linear_combination (1 / 4 : ℂ) * ht
  have hpr' : α * β = (p : ℂ) := by rw [hpr]; push_cast; rfl
  rw [← RH.SpectralShtuka.conj_inv_ratio_iff_local_rh hp hs hpr', RH.SpectralShtuka.conj_inv_ratio_iff hp0 hs hpr]

/-! ## The local factor on the critical line -/

/-- **The local Riemann hypothesis**: at a prime, `RamanujanAtTwo n p` holds exactly when for every invariant eigenvalue
`λ` every zero of the normalized local factor `1 − (λ/p^{n/2}) p^{−s} + p p^{−2s}` lies on `Re s = ½`
(`RH.SpectralShtuka.local_rh_iff_sq`, here `local_rh_iff_sq'`; the shape of `deligne_at_iff_local_rh` for `τ`, where `n = 10`). -/
theorem ramanujanAtTwo_iff_local_rh (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((eigenval n a p).re / Real.sqrt p ^ n) p s = 0 → s.re = 1 / 2 := by
  rw [ramanujanAtTwo_iff_sq]
  refine forall₂_congr fun a _ => ?_
  rw [local_rh_iff_sq' hp.one_lt]
  have hs : 0 < Real.sqrt p ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  have hs2 : (Real.sqrt p ^ n) ^ 2 = (p : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_pow, div_le_iff₀ (by positivity), hs2]
  have e : (4 : ℝ) * p * p ^ n = 4 * p ^ (n + 1) := by ring
  constructor <;> intro h <;> linarith

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.local_rh_iff_sq'
#print axioms RH.HurwitzWalk.ramanujanAtTwo_iff_local_rh
