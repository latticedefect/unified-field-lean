import Vendor.Whole.Dec21.FrontierDeSitter.FluxQuaternion

/-!
# The quantum numbers of the vacuum's fluxes

The quotient of De Luca–Silverstein–Torroba's compactification (arXiv:2612.30255, eq. 2.17) keeps eight four-form fluxes,
one leg from each corner pair `(X, U)`, `(Y, V)`, `(F, W)` and the leg `Z` (`RH.FluxQuaternion.kept_fluxes`). On the walls of
the eleven-dimensional billiard each is a Hurwitz unit `u = ½(1 + ε₁i + ε₂j + ε₃k)` (`RH.FluxQuaternion.flux_units`). Here
are its quantum numbers (`quantum_numbers`):

* **three parities** `ε₁, ε₂, ε₃ = ±1`, which member of each corner pair is a leg;
* **a `ℤ₃` charge**: `u ≡ ω^Q` modulo `1 + i`, `ω = ½(1 + i + j + k)`, in the residue field `𝔽₄^× = {1, ω, ω²}`, with
  `Q = 1` exactly when `ε₁ε₂ε₃ = 1`;
* **a pair `s, 1 − s`**: `u + ū = 1` and `u ū = 1`, so `u` and `ū` are the two roots of `X² − X + 1`, a sixth root of unity
  (`u³ = −1`);
* **the swap**: exchanging the members of every corner pair is `u ↦ ū` (`RH.FluxQuaternion.swap_star`), `ū ≡ u²` modulo
  `1 + i` (Frobenius, `RH.FluxQuaternion.swap_frobenius`), and it sends charge `Q` to `3 − Q`.

**The vacuum is one charge sector, picked by its curvature** (`curvature_selects`). The four fluxes of the reference energy
(eq. 4.15) are the four of charge `Q = 1`. They are the sourced flux, which pairs with the curvature wall to `−2`, and the
three fluxes orthogonal to it; the four of charge `2` pair to `±1`. The product of the curvature reflection with a flux
reflection is then parabolic, of order 2, or of order 3 (`corner_types`, with `RH.WallLattice.twoReflections_spec`): the
extremal balance, the `j = 1728` corner, the `j = 0` corner.

Why it is here: it lists the arithmetic labels of the vacuum of `RH.ReferenceWell` as the quantum numbers of its fluxes, and
shows that the vacuum's geometry fixes their charge.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxQuantumNumbers

open DesertOctavian.V172 RH.FluxQuaternion RH.WallLattice
open scoped Quaternion

/-- The flux with legs `legs e`, as a quaternion. -/
def fluxQ (e : Fin 3 → Bool) : Q := toQ (cast (fluxWall e))

/-- Its `ℤ₃` charge: `1` in the vacuum's sector, `2` in the other. -/
def charge (e : Fin 3 → Bool) : ℕ := cond (isRef e) 1 2

/-- `ω = ½(1 + i + j + k)`. -/
def omega : Q := hurwitzEmbed (rep 2)

/-- The sourced flux `1/(UVFZ)²`. -/
def sourced : Fin 3 → Bool := ![false, false, true]

/-- The parities decide the sector: `ε₁ε₂ε₃ = 1` exactly in the vacuum's sector. -/
theorem parity_sector : ∀ e : Fin 3 → Bool, signs e 1 * signs e 2 * signs e 3 = 1 ↔ isRef e = true := by
  decide

/-- The swap of every corner pair sends each sector to the other. -/
theorem swap_sector : ∀ e : Fin 3 → Bool, isRef (fun a => !e a) = !isRef e := by decide

/-- **The quantum numbers of a flux.** -/
theorem quantum_numbers (e : Fin 3 → Bool) :
    fluxQ e = halfSignQ (signs e) ∧
      (signs e 1 * signs e 2 * signs e 3 = 1 ↔ charge e = 1) ∧
      fluxQ e + star (fluxQ e) = 1 ∧ fluxQ e * star (fluxQ e) = 1 ∧ fluxQ e ^ 3 = -1 ∧
      (∃ b, IsHurwitz b ∧ fluxQ e = omega ^ charge e + oneI * b) ∧
      toQ (swap (cast (fluxWall e))) = star (fluxQ e) ∧ charge (fun a => !e a) = 3 - charge e ∧
      (∃ b, IsHurwitz b ∧ star (fluxQ e) = fluxQ e ^ 2 + oneI * b) := by
  obtain ⟨hu, hh, hn⟩ := flux_units e
  obtain ⟨hc, -⟩ := flux_corner e
  have hre : (fluxQ e).re = 1 / 2 := by
    have := (flux_pairs e).1
    simp only [fluxQ, toQ_re, this, signs]; norm_num
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, swap_star _, ?_, swap_frobenius hh⟩
  · rw [parity_sector e, charge]; cases isRef e <;> simp
  · rw [Quaternion.self_add_star', hre]; norm_num
  · rw [Quaternion.self_mul_star, show fluxQ e = toQ (cast (fluxWall e)) from rfl, hn]; norm_num
  · show toQ (cast (fluxWall e)) ^ 3 = -1
    rw [pow_succ, hc, sub_mul, ← sq, hc, one_mul]
    abel
  · obtain ⟨b, hb, h⟩ := flux_residue e
    refine ⟨b, hb, ?_⟩
    rw [show fluxQ e = toQ (cast (fluxWall e)) from rfl, h, charge, omega]
    cases isRef e
    · simp [rep_sq]
    · simp
  · simp only [charge, swap_sector]; cases isRef e <;> rfl

/-- **The curvature selects the sector.** A flux is in the vacuum's sector exactly when it is the sourced flux, which pairs
with the curvature wall to `−2`, or is orthogonal to the curvature wall; the other sector pairs to `±1`. -/
theorem curvature_selects : ∀ e : Fin 3 → Bool,
    (isRef e = true ↔ (pair wCurv (cast (fluxWall e)) = 0 ∨ e = sourced)) ∧
      pair wCurv (cast (fluxWall sourced)) = -2 ∧
      (isRef e = false → pair wCurv (cast (fluxWall e)) ^ 2 = 1) := by
  decide +kernel

/-- **The corner of a pair of walls.** The product of the reflections in two norm-2 walls that pair to `t` is
`twoReflections t`: of order 2 at `t = 0` (the `j = 1728` corner), of order 3 at `t = ±1` (the `j = 0` corner), parabolic at
`t = −2` (`RH.WallLattice.balance_parabolic`). -/
theorem corner_types : twoReflections 0 ^ 2 = 1 ∧ twoReflections 0 ≠ 1 ∧ twoReflections 1 ^ 3 = 1 ∧
    twoReflections 1 ≠ 1 ∧ twoReflections (-1) ^ 3 = 1 ∧ twoReflections (-1) ≠ 1 := by
  have ne : ∀ t : ℝ, twoReflections t ≠ 1 := fun t h => by
    have := congrFun (congrFun h 1) 1
    simp [twoReflections] at this
    norm_num at this
  refine ⟨?_, ne 0, ?_, ne 1, ?_, ne (-1)⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoReflections, pow_succ, Matrix.mul_apply, Fin.sum_univ_two])

end RH.FluxQuantumNumbers
