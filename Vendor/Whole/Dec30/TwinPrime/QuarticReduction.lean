import Mathlib
import Vendor.Whole.Dec30.TwinPrime.Pellet

/-!
# The degree-4 twin count over `𝔽_q[t]`: the shift

A monic quartic `X⁴ + aX³ + bX² + cX + d` is `(X⁴ + b'X² + c'X + d') ∘ (X + s)` with `s = a/4` (`q` odd), and the shift
`X ↦ X + s` is Mathlib's algebra automorphism `taylorEquiv s`, so it keeps irreducibility. Hence
`N₂(q, 4) = q · M`, `M = #{(b, c, d) : X⁴ + bX² + cX + d and X⁴ + bX² + cX + d + 1 both irreducible}`
(**`card_twin_quartic`**).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The monic quartic `X⁴ + aX³ + bX² + cX + d` at `t = (a, b, c, d)`. -/
def quarticPoly (t : F × F × F × F) : F[X] :=
  X ^ 4 + C t.1 * X ^ 3 + C t.2.1 * X ^ 2 + C t.2.2.1 * X + C t.2.2.2

/-- The depressed quartic `X⁴ + bX² + cX + d` at `t = (b, c, d)`. -/
def depQuartic (t : F × F × F) : F[X] := X ^ 4 + C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2

/-- `t` with its constant term raised by `1`. -/
def bump (t : F × F × F) : F × F × F := (t.1, t.2.1, t.2.2 + 1)

theorem depQuartic_add_one (t : F × F × F) : depQuartic t + 1 = depQuartic (bump t) := by
  simp only [depQuartic, bump, C_add, C_1]; ring

theorem depQuartic_monic (t : F × F × F) : (depQuartic t).Monic := by
  unfold depQuartic; monicity!

/-- **The shift** `(s, (b, c, d)) ↦` the coefficients of `(X + s)⁴ + b (X + s)² + c (X + s) + d`. -/
def shiftQ (h4 : (4 : F) ≠ 0) : F × (F × F × F) ≃ F × F × F × F where
  toFun p := (4 * p.1, 6 * p.1 ^ 2 + p.2.1, 4 * p.1 ^ 3 + 2 * p.2.1 * p.1 + p.2.2.1,
    p.1 ^ 4 + p.2.1 * p.1 ^ 2 + p.2.2.1 * p.1 + p.2.2.2)
  invFun t :=
    let s := t.1 / 4
    let b := t.2.1 - 6 * s ^ 2
    let c := t.2.2.1 - 4 * s ^ 3 - 2 * b * s
    (s, b, c, t.2.2.2 - s ^ 4 - b * s ^ 2 - c * s)
  left_inv p := by
    obtain ⟨s, b, c, d⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  right_inv t := by
    obtain ⟨a, b, c, d⟩ := t
    simp only [Prod.mk.injEq]
    refine ⟨by field_simp, by ring, by ring, by ring⟩

theorem quarticPoly_shiftQ (h4 : (4 : F) ≠ 0) (p : F × (F × F × F)) :
    quarticPoly (shiftQ h4 p) = taylor p.1 (depQuartic p.2) := by
  rw [taylor_apply]
  simp only [quarticPoly, depQuartic, shiftQ, Equiv.coe_fn_mk, add_comp, mul_comp, pow_comp, X_comp, C_comp,
    C_add, C_mul, C_pow, map_ofNat]
  ring

theorem irreducible_taylor (s : F) (p : F[X]) : Irreducible (taylor s p) ↔ Irreducible p := by
  rw [← coe_taylorEquiv]
  exact MulEquiv.irreducible_iff (taylorEquiv s)

/-- **A shifted quartic is a twin pair iff the depressed one is.** -/
theorem isTwinPairFq_shiftQ (h4 : (4 : F) ≠ 0) (p : F × (F × F × F)) :
    IsTwinPairFq (quarticPoly (shiftQ h4 p)) ↔
      Irreducible (depQuartic p.2) ∧ Irreducible (depQuartic (bump p.2)) := by
  rw [IsTwinPairFq, quarticPoly_shiftQ]
  have h1 : taylor p.1 (depQuartic p.2) + 1 = taylor p.1 (depQuartic (bump p.2)) := by
    rw [← depQuartic_add_one, map_add, taylor_one, C_1]
  rw [h1, irreducible_taylor, irreducible_taylor]
  have hm : (taylor p.1 (depQuartic p.2)).Monic := by
    rw [Monic, leadingCoeff_taylor]; exact depQuartic_monic p.2
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hm, h.1, h.2⟩⟩

open Classical in
/-- The depressed twin pairs: `(b, c, d)` with `X⁴ + bX² + cX + d` and `X⁴ + bX² + cX + d + 1` irreducible. -/
def depTwinQ : Finset (F × F × F) :=
  univ.filter fun t => Irreducible (depQuartic t) ∧ Irreducible (depQuartic (bump t))

open Classical in
/-- **The degree-4 twin count is `q` times the depressed one**: `N₂(q, 4) = q · M`. -/
theorem card_twin_quartic (h4 : (4 : F) ≠ 0) :
    ((univ.filter fun t : F × F × F × F => IsTwinPairFq (quarticPoly t)).card : ℤ) =
      Fintype.card F * ((depTwinQ : Finset (F × F × F)).card : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  push_cast
  rw [← Fintype.sum_equiv (shiftQ h4)
    (fun p => if IsTwinPairFq (quarticPoly (shiftQ h4 p)) then (1 : ℤ) else 0) _ (fun p => rfl)]
  simp only [isTwinPairFq_shiftQ]
  rw [Fintype.sum_prod_type]
  simp only [depTwinQ, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.card_univ (α := F), ← nsmul_eq_mul, ← Finset.sum_const]

end RH.TwinPrime.Quartic
