import Vendor.Whole.Jan01.CuspDressing.CuspDressing
import Vendor.Whole.Dec30.ThesisDirac.OneWilson
import Vendor.Whole.Dec24.PackingJoins.E8Kissing

/-!
# Where the rule for `δ` comes from: the electron's one step of time on the network, with the weight of one hop of `E₈`

Tom, 2027-01-01: "work on why it would be that rule", "240 is the roots of e8", "we say the lattice is e8".

The rule (`RH.CuspDressing.deltaRule`) is `δ = z · det'(1 − zB + 2z²)²`. Tom's one Wilson operator (`RH.ThesisDirac.oneWilson`, 2026-12-30, with no `α` in it) has
these parts.

* **`forward_step`**: a wave at rest in space, of the hand that goes forward in time (`γ⁰ u = −u`), with the factor `t` for one step of time, is multiplied by
  `−t⁻¹ (1 − tB + 2t²)`.
* **`forward_two`**: that hand has two states, the two spins. **`two_spins`**: so on it the determinant of `1 − tB + 2t²` is the square of the network's.
* the vacuum left out of `det'` is light: `RH.ThesisDirac.only_light`, the one wave of the operator that is massless.
* `hop_e8`: `z = 1/240` is one over the number of nearest neighbours in `E₈`.
* **`rule_is_forward`**: so `δ` is the weight `z` of one hop of `E₈` times the determinant of the forward hand of the electron at `t = z`, light left out.

**Another reason for the square, which needs no spin** (2027-01-01, later; `dag/plans/2027-01-01_unified_audit.md` §J). `δ` stands in a count of shares, and the tree's share of a wave is a squared
amplitude with its factor inside, `‖√c · A‖²` (`RH.OneLagrangian.two_quarters`; `RH.ThesisCh11.round_trip`). So `δ = ‖√(1/240) · det'(1 − zB + 2z²)‖²`: the square and the factor in front are one
thing. Here the square is counted from two spins, on a `D₄` operator that does not go over to `E₈` (`OnE8.lean`), where the spinor has four times as many. The share is the better reason.

**Put in, and not derived.** That a step of time has the weight of one hop of `E₈`. That the hop is multiplied by the determinant, and by that of the forward hand alone.
That the sum is the coupling of light. The operator was looked for after the rule was found.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspDressing

open Matrix RH.ThesisDirac RH.AlphaDigits
open scoped Kronecker
open RH.QuarkPair (eg eg_clifford)
open RH.Thesis.Framework.Brandt (B167)
open YangMills (Walk)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One step of time of the forward hand at rest.** -/
theorem forward_step (w : Walk ι) {t : ℂ} (ht : t ≠ 0) {u : Matrix (Fin 4) ι ℂ} (hu : eg 0 * u = -u) (x : Fin 4 → ℤ) :
    oneWilson w (fun y => wave (rest t) y • u) x =
      wave (rest t) x • (-t⁻¹ • (u * (1 - t • stepC w + (2 * t ^ 2) • (1 : Matrix ι ι ℂ))ᵀ)) := by
  rw [oneWilson_wave w (rest_ne ht), symbol_rest, own_step, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hu]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul]
  have h1 : -t⁻¹ * t = -1 := by field_simp
  have h2 : -t⁻¹ * (2 * t ^ 2) = -(2 * t) := by field_simp
  rw [h1, h2, half, skew]
  module

/-- **The forward hand has two states**: `γ⁰ u = −u` leaves two components free. -/
theorem forward_two (u : Matrix (Fin 4) ι ℂ) : eg 0 * u = -u ↔ ∃ v : Matrix (Fin 2) ι ℂ, u = Matrix.of ![v 0, v 1, -v 0, -v 1] := by
  constructor
  · intro h
    refine ⟨Matrix.of ![u 0, u 1], ?_⟩
    ext s i
    have h0 := congrFun (congrFun h 0) i
    have h1 := congrFun (congrFun h 1) i
    simp [eg, RH.DiracTwistor.gam, Matrix.mul_apply, Fin.sum_univ_four] at h0 h1
    fin_cases s <;> simp [h0, h1]
  · rintro ⟨v, rfl⟩
    ext s i
    fin_cases s <;> simp [eg, RH.DiracTwistor.gam, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Two spins, so the square.** -/
theorem two_spins (w : Walk ι) (t : ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 - t • stepC w + (2 * t ^ 2) • (1 : Matrix ι ι ℂ))).det = zetaDet w t ^ 2 := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin, zetaDet]

/-- The network's determinant is the one in the rule. -/
theorem zeta_eq (z : ℚ) : zetaDet walk2 (z : ℂ) = ((ihara z : ℚ) : ℂ) := by
  have q : (Matrix.of fun i j => (tab i j : ℤ)) = B167 := by decide +kernel
  have e : (1 - (z : ℂ) • stepC walk2 + (2 * (z : ℂ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ)) =
      ((1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • BQ).map (Rat.castHom ℂ) := by
    ext i j
    have q' : (tab i j : ℤ) = B167 i j := congrFun (congrFun q i) j
    have p : (3 * (walk2.P i j : ℂ)) = ((B167 i j : ℤ) : ℂ) := by rw [walk2_P, ← q']; push_cast; ring
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, stepC, Matrix.of_apply, p, BQ, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp <;> ring
  rw [zetaDet, e, ihara, ← RingHom.mapMatrix_apply]
  exact (RingHom.map_det (Rat.castHom ℂ) _).symm

/-- `1/240` is one over the number of nearest neighbours in `E₈`. -/
def hop : ℚ := 1 / (RH.PackingJoins.e8Code.points.card : ℚ)

theorem hop_e8 : hop = 1 / 240 := by rw [hop, RH.PackingJoins.e8Code_card]; norm_num

/-- **The rule is the forward hand of the electron at the hop of `E₈`**, light left out. -/
theorem rule_is_forward : ((deltaRule : ℚ) : ℂ) = (hop : ℂ) *
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 - (hop : ℂ) • stepC walk2 + (2 * (hop : ℂ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ))).det /
      (1 - 3 * (hop : ℂ) + 2 * (hop : ℂ) ^ 2) ^ 2) := by
  rw [two_spins, zeta_eq, hop_e8, deltaRule, cuspDet]
  push_cast
  rw [div_pow]

end RH.CuspDressing

end

#print axioms RH.CuspDressing.forward_step
#print axioms RH.CuspDressing.forward_two
#print axioms RH.CuspDressing.two_spins
#print axioms RH.CuspDressing.rule_is_forward
