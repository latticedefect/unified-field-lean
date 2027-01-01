import Vendor.Whole.Jan01.PlaneSeven.Holonomy
import Vendor.Whole.Jan01.PlaneSeven.Maximal
import Vendor.Whole.Dec29.KleinCount.Inert

/-!
# Two Frobenii of one curve in the ring of cell 12

Tom, 2027-01-01: "frobienus also froeninus", "and langlands geometry".

The ring of cell 12 of `B₂(167)` is the endomorphism ring of the `−7` curve `cm7` in characteristic 167 (`cell_twelve_is_cm7`). Two of its elements are Frobenii of that curve.

* **The loop** `λ = (−1, 1, 0, 0)`: norm 2, trace 1, so `λ² − λ + 2 = 0`. The curve is 49a1 and its Frobenius at 2 has trace `a₂ = 1` (computed, not in Lean); `2 = λλ̄` splits in `ℚ(√−7)`, and by the
  theory of complex multiplication the Frobenius at 2 is the endomorphism `λ`. `sqrt_neg_seven`: `(2λ − 1)² = −7`.
* **The Frobenius at 167**, `π = (−1, 0, 1, 2)`: **`frobenius_167`**, `π² = −167` and trace 0, and **`unique_frobenius`**: it is the only element of norm 167 and trace 0, up to sign.
  **`frobenius_reverses_loop`**: `π λ = λ̄ π`, and `π √−7 = −√−7 π`. On the curve the tree has the same two facts for the real Frobenius: an endomorphism made from `√−7` that
  anticommutes with it, and trace `a₁₆₇ = 0` (**`curve_frobenius`**, from `RH.KleinCount`).
* **`long_walk_split`**: the holonomy of the walk of length 6 (`Holonomy.lean`) is `7μ = (−41 + 26λ) + √−7 · π`: a part in `ℚ(λ)`, which commutes with the loop, and `√−7` times the
  Frobenius at 167, which does not. The non-commuting part of the holonomy is the Frobenius at 167.
* **`frobenius_blind`**: on the seven colours the loop and its reverse have one colour, and `√−7` is 0: 7 ramifies. The Frobenius at 167 turns the loop into its reverse, and the colours cannot
  tell.

**Proved next** (`FrobeniusShtuka.lean`): the curve's Frobenius at 167 goes to `±π` under every such map of rings (`frobenius_is_pi`), and the kernel ideal of Frobenius is `π O`
(`shtuka_ideal`); and (`FrobeniusTwo.lean`) the curve's complex multiplication goes to `λ` or `λ̄` (`omega_is_loop`), and on 49a1 the Frobenius at 2 satisfies `λ`'s equation
(`frobenius_two`). And (`ReductionTwo.lean`) the reduction of `ω` at the prime `(2, α)` is that Frobenius (`reduction_is_frobenius`).

**Langlands.** The 15 cells are the double cosets `D^×\D^×(𝔸_f)/Ô^×` of the quaternion algebra ramified at 167 and `∞`, the Hecke operators `B_q` are correspondences on them, and by
Jacquet–Langlands their eigenvalues are those of the weight-2 forms of level 167 (the tree's `JL167`). This file is at one point of that space: the two Frobenii of one CM curve, and their
non-commutation, are what makes the algebra `(−7, −167)` a quaternion algebra. Nothing here is a statement of geometric Langlands.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta
open scoped Quaternion

/-- The Frobenius at 167 in the lattice of cell 12. -/
def piv : Fin 4 → ℤ := ![-1, 0, 1, 2]

/-- `√−7 = 2λ − 1`. -/
theorem sqrt_neg_seven : (2 * emb lamv - 1) * (2 * emb lamv - 1) = -7 ∧ trv 12 ⬝ᵥ lamv = 1 ∧ qfZ 12 lamv = 2 * 2 := by
  refine ⟨?_, by decide, by decide⟩
  ext <;> simp [emb, lamv] <;> norm_num

/-- **The Frobenius at 167**: `π² = −167`, trace 0. -/
theorem frobenius_167 : emb piv * emb piv = -167 ∧ trv 12 ⬝ᵥ piv = 0 ∧ qfZ 12 piv = 2 * 167 := by
  refine ⟨?_, by decide, by decide⟩
  ext <;> simp [emb, piv] <;> norm_num

/-- **It turns the loop into its reverse**, and anticommutes with `√−7`. -/
theorem frobenius_reverses_loop : emb piv * emb lamv = star (emb lamv) * emb piv ∧
    emb piv * (2 * emb lamv - 1) = -((2 * emb lamv - 1) * emb piv) := by
  constructor <;> ext <;> simp [emb, piv, lamv] <;> norm_num

theorem no_sq {b n m : ℤ} (hm : 0 ≤ m) (h1 : m ^ 2 < n) (h2 : n < (m + 1) ^ 2) : b ^ 2 ≠ n := by
  intro h
  rcases le_or_gt |b| m with hb | hb
  · have : |b| ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
    rw [sq_abs] at this
    linarith
  · have : (m + 1) ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [sq_abs] at this
    linarith

/-- **The only element of norm 167 and trace 0 is `±π`.** -/
theorem unique_frobenius (x : Fin 4 → ℤ) (hq : qfZ 12 x = 2 * 167) (ht : trv 12 ⬝ᵥ x = 0) : x = piv ∨ x = -piv := by
  have hs := qf_split x
  have ht' : -2 * x 0 - x 1 - x 3 = 0 := by rw [trv_twelve] at ht; exact ht
  rw [hq, ht', show (0 : ℤ) ^ 2 = 0 by norm_num] at hs
  obtain ⟨b, hb⟩ : ∃ b, b = 7 * x 1 - 2 * x 2 + x 3 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = x 3 - 2 * x 2 := ⟨_, rfl⟩
  have e : b ^ 2 + 1169 * x 3 ^ 2 + 167 * k ^ 2 = 4676 := by rw [hb, hk]; linarith
  have h3 : -2 ≤ x 3 ∧ x 3 ≤ 2 := ⟨by nlinarith [sq_nonneg b, sq_nonneg k], by nlinarith [sq_nonneg b, sq_nonneg k]⟩
  have hk5 : -5 ≤ k ∧ k ≤ 5 := ⟨by nlinarith [sq_nonneg b, sq_nonneg (x 3)], by nlinarith [sq_nonneg b, sq_nonneg (x 3)]⟩
  have eb : b ^ 2 = 4676 - 1169 * x 3 ^ 2 - 167 * k ^ 2 := by linarith
  have fin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨a3, b3⟩ := h3
  obtain ⟨ak, bk⟩ := hk5
  interval_cases h3v : x 3 <;> interval_cases k
  all_goals first
    | (exfalso
       first
        | (refine no_sq (m := 68) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 67) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 63) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 56) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 44) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 22) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 59) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 57) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 53) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | (refine no_sq (m := 28) ?_ ?_ ?_ eb <;> norm_num <;> done)
        | nlinarith [sq_nonneg b])
    | (have hb0 : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using eb)
       subst hb0
       first
        | (left; funext i; rcases fin i with rfl | rfl | rfl | rfl <;> simp [piv] <;> omega)
        | (right; funext i; rcases fin i with rfl | rfl | rfl | rfl <;> simp [piv] <;> omega))

/-- **The long walk is a part that commutes with the loop and `√−7` times the Frobenius**: `7μ = (−41 + 26λ) + √−7 · π`. -/
theorem long_walk_split : 7 * emb mu = (-41 + 26 * emb lamv) + (2 * emb lamv - 1) * emb piv ∧
    (2 * emb lamv - 1) * emb piv ≠ 0 := by
  constructor
  · ext <;> simp [emb, mu, lamv, piv] <;> norm_num
  · intro h
    have := congrArg QuaternionAlgebra.imK h
    simp [emb, lamv, piv] at this
    norm_num at this

/-- **The colours cannot see the Frobenius**: the loop and its reverse have one colour, and `√−7` is 0 on the colours. -/
theorem frobenius_blind : loopColour ⟨-1, -1⟩ = loopColour ⟨0, 1⟩ ∧ loopColour (2 * ⟨0, 1⟩ + 1) = 0 := by decide

/-- **The curve's Frobenius at 167** (the tree's): an endomorphism made from `√−7` anticommutes with it, and its trace is `a₁₆₇ = 0`. -/
theorem curve_frobenius {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)] [CharP κ 167] :
    (∃ α : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
      (∀ P, RH.OggShtuka.frobPt 167 (RH.OggShtuka.cm7 κ) (RH.KleinCount.cm7_map_frobenius (κ := κ) (p := 167)) (α P) =
        -(α (RH.OggShtuka.frobPt 167 (RH.OggShtuka.cm7 κ) (RH.KleinCount.cm7_map_frobenius (κ := κ) (p := 167)) P))) ∧
      (∀ P, α P = 0 → (7 : ℕ) • P = 0)) ∧ RH.KleinCount.aE 167 = 0 := by
  have h : ¬ IsSquare (-7 : ZMod 167) := fun ⟨r, hr⟩ => not_square_neg_seven r (by rw [sq]; exact hr.symm)
  exact ⟨RH.KleinCount.cm7_exists_anticomm h, RH.KleinCount.aE_eq_zero h⟩

end RH.PlaneSeven
