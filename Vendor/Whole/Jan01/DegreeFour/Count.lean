import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Pairs
import Vendor.Whole.Jan01.DegreeFour.Single
import Vendor.Whole.Jan01.DegreeFour.Plane
import Vendor.Whole.Jan01.DegreeFour.Product
import Vendor.Whole.Jan01.DegreeFour.FamilyZero
import Vendor.Whole.Dec30.TwinPrime.QuarticTwinFrey

/-!
# The degree-4 twin count over `𝔽_q[t]` for `q ≡ 1 mod 4`: `DegreeFourCount` is a theorem

Tom, 2027-01-01: "Close it".

`RH.TwinPrime.QuarticOctic.DegreeFourCount` was stated on 2026-12-30 and checked against direct counts at `q = 5, 13, 17, 29`;
`degreeFour_exact` and `RH.TwinPrime.TwinFrey.degreeFour_twinFrey` rested on it. It is proved here, for every finite field with a
quartic character `χ₄` (`q ≡ 1 mod 4`) and every non-square `ν`:

`16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)]`.

## Used by name

* `RH.TwinPrime.Quartic.card_twin_quartic` (`N₂(q, 4) = q · #depTwinQ`), `four_card_depTwinQ` (`4 #depTwinQ = #normPairs`, degree 4
  over `𝔽_q` is degree 2 over `K = 𝔽_q(√ν)`).
* The parts, in this folder: `four_card_normPairs_expand` (`Pairs.lean`: the norm pairs are two families and the discriminant zeros
  cost nothing), `sumM₁₂` (`Single.lean`: `M₁ + M₂ = 2q + 2 + R₁ + R₂`), `sumM₃_reduce` and `M3_plane_line`
  (`Product.lean`, `Plane.lean`: `M₃ = (4 − 2q) + U₂ + U₄`), `sumA₁`, `sumA₂`, `sumA₃` (`FamilyZero.lean`: `A₁ = A₂ = 1 − q`,
  `A₃ = J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² − 1 − q`), on `Basics.lean`.
* `RH.TwinPrime.QuarticOctic.degreeFour_exact`, `RH.TwinPrime.TwinFrey.degreeFour_twinFrey`, which take `DegreeFourCount` as input.

## Here

* **`four_card_normPairs_value`**: `4 #normPairs = (q + 1)²(q − 3) + 2q + 2 + J² + J̄² + U₂ + U₄ − (R₁ + R₂)`, from
  `4 #normPairs = |D₁| − M₁ − M₂ + M₃ + |D₀| − A₁ − A₂ + A₃`, `|D₁| = q(q − 1)²`, `|D₀| = q(q − 1)`.
* **`degreeFourCount`**: `RH.TwinPrime.QuarticOctic.DegreeFourCount`.
* **`degreeFour_exact_holds`**, **`degreeFour_twinFrey_holds`**: the two results that rested on it, with no hypothesis. For
  `q ≡ 1 mod 8` (`C⁴ = χ`, `r² = 2`): `16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2 − 2 Mall + (tf(−1 − r)² − 4q) tf(2)]`; for `q ≡ 5 mod 8`:
  `16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2 − 2 Mall]`. `tf(n) = Σ_x χ(x(x − n)(x + 2))` is minus the trace of the twin Frey curve
  `y² = x(x − n)(x + 2)` and `Mall = Σ_n χ(2n) tf(n)²`.

**What it teaches.** With `RH.TwinPrime.Quartic.sixteen_card_twin_quartic` (`q ≡ 3 mod 4`, `16 N₂ = q(q + 1)²(q − 3)`) the number of
twin prime pairs of degree 4 over `𝔽_q[t]` is now known exactly for every odd `q`. For `q ≡ 1 mod 4` the count is not a polynomial
in `q`: its error terms are traces of the twin Frey family, the fibre `n = 2` (`ℚ(i)`), the fibre `n = −1 − √2` (`ℚ(√−2)`), and the
second moment of the whole family.

**Not here.** Degrees above 4. `RH.TwinPrime.TwinPrimeStatement` over `ℤ`.

**Triviality check.** `four_card_normPairs_value` is the expansion of `(1 − χ_K(A_g))(1 − χ_K(A_h))` with the seven sums put in and
a polynomial identity in `q`; `degreeFourCount` multiplies by `4q`. The content is in the parts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.QuarticNu

open RH.TwinPrime.Quartic (sqPoly e normPairs D1)
open RH.TwinPrime.Octic (qc)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Nu

variable {ν : F} [hirr : Fact (Irreducible (sqPoly ν))]

local notation "𝕂" => AdjoinRoot (sqPoly ν)
local notation "χ" => quadraticChar F
local notation "χK" => quadraticChar 𝕂

/-- **`4 #normPairs` for `q ≡ 1 mod 4`**:
`(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)`. -/
theorem four_card_normPairs_value (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    (4 : ℂ) * ((normPairs (ν := ν)).card : ℂ) =
      ((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) + 2 * Fintype.card F + 2 +
        jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2 + QuarticOctic.U2 ν + (QuarticOctic.U4 ψ ν - QuarticOctic.R12 ν) := by
  have hm := chi_neg_one ψ hψ
  have h := four_card_normPairs_expand (ν := ν) hF hm
  have hexp : ∑ t ∈ (D1 : Finset (F × F × F)), (1 - χK (Ag t)) * (1 - χK (Ah t)) =
      ((D1 : Finset (F × F × F)).card : ℤ) - ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t) -
        ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ah t) + ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul]; ring
  have hexp0 : ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), (1 - χ (Bg ν u)) * (1 - χ (Bh ν u)) =
      ((univ.filter (fun u : F × F => u.1 ≠ 0)).card : ℤ) - ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bg ν u) -
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bh ν u) +
          ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bg ν u * Bh ν u) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul]; ring
  have hc0 : ((univ.filter (fun u : F × F => u.1 ≠ 0)).card : ℤ) = ((Fintype.card F : ℤ) - 1) * Fintype.card F := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_D0]
    simp only [Nat.cast_one, sum_const, nsmul_eq_mul, mul_one, card_univ, card_erase_zero]
  rw [hexp, hexp0, card_D1, hc0, sumA₁ hF hm, sumA₂ hF hm] at h
  have h12 := sumM₁₂ (ν := ν) hF hm
  have h3 := sumM₃_reduce (ν := ν) hF ψ hψ
  have hpl := M3_plane_line (ν := ν) hF
  have hA3 := sumA₃ (ν := ν) hF ψ hψ
  rw [hpl] at h3
  generalize (∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t)) = M1 at h h12
  generalize (∑ t ∈ (D1 : Finset (F × F × F)), χK (Ah t)) = M2 at h h12
  generalize (∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t)) = M3 at h h3
  generalize (∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bg ν u * Bh ν u)) = A3 at h hA3
  have hC := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at hC h3
  linear_combination hC - h12 + h3 + hA3

end Nu

open Classical in
/-- **The degree-4 twin count for `q ≡ 1 mod 4`**: for every finite field of odd characteristic with a quartic character `χ₄`
and every non-square `ν`,
`16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)]`. -/
theorem degreeFourCount : QuarticOctic.DegreeFourCount := by
  unfold QuarticOctic.DegreeFourCount
  intro F _ _ _ hF ψ hψ ν hν
  have : Fact (Irreducible (sqPoly ν)) := ⟨Quartic.sqPoly_irreducible hν⟩
  have hcard := Quartic.card_twin_quartic (F := F) (four_ne_zero_F hF)
  have h1 := Quartic.four_card_depTwinQ (ν := ν) hF
  have h2 := four_card_normPairs_value (ν := ν) hF ψ hψ
  have hcardC : (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
      (Fintype.card F : ℂ) * ((Quartic.depTwinQ : Finset (F × F × F)).card : ℂ) := by exact_mod_cast hcard
  have h1C : (4 : ℂ) * ((Quartic.depTwinQ : Finset (F × F × F)).card : ℂ) = ((normPairs (ν := ν)).card : ℂ) := by
    exact_mod_cast h1
  rw [hcardC]
  linear_combination (4 * (Fintype.card F : ℂ)) * h1C + (Fintype.card F : ℂ) * h2

open Classical in
/-- **The exact count, closed in its χ₄-part, with no hypothesis.** For `q ≡ 1 mod 8` (an octic `C`, `C⁴ = χ`)
`16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2q + 2 + π² + π̄² + U₂ + X + X̄]`, and for `q ≡ 5 mod 8` the same without `X`. -/
theorem degreeFour_exact_holds :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → IsSquare (2 : F) →
      ∀ C : MulChar F ℂ, C ^ 4 = qc F → ∀ ν : F, ¬ IsSquare ν →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) +
            2 * Fintype.card F + 2 + jacobiSum (qc F * (C * C)) (qc F * (C * C)) ^ 2 +
              jacobiSum (C * C) (C * C) ^ 2 + QuarticOctic.U2 ν + (QuarticOctic.Xoct C + QuarticOctic.Xoct C⁻¹))) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ ψ : MulChar F ℂ, ψ ^ 2 = qc F → ψ (-1) = -1 → ∀ ν : F, ¬ IsSquare ν →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) +
            2 * Fintype.card F + 2 + jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2 + QuarticOctic.U2 ν)) :=
  QuarticOctic.degreeFour_exact degreeFourCount

open Classical in
/-- **The degree-4 twin count on the twin Frey family, with no hypothesis.** For `q ≡ 1 mod 8` (`C⁴ = χ`, `r² = 2`)
`16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2 − 2 Mall + (tf(−1 − r)² − 4q) tf(2)]`, and for `q ≡ 5 mod 8`
`16 N₂(q, 4) = q [(q + 1)²(q − 3) + 2 − 2 Mall]`: every error term is a trace of `y² = x(x − n)(x + 2)`. -/
theorem degreeFour_twinFrey_holds :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ C : MulChar F ℂ, C ^ 4 = qc F → ∀ r : F, r * r = 2 →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) + 2 - 2 * TwinFrey.Mall (F := F) +
            (TwinFrey.tf (-1 - r) ^ 2 - 4 * Fintype.card F) * TwinFrey.tf (2 : F))) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ ψ : MulChar F ℂ, ψ ^ 2 = qc F → ψ (-1) = -1 →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) + 2 - 2 * TwinFrey.Mall (F := F))) :=
  TwinFrey.degreeFour_twinFrey degreeFourCount

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.degreeFourCount
#print axioms RH.TwinPrime.QuarticNu.degreeFour_exact_holds
#print axioms RH.TwinPrime.QuarticNu.degreeFour_twinFrey_holds
