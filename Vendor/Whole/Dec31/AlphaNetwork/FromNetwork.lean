import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# `α⁻¹` from the 167 network alone: every integer of the α map read off `B₂(167)`

Tom, 2026-12-31: "can you find a way to make it unconditional". The tree's α theorem (`RH.AlphaDigits.alpha_theorem`,
Dec 14) took three integers from outside the matrix: `S = 5`, `Z_A = 12` and the base `240` ("framework integers, not read
off `B₂(167)`"). Searched first: the tree already relates all three to the network, and this file makes them
*definitions* from `B₂(167)`, so the statement has no input but the matrix:

* `S := r² − 4 det G = 5`, the discriminant of the golden factor `x² + x − 1` of `charpoly B₂(167)`, read from the
  tree's integer invariant plane (`RH.AlphaDigits.golden_invariant`, `S_facts`); also `n_c² + σ₁² = S²` (`S_pythagoras`).
* `Z_A` enters the corner system only as `Z_A² = N_{B₆} = Tr T₆₄ = 144` (`RH.AlphaDigits.ZA_sq`, `rhs_slots`): the slot is
  `−(N_{B₆} + 1)`, a Hecke trace.
* The base `6σ₂ − 4H = D₄(167) = 240 = |Φ(E₈)|` (Tom's `D4_167_eq_roots_E8`, `RH.Thesis.Framework.Alpha.Ch6`): the two-step
  walk count of the network is the `E₈` root count.

With `H = σ₀ = 15`, `n_c` the photon row sum, `b = |r² − 8| = 7` and the walk counts `σ_k = Tr B^k`, the corner right side
`rhsNet` is the tree's `rhs` (`rhsNet_eq`); the digits are the unique integer solution (`digits_from_network`), `δ` in the
network's base is the tree's `δ` (`deltaNet_eq`), and **`alpha_from_network`**: the map
`β ↦ (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ`, built from `B₂(167)` and nothing else, has exactly one fixed point above the
photon, and it lies in `(137.035999083999997850019, 137.035999083999997850020)`. CODATA 2018: `α⁻¹ = 137.035999084(21)`.

**What Lean cannot settle, and what it is.** The theorem has no hypothesis and no outside number. Two things are readings:
which invariant sits at which corner functional (the chapter's table, §6.4.2), and that the number is the measured `α⁻¹`.
The digits were first computed from the value of 2018 and the table came after, so the agreement with that value is no test. Measurement sees the first three base-240 digits; digits 4–8 lie below
`10⁻⁹` (the Cs/Rb recoil values disagree at the 9th significant digit).
-/

set_option autoImplicit false

namespace RH.AlphaNetwork

open Matrix RH.AlphaDigits
open RH.Thesis.Framework.Brandt (B167)
open RH.GapSurvival (BR)

/-- `S`: the discriminant of the golden factor of `charpoly B₂(167)`, from its invariant plane. -/
def Snet : ℤ := rGolden ^ 2 - 4 * goldenG.det

/-- The base: the network's `D₄(167) = 6σ₂ − 4σ₀`. -/
def baseNet : ℤ := 6 * sigma 2 - 4 * sigma 0

theorem Snet_eq : Snet = 5 := by unfold Snet; rw [rGolden_eq, goldenG_det]; norm_num

theorem S_pythagoras : nc ^ 2 + sigma 1 ^ 2 = Snet ^ 2 := by rw [nc_eq, sigma_one, Snet_eq]; norm_num

theorem baseNet_eq : baseNet = 240 := by
  unfold baseNet; rw [sigma_values.2.2.1, sigma_values.1]; norm_num

/-- The corner right side, every entry an invariant of `B₂(167)`:
`(2^S, σ₁σ₃ + 1 − σ₀, n_c^S, −S^{σ₁}, −(N_{B₆} + 1), −n_c b², σ₁ b, −S³)`. -/
def rhsNet : Fin 8 → ℤ :=
  ![2 ^ Snet.toNat, sigma 1 * sigma 3 + 1 - sigma 0, nc ^ Snet.toNat, -Snet ^ (sigma 1).toNat, -(NB6 + 1),
    -nc * bFrust ^ 2, sigma 1 * bFrust, -Snet ^ 3]

theorem rhsNet_eq : rhsNet = rhs := by
  rw [rhs_eq]
  unfold rhsNet
  rw [Snet_eq, sigma_one, sigma_values.2.2.2.1, sigma_values.1, nc_eq, NB6_eq, bFrust_eq]
  decide

/-- **The digits from the network**: the unique integer vector with the network's corner values. -/
theorem digits_from_network (x : Fin 8 → ℤ) : cornerA *ᵥ x = rhsNet ↔ x = digits := by
  rw [rhsNet_eq]
  exact ⟨digits_unique_int x, fun h => h ▸ digits_solve⟩

/-- `δ` in the network's base. -/
def deltaNet : ℚ := ∑ k : Fin 8, (digits k : ℚ) / (baseNet : ℚ) ^ (k.val + 1)

theorem deltaNet_eq : deltaNet = delta := by
  unfold deltaNet delta; rw [baseNet_eq]; simp [base240]

/-- **`α⁻¹` from `B₂(167)` alone.** The map `β ↦ (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ`, with the digits the unique integer
solution of the network's corner system in the network's base, has exactly one fixed point above the photon pole, and it is
`137.035999083999997850019…`. -/
theorem alpha_from_network :
    ∃ β : ℝ, 3 < β ∧
      β = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + deltaNet ∧
      (∀ y : ℝ, 3 < y →
        y = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (y • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + deltaNet →
          y = β) ∧
      (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 ∧
      (∀ x : Fin 8 → ℤ, cornerA *ᵥ x = rhsNet ↔ x = digits) ∧ baseNet = 240 ∧ Snet = 5 := by
  obtain ⟨β, h3, heq, huniq, hlo, hhi, -⟩ := alpha_theorem
  refine ⟨β, h3, ?_, ?_, hlo, hhi, digits_from_network, baseNet_eq, Snet_eq⟩
  · rw [deltaNet_eq]; exact heq
  · intro y hy hyeq; rw [deltaNet_eq] at hyeq; exact huniq y hy hyeq

end RH.AlphaNetwork
