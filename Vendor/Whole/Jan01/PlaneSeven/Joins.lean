import Vendor.Whole.Jan01.PlaneSeven.Closing
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder
import Vendor.Whole.Dec25.AbcStacking.TwistedNode
import Vendor.Whole.Dec29.KleinCount.ModSeven

/-!
# Where the seven colours join the tree

Tom, 2027-01-01: "where does it join on into the tree".

* **`E₈`.** The colours at a corner are the squares modulo 7 (`squares_eq_qr`), the set `RH.PrimeLadder.qr 7`. So the seven corners of one hand
  are the seven rows of the tree's extended residue code at 7 (`row_is_corner`), and the tree's theorem on that code reads: **the lattice made
  from the corners of the seven-colouring is `E₈`, with its 240 shortest vectors** (`corners_give_e8`, from `qr7_lattice_e8`, `qr7_roots`). At the primes
  23 and 31 the same ladder gives the Golay lattice and a lattice of rank 32; 7 is its first rung.
* **Two colours, one corner.** Any two different colours meet at exactly one corner of each hand (`meet_once`): the tree's Paley count
  `RH.PrimeLadder.four_mul_diffCount` at 7.
* **The five-fold node.** A sixth of a turn multiplies the colour by 3 (`colour_turn`), so the colours are back after `k` sixths exactly when
  `6 ∣ k` (`seven_closes_iff`). With the three colours of the same layer (`RH.TwistedNode.closes_iff`) it is `2 ∣ k`. So a node of four sectors
  keeps the three colours and not the seven (`four_keeps_three`): seven colours allow no node but the flat one.
* **`√−7`.** A wave on the seven colours, added over the squares, gives `η` with `η² + η + 2 = 0` (`corner_wave`), and `−η` solves
  `x² + 2 = x`, the equation of the endomorphism `ω` of the curve `cm7` (`RH.OggShtuka.exists_cm7_omega`).

**Triviality.** Each is a short step from a theorem that was there; the content is in the theorems named. That the squares modulo 7 are the lines of
the Fano plane, and that they give the Hamming code and `E₈`, is classical.

**Next.** `Frustration.lean`: `ω` acts on seven points of `cm7` and goes round a corner (`loop_turns_corner`), and `η` is a root of the polynomial whose
discriminant is the 7 of chapter 6's `144 − 7`.

**Not here.** A link to the mass gap: none is known.
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open Matrix RH.JitterbugStates.Hex RH.PrimeLadder RH.CodeLadder RH.OpenAIERH.Tensor

/-! ## The corners and `E₈` -/

/-- The colours at a corner are the prime ladder's squares modulo 7. -/
theorem squares_eq_qr : squares 0 = qr 7 := by rw [qr_seven]; decide

theorem mem_squares {a x : ZMod 7} : x ∈ squares a ↔ x - a ∈ qr 7 := by
  rw [qr_seven]; revert a x; decide

/-- **The rows of the tree's residue code at 7 are the corners**: row `k` marks the three colours at the corner `k`. -/
theorem row_is_corner (k j : Fin 7) : extQRGen 7 k j.castSucc = if res 7 j ∈ squares (res 7 k) then 1 else 0 := by
  rw [extQRGen_apply, parExt_castSucc]
  simp only [ind, mem_squares]

/-- **The lattice of the corners is `E₈`**: the code spanned by the seven corners, each with its parity digit, gives the tree's `E₈` after a
relabelling of the eight coordinates, and it has 240 shortest vectors. -/
theorem corners_give_e8 :
    (∀ k j : Fin 7, extQRGen 7 k j.castSucc = if res 7 j ∈ squares (res 7 k) then 1 else 0) ∧
      (∀ y : Fin 8 → ℤ, y ∈ constrA (extQRGen 7) ↔ y ∘ tau7e ∈ cA) ∧
      {y : Fin 8 → ℤ | y ∈ constrA (extQRGen 7) ∧ y ⬝ᵥ y = 4}.ncard = 240 :=
  ⟨row_is_corner, qr7_lattice_e8, qr7_roots⟩

/-- **Two different colours meet at exactly one corner of each hand.** -/
theorem meet_once {a b : ZMod 7} (h : a ≠ b) : (∃! c, a ∈ squares c ∧ b ∈ squares c) ∧ ∃! c, a ∈ nonsquares c ∧ b ∈ nonsquares c := by
  have key : ∀ a b : ZMod 7, a ≠ b →
      (∃ c, (a ∈ squares c ∧ b ∈ squares c) ∧ ∀ y, a ∈ squares y ∧ b ∈ squares y → y = c) ∧
        ∃ c, (a ∈ nonsquares c ∧ b ∈ nonsquares c) ∧ ∀ y, a ∈ nonsquares y ∧ b ∈ nonsquares y → y = c := by decide
  exact key a b h

/-- It is the tree's Paley count at 7. -/
theorem paley_seven {d : ZMod 7} (hd : d ≠ 0) : diffCount 7 d = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := four_mul_diffCount 7 (by norm_num) hd
  omega

/-! ## A node in the layer -/

/-- A sixth of a turn multiplies the colour by 3. -/
theorem colour_turn (z : EZ) : colour (ζ * z) = 3 * colour z := by
  rw [map_mul]; congr 1

theorem colour_turns (k : ℕ) (z : EZ) : colour (ζ ^ k * z) = 3 ^ k * colour z := by
  rw [map_mul, map_pow]; congr 1

/-- **After `k` sixths of a turn the seven colours are back exactly when `k` is a multiple of six.** -/
theorem seven_closes_iff (k : ℕ) : (∀ z, colour (ζ ^ k * z) = colour z) ↔ 6 ∣ k := by
  have h3 : (3 : ZMod 7) ^ k = 3 ^ (k % 6) := by
    conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, show (3 : ZMod 7) ^ 6 = 1 by decide, one_pow, one_mul]
  constructor
  · intro h
    have key : ∀ m < 6, (3 : ZMod 7) ^ m = 1 → m = 0 := by decide
    have h2 := h 1
    rw [colour_turns, map_one, mul_one, h3] at h2
    exact Nat.dvd_of_mod_eq_zero (key _ (Nat.mod_lt k (by norm_num)) h2)
  · rintro h z
    rw [colour_turns, h3, Nat.mod_eq_zero_of_dvd h, pow_zero, one_mul]

/-- The tree's hexagonal layer (`RH.EisensteinCount.rot`, pairs `m + n e^{iπ/3}`) in the Eisenstein integers. -/
def lay (v : ℤ × ℤ) : EZ := ⟨v.1 + v.2, v.2⟩

/-- The tree's sixth of a turn is multiplication by `ζ`. -/
theorem lay_rot (v : ℤ × ℤ) : lay (RH.EisensteinCount.rot v) = ζ * lay v := by
  ext <;> simp [lay, ζ, RH.EisensteinCount.rot]

/-- On the layer the colour is `m + 3n` modulo 7, the formula of OpenAI's seven-colouring. -/
theorem colour_lay (v : ℤ × ℤ) : colour (lay v) = (v.1 : ZMod 7) + 3 * (v.2 : ZMod 7) := by
  rw [colour_apply]; simp only [lay]; push_cast; ring

/-- **A node of four sectors keeps the layer's three colours and not its seven.** -/
theorem four_keeps_three : (∀ v, RH.ColourStack.tint (RH.EisensteinCount.rot^[4] v) = RH.ColourStack.tint v) ∧
    ¬ ∀ v, colour (lay (RH.EisensteinCount.rot^[4] v)) = colour (lay v) :=
  ⟨(RH.TwistedNode.closes_iff 4).2 (by decide), fun h => absurd (h (1, 0)) (by decide)⟩

/-! ## The wave on the corners, and `√−7` -/

/-- **A wave on the seven colours added over a corner solves `η² + η + 2 = 0`**, and `−η` solves `x² + 2 = x`, the equation of `ω` on `cm7`. -/
theorem corner_wave {κ : Type} [Field κ] {z : κ} (h7 : z ^ 7 = 1) (h1 : z ≠ 1) :
    (∑ s ∈ squares 0, z ^ s.val) ^ 2 + (∑ s ∈ squares 0, z ^ s.val) + 2 = 0 ∧
      (-∑ s ∈ squares 0, z ^ s.val) ^ 2 + 2 = -∑ s ∈ squares 0, z ^ s.val := by
  have e : ∑ s ∈ squares 0, z ^ s.val = z + z ^ 2 + z ^ 4 := by
    rw [show squares 0 = {1, 2, 4} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl, show (4 : ZMod 7).val = 4 from rfl]
    ring
  have hc := RH.KleinCount.cyclo_seven h7 h1
  rw [e]
  constructor
  · linear_combination 2 * hc + z * h7
  · linear_combination 2 * hc + z * h7

end RH.PlaneSeven
