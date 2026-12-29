import Vendor.Whole.Dec29.YMLight.Outside

/-!
# The Yang–Mills mass gap from the one open input (light layer)

Tom, 2026-12-29: "Light YM layer. Outside YM theorems as named statements; prove the gap target from the one open input, fast compiles".

On the named outside theorems of `Outside.lean`, the target `JointExistenceWithGapAt gauge₃` (existence with a mass gap at SU(3)) follows from one
open input. It comes in two forms:

* **`ym_mass_gap_su3_of_input`**: from `ChainOpen₃` (time slices half a period apart nearly independent on each torus at its own coupling) and Tom's door.
  This is `RH.OneTorusChain.target_su3`.
* **`ym_mass_gap_su3`**: from Tom's door, Alpöge and Sussman's cube bound along the families (`PassageAlong`), and **one inequality on their constant**,
  `K · n⁴ < 1/1280`. Their bound gives the two-cube defect `cubeDefect(ℓn) ≤ 16 K n⁴` (`cubeDefect_le_of_cubeBoundAt`), the box defect is at most the
  two-cube defect (`boxDefect_le_cubeDefect`), so one box of bounded physical size sits on every family (**`physicalBox_of_passageAlong`**), which is
  `ChainOpen₃` (**`chainOpen₃_of_passage`**).
* **`physical_gap_of_passage`**: for every `SU(n + 1)`, with no door, the same inputs give a gap of the transfer spectra in physical units along every
  family: `e^{−Δ a}` with one `Δ > 0`, as the spacing `a → 0`.

**What it teaches.** The short-distance half of the gap is Alpöge and Sussman's renormalisation group, and the passage from lattice to continuum is
Tom's door. What is left is one number: their constant at the passage, below `1/1280`. On the tree's side that is one box of bounded physical size
with defect below `1/80`, and it is the whole of link 5.

**What is not trivial and what is.** `physicalBox_of_passageAlong` assembles proved inequalities (`cubeDefect_le_of_cubeBoundAt`, `boxDefect_le_cubeDefect`)
with the arithmetic `16 · K n⁴ < 1/80`; the rest is the tree's chain (`far_of_physicalBox`, `gap_of_far`, `target_su3`). The open content is the
hypothesis `hsmall`; `TomDoor₃` and `PassageAlong` are outside theorems, named.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OneTorusChain RH.CubeExcess RH.OwnTorus RH.YmChainJoins RH.DefectClimb
open YangMills YangMills.SU3Group

/-- **Their bound at the passage puts one box of bounded physical size on the family.** -/
theorem physicalBox_of_passageAlong {N : ℕ} {K : ℝ} {q n₀ n₁ : ℕ} {ℓphys : ℝ} {T : Tori} (hq : 0 < q) (hK : 0 < K)
    (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) (hℓ : 0 < ℓphys) (h : PassageAlong N K q n₀ n₁ ℓphys T) :
    PhysicalBox N T.l T.β T.a := by
  obtain ⟨hd, h0, h1, h2⟩ := coarseSide_spec hq n₀ n₁
  set n := coarseSide q n₀ n₁ with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 : 0 < 16 * K * (n : ℝ) ^ 4 := by positivity
  refine ⟨ℓphys, 16 * K * (n : ℝ) ^ 4, hℓ, hu0, by linarith, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ0, hcube, hside⟩
  have hL : 2 ≤ ℓ * n := h2.trans (Nat.le_mul_of_pos_left n hℓ0)
  refine ⟨ℓ * n, hL, hside, ?_⟩
  exact (boxDefect_le_cubeDefect N (T.β_nonneg x) hL).trans (cubeDefect_le_of_cubeBoundAt hcube hd h0 h1 (by omega))

/-- **The open input from their bound**: `ChainOpen₃` on every family that carries their cube bound at the passage. -/
theorem chainOpen₃_of_passage {Fam : Set Tori} {K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (hK : 0 < K)
    (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280)
    (h : ∀ T ∈ Fam, ∃ ℓphys : ℝ, 0 < ℓphys ∧ PassageAlong 3 K q n₀ n₁ ℓphys T) : ChainOpen₃ Fam :=
  chainOpen₃_of_physicalBox fun T hT => by
    obtain ⟨ℓphys, hℓ, hp⟩ := h T hT
    exact physicalBox_of_passageAlong hq hK hsmall hℓ hp

/-- **Existence with a mass gap at SU(3) from the one input `ChainOpen₃`** and Tom's door. -/
theorem ym_mass_gap_su3_of_input {Fam : Set Tori} (door : TomDoor₃ Fam) (h : ChainOpen₃ Fam) : JointExistenceWithGapAt gauge₃ :=
  target_su3 door h

/-- **Existence with a mass gap at SU(3)** from Tom's door, Alpöge and Sussman's cube bound at the passage along the families, and one inequality on
their constant, `K · n⁴ < 1/1280`. -/
theorem ym_mass_gap_su3 {Fam : Set Tori} {K : ℝ} {q n₀ n₁ : ℕ} (door : TomDoor₃ Fam) (hq : 0 < q) (hK : 0 < K)
    (h : ∀ T ∈ Fam, ∃ ℓphys : ℝ, 0 < ℓphys ∧ PassageAlong 3 K q n₀ n₁ ℓphys T)
    (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) : JointExistenceWithGapAt gauge₃ :=
  target_su3 door (chainOpen₃_of_passage hq hK hsmall h)

/-- **A gap in physical units for every `SU(N)`**, with no door: along a family carrying their bound at the passage, with `K · n⁴ < 1/1280`, the transfer
spectra have one ratio `e^{−Δ a}`, `Δ > 0`, as the spacing goes to zero. -/
theorem physical_gap_of_passage {N : ℕ} {K : ℝ} {q n₀ n₁ : ℕ} {ℓphys : ℝ} {T : Tori} (hq : 0 < q) (hK : 0 < K)
    (hsmall : K * (coarseSide q n₀ n₁ : ℝ) ^ 4 < 1 / 1280) (hℓ : 0 < ℓphys) (h : PassageAlong N K q n₀ n₁ ℓphys T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer N (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_passageAlong hq hK hsmall hℓ h))

end RH.YMLight
