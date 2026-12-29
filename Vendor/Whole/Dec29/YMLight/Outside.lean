import Vendor.Whole.Dec28.OneTorusChain.ChainSU3
import Vendor.Whole.Dec28.BoundedExcess.CubeGap

/-!
# The Yang–Mills outside theorems, as named statements (light layer)

Tom, 2026-12-29: "Light YM layer. Outside YM theorems as named statements; prove the gap target from the one open input, fast compiles".

This file states, on the tree's lattice (`boxZ`, `transfer`, the families `Tori`), the outside theorems the mass gap is built on. It imports
the tree's chain (`OneTorusChain.ChainSU3`, about 170 tree modules) and the cube bound's file (`BoundedExcess.CubeGap`), not the outside cones.

**The ledger of outside Yang–Mills theorems.**

| statement | source | what it gives | here |
|---|---|---|---|
| `JointExistence` | OpenAI, submission of 2026-10-28, `Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean:186` | existence of the 4D theory | inside Tom's door |
| `History.Transfer`, `Running`, `reaches` | OpenAI, `YM/RG/History.lean` (`intake/raw/yangmills_ym/`) | the coupling runs down every level to `bar > 650000` | not used by the chain |
| `continuum_limit` | Alpöge and Sussman, `ethanwsussman/QFT@d4fb857`, `YM4_general_v1/Challenge.lean:258` | a nontrivial continuum limit with the Osterwalder–Schrader axioms, for every compact simple group; its `cluster` has no rate, so no gap | not used by the chain |
| `CubeBound` | Alpöge and Sussman, same repository, `Solution/Ultraviolet/RectangularTori/UVCube.lean` | `log Z(nℓ)·m⁴/n⁴ − log Z(mℓ) ≤ C(1 + log x)·m⁴` while their running coupling is above its floor | **`PassageAlong`** below |
| `jointExistenceWithGapAt_of_periodRateAt` | Tom, `latticedefect/ym_gap`, `YMGap/PeriodRateConnected.lean` | existence with a mass gap from the period rate along the families | **`TomDoor₃`** below (`RH.OneTorusChain.Door₃`) |

* **`TomDoor₃ Fam`**: Tom's door at SU(3), the period rate along the families `Fam` gives existence with a mass gap.
* **`PassageAlong N K q n₀ n₁ ℓphys T`**: Alpöge and Sussman's cube bound at the passage, read along a family `T` whose lattice spacing follows their
  running coupling. Eventually along the family some block scale `ℓ` carries their bound with one constant `K` (`CubeBoundAt`, proved to be theirs
  at `SU(N)`: `RH.CubeExcess.Theirs.cubeBoundAt_iff_theirs`), and the coarse torus of that block has physical size at most `ℓphys`. Their
  `passage_slope` (`β/K(β) → (11 C_A/24π²) log side`) makes the passage block `e^{(24π²/11C_A)β}` lattice sites, which the spacing of a family
  that follows asymptotic freedom turns into a fixed length. That reading is not Lean; this statement takes its outcome.

**The one open input** (`Gap.lean`): `K · n⁴ < 1/1280` for their constant `K` at the coarse side `n = coarseSide q n₀ n₁`. Their bound grows like `n⁴`,
and nothing in the record shows the constant below the threshold. By `RH.WeakCoupling.torusExcess_dichotomy` reaching it is the gap at that coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open RH.OneTorusChain RH.CubeExcess RH.OwnTorus RH.YmChainJoins

/-- **Tom's door at SU(3)** (`latticedefect/ym_gap`, `YMGap/PeriodRateConnected.lean`): the period rate along the families gives existence with a mass
gap. A theorem in ym_gap's build, a named statement here. -/
abbrev TomDoor₃ (Fam : Set Tori) : Prop := Door₃ Fam

/-- **Alpöge and Sussman's cube bound at the passage, along a family whose spacing follows their running**: eventually along `T`, some block scale `ℓ`
carries `CubeBoundAt` with the constant `K`, and the coarse torus of side `ℓ · coarseSide q n₀ n₁` has physical size at most `ℓphys`. -/
def PassageAlong (N : ℕ) (K : ℝ) (q n₀ n₁ : ℕ) (ℓphys : ℝ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ ℓ : ℕ, 0 < ℓ ∧ CubeBoundAt N (T.β x) K q n₀ n₁ ℓ ∧
    T.a x * ((ℓ * coarseSide q n₀ n₁ : ℕ) : ℝ) ≤ ℓphys

end RH.YMLight
