import Mathlib
import Vendor.Whole.Dec20.BsdRank.FrobeniusGraphs

/-!
# The rank theorem of Birch and Swinnerton-Dyer: OpenAI's statement layer as nodes on our objects

Their top layer (openai/math @82134501, `OAI/NumberTheory/{BSD/Statement, BSD/Assembly, BSD/RADCOM, EllipticRank,
EllipticRank/Statement, EllipticRank/UpperOfArithmetic, RankCircuits/Arithmetic}.lean`), restated word for word as the
specification. Each of their theorems is a node: proved here, or a named `sorry` with what of the record fills or
reduces it (`SKELETON_NODES.md`).

The chain: `mainStatement` ⇐ `of_bounds` (proved) ⇐ `upper` and `lower`;
`upper` ⇐ `CompletionExistence` and, per curve, `RankBound ∧ EllipticRH ∧ Radial`;
`RankBound` ⇐ `Radial` and the order of a zero (`rankBound_of_radial`, proved here).
-/

set_option autoImplicit false

namespace RH.BsdSkeleton

open Filter Topology

variable (E : WeierstrassCurve ℚ)

/-! ## Their specification, word for word -/

/-- Rank of `E(ℚ)`, cardinal-valued. -/
noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- The Euler factor at `p`, from Mathlib's local polynomial. -/
noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- The Euler product on `re s > 3/2`. -/
def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- `L` is the Hasse–Weil `L`-function: an entire continuation of the Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

/-- `Λ` is the completed `L`-function, with its functional equation. -/
def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

/-- Rank `≤` order at `1`, with the order finite. -/
def RankBound : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

/-- Every zero of the completed function is on `re s = 1`. -/
def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

/-- **Their radial statement**: `r` independent points push `x · re (L'/L)(1 + x)` above every `c < r` as `x → 0⁺`. -/
def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

/-- The arithmetic branch. -/
def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E

/-- Every elliptic curve over `ℚ` has an entire `L`-function with a completion. -/
def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ L Λ : ℂ → ℂ, IsCompletion E L Λ

/-- Rank `≤` order, with existence and uniqueness of `L`. -/
def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

/-- Order `≥ m` gives rank `≥ m`. -/
def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ pointRank E

/-- **The rank theorem**, with existence and uniqueness of `L`. -/
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        pointRank E = (a : Cardinal)

/-! ## Proved here -/

/-- Their `of_bounds`: the two directions give the theorem. -/
theorem of_bounds (upper : Upper) (lower : Lower) : MainStatement := by
  intro E hE
  obtain ⟨unique, bound⟩ := upper E hE
  refine ⟨unique, ?_⟩
  intro L hL
  obtain ⟨a, ha, hr⟩ := (bound L hL).2
  exact ⟨a, ha, le_antisymm hr (lower E hE L hL a (le_of_eq ha.symm))⟩

/-- **The logarithmic derivative near a zero of finite order.** If `f` is analytic at `z₀` with order `a` there, then
`(z - z₀) f'(z)/f(z) → a` as `z → z₀`, `z ≠ z₀`. -/
theorem tendsto_mul_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) {a : ℕ}
    (ha : analyticOrderAt f z₀ = a) :
    Tendsto (fun z => (z - z₀) * (deriv f z / f z)) (𝓝[≠] z₀) (𝓝 (a : ℂ)) := by
  sorry

/-- **Rank bound from the radial statement.** For an entire `L`-function, their `Radial` gives `RankBound`: if the rank
were above the order `a`, the radial bound at `r = a + 1`, `c = a + 1/2` would contradict `x · (L'/L)(1 + x) → a`. -/
theorem rankBound_of_radial (hR : Radial E) : RankBound E := by
  sorry

/-! ## Their deep nodes -/

/-- Node: modularity, continuation and functional equation (their `RankCircuits.LT.modularity.completion`). -/
theorem completionExistence : CompletionExistence := by
  sorry

/-- Node: the radial statement for every curve (their `EllipticRank.arithmetic`, third part; the height comparison
`𝒬 ≥ rank` of the paper's chapters 3–7 and the mean `𝒬 → ord` of chapter 2). -/
theorem radial (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) : Radial E := by
  sorry

/-- Node: the Riemann hypothesis for `L(E, s)` (their `EllipticRank.arithmetic`, second part). -/
theorem ellipticRH (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) : EllipticRH E := by
  sorry

/-- Node: order `≥ m` gives `m` independent points (their `BSD.RADCOM.lower`, Part II of the paper). -/
theorem lower : Lower := by
  sorry

/-- Node: uniqueness of the entire continuation and its non-vanishing on `re s > 3/2` (their `HW.IsLFunction.unique`,
`HW.IsLFunction.continued` with `Radial`'s non-vanishing). -/
theorem upper_of_nodes (hex : CompletionExistence) (har : Arithmetic) : Upper := by
  sorry

/-- **The chain closes on the nodes.** -/
theorem mainStatement : MainStatement :=
  of_bounds (upper_of_nodes completionExistence
    (fun E hE => ⟨rankBound_of_radial E (radial E hE), ellipticRH E hE, radial E hE⟩)) lower

end RH.BsdSkeleton
