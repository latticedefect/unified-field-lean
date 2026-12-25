import Vendor.Whole.Dec25.HurwitzWalk.Equidistribution
import Vendor.Whole.Dec25.SpinCharacters.HurwitzLaw

/-!
# One hypothesis: Deligne's bound for the eigenforms on `Γ₀(2)` gives every Ramanujan statement of the Hurwitz walk

Three bodies of work built on Eichler's link each state their own bound of Ramanujan type:
* `RH.HurwitzWalk.RamanujanAtTwo n p` (`Ramanujan.lean`): the unit-invariant joint eigenvalues at `p` are at most
  `2 p^{(n+1)/2}`; equivalent to the operator bound, the walk's bound `2√p/(p+1)`, the real angle, the roots, the local zeros
  on the line and the hole with no two real horizons (`Shapes.lean`, `LocalRH.lean`).
* `RH.SpinCharacters.HurwitzRamanujan` (`HurwitzMoments.lean`): `|heckeTr n p| ≤ C √p^{n+1}` for every `n ≥ 1`.
* `RH.SpinCharacters.FormsRamanujan`: Deligne's bound for every normalized Hecke eigenform of weight `n + 2` on `Γ₀(2)`.

**Here.** They are one hypothesis: `FormsRamanujan` gives `RamanujanAtTwo n p` for every `n ≥ 1` and odd prime `p`
(`ramanujanAtTwo_of_forms`, by `ramanujanAtTwo_iff_coeff` and Part C's `isNormalizedEigenformWt_of`), which gives
`HurwitzRamanujan` with `C = 48 invDim n` (`hurwitzRamanujanAt_of_walk`). So from Deligne's bound at level 2 alone
(`deligne_at_two_gives_all`): the walk's bound at every spin and odd prime; the Hurwitz points of norm `p^k` equidistribute
for the character of every spin `n ≥ 1` as `k → ∞`; and the Hurwitz angles at `p` follow the Sato–Tate law as `p → ∞`.

Nothing here proves Deligne's bound; it is not in the tree for weight `≥ 3`. Used by name: `ramanujanAtTwo_iff_coeff`,
`rpow_eq_sqrt_pow`, `heckeTr_le_of_ramanujan`, `equidistribution_of_ramanujan` (this folder),
`RH.EichlerLink.isNormalizedEigenformWt_of`, `RH.SpinCharacters.hurwitz_satoTate`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.SpinCharacters Filter Topology

/-- **Deligne's bound for the forms gives the walk's bound**, at every spin `n ≥ 1` and odd prime. -/
theorem ramanujanAtTwo_of_forms (h : FormsRamanujan) {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p := by
  rw [ramanujanAtTwo_iff_coeff hn p]
  intro a ha g hg
  rw [rpow_eq_sqrt_pow]
  exact h n hn g (isNormalizedEigenformWt_of n a ha g hg) p hp hp2

/-- **The walk's bound at every odd prime gives the bound for the character sums**, with `C = 48 invDim n`. -/
theorem hurwitzRamanujanAt_of_walk {n : ℕ} (h : ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) :
    HurwitzRamanujanAt n := by
  refine ⟨48 * (invDim n : ℝ), fun p hp hp2 => ?_⟩
  have h1 := heckeTr_le_of_ramanujan (h p hp hp2)
  rwa [rpow_eq_sqrt_pow] at h1

/-- **One hypothesis.** From Deligne's bound for the eigenforms on `Γ₀(2)`: the walk's bound at every spin `n ≥ 1` and odd
prime; the bound for the character sums; the Hurwitz points of norm `p^k` equidistribute for every spin `n ≥ 1`; and the
Hurwitz angles at `p` tend to the Sato–Tate law as `p → ∞`. -/
theorem deligne_at_two_gives_all (h : FormsRamanujan) :
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ∧
    HurwitzRamanujan ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → Tendsto (fun k => charAvg n (p ^ k)) atTop (𝓝 0)) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..Real.pi, f θ * RH.HeckeAngleLaw.haar θ| < ε := by
  have hw : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p :=
    fun n hn p hp hp2 => ramanujanAtTwo_of_forms h hn hp hp2
  have hR : HurwitzRamanujan := fun n hn => hurwitzRamanujanAt_of_walk (hw n hn)
  exact ⟨hw, hR, fun n hn p hp hp2 => equidistribution_of_ramanujan hp hp2 (hw n hn p hp hp2),
    fun f hf => hurwitz_satoTate hR hf⟩

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.ramanujanAtTwo_of_forms
#print axioms RH.HurwitzWalk.hurwitzRamanujanAt_of_walk
#print axioms RH.HurwitzWalk.deligne_at_two_gives_all
