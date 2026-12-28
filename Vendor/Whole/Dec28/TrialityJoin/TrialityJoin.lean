import Vendor.Whole.Dec26.RootInputs.PrimeSumDoor
import Vendor.Whole.Dec26.RootInputs.Now

/-!
# Triality to Root I's zeros: the symmetric cube as the triality input

Tom, 2026-12-28: "you're not being creative enough", "the trialitity", "Write the join", "Sym³ named as the triality input;
WaveFirstLayerSum left open".

**Triality and the cube.** The outer automorphism of order three of `D₄` (`Spin(8)`), which permutes the three outer nodes of its
Dynkin diagram, is the symmetry behind the triple product `L(s, π × π × π)` of a form `π` on `GL₂` (Garrett; Piatetski-Shapiro–
Rallis; the Langlands–Shahidi method on `D₄`, whose Levi `GL₂³/Δ` acts on the unipotent radical by `2 ⊗ 2 ⊗ 2`). By
Clebsch–Gordan `π ⊗ π ⊗ π = Sym³ π ⊕ 2 (π ⊗ ω)`; at a prime, with Satake parameters `α, β`, `αβ = 1`, the first coefficient reads
`(α + β)³ = (α³ + α²β + αβ² + β³) + 2(α + β)` (`triple_decomp`). Through the triple products Kim and Shahidi proved that `Sym³ π`
is automorphic on `GL₄` for every cuspidal `π` on `GL₂`, Maass forms included, and Jacquet–Shalika's Rankin–Selberg theory on
`GL₄` makes its coefficients square-summable for `σ > 1`. That is the tree's rung three, `RH.ColeyProblems.SymPowBorn 3`, the way
rung two `SymPowBorn 2` is Gelbart–Jacquet's lift with Jacquet–Shalika's bound (`ramanujanExponent_quarter`).

**The join.** `SymCubeLift` names it. With the tree's doors:
* `ramanujanExponent_sixth`: every Satake parameter of every wave is at most `p^{1/6}` (`ramanujanExponent_of_symPowBorn` at `k = 3`);
* `waveZerosOnLine_of_triality`: with the first-layer bound for every wave (`RH.PrimeLayer.WaveFirstLayerSum`, left open), Root I's
  `WaveZerosOnLine` (`RH.PrimeLayer.waveZerosOnLine_of_firstLayer_born`);
* `zeros_on_line_of_triality`: so every zero of every wave's `Λ` is on its centre line (`RH.GravityLaw.Root.zeros_on_line_now`).

The door needs the exponent `1/6`; the cube gives `1/(2·3) = 1/6` exactly, without Ramanujan. Kim–Shahidi's own bound `5/34` and
Kim–Sarnak's `7/64` (which needs `Sym⁴`, from `E`-type groups, not from triality) are below it and not needed.
-/

set_option autoImplicit false

noncomputable section

open RH.BilliardBound
open RH.ColeyProblems (SymPowBorn symPowCoef RamanujanExponent)
open RH.GravityLaw.WaveRamanujan (WaveZerosOnLine)

namespace RH.TrialityJoin

/-- **The triality decomposition at a prime**: for Satake parameters `α, β` with `αβ = 1`, the trace of `π ⊗ π ⊗ π` is the trace
of `Sym³ π` plus twice the trace of `π`: `(α + β)³ = (α³ + α²β + αβ² + β³) + 2(α + β)`. -/
theorem triple_decomp {R : Type*} [CommRing R] (α β : R) (h : α * β = 1) :
    (α + β) ^ 3 = (α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3) + 2 * (α + β) := by
  linear_combination 2 * (α + β) * h

/-- **The triality input**: the symmetric cube of every wave is automorphic on `GL₄` (Kim–Shahidi, through the triple product
`L`-functions of `D₄` triality) with Jacquet–Shalika's Rankin–Selberg convergence, stated as what it gives: the tree's rung three,
Born positivity of `Sym³` (`SymPowBorn 3`: for every wave the `Sym³` coefficients, `h_e` in `α³, α²β, αβ², β³` at `p^e`, are
square-summable against `n^{−σ}` for every `σ > 1`). Not in the tree. -/
def SymCubeLift : Prop := SymPowBorn 3

/-- **The exponent `1/6` from the triality input.** -/
theorem ramanujanExponent_sixth (h : SymCubeLift) : RamanujanExponent (1 / 6) := by
  have h' := RH.ColeyProblems.ramanujanExponent_of_symPowBorn (by norm_num : 0 < 3) h
  norm_num at h' ⊢
  exact h'

/-- **Root I's `WaveZerosOnLine` from the triality input and the first-layer bound.** -/
theorem waveZerosOnLine_of_triality (h : SymCubeLift)
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → RH.PrimeLayer.WaveFirstLayerSum lam) :
    WaveZerosOnLine :=
  RH.PrimeLayer.waveZerosOnLine_of_firstLayer_born h hF

/-- **Every zero of every wave's `Λ` is on its centre line**, from the triality input and the first-layer bound. -/
theorem zeros_on_line_of_triality (h : SymCubeLift)
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → RH.PrimeLayer.WaveFirstLayerSum lam) :
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 :=
  RH.GravityLaw.Root.zeros_on_line_now (waveZerosOnLine_of_triality h hF)

end RH.TrialityJoin
