import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec30.ShannonGravity.LatticeStiffness

/-!
# Thesis chapter 12 (September text), §12.1.2 and §12.2.1: the depth `214 = 2·107` is the lattice's stiffness ratio

The chapter: "α and G are two elastic responses of one substrate: EM the transverse shear, gravity the compression … related by
the golden-power stiffness ratio", with the gravitational backbone `φ^{−214} = (φ^{−107})²`, "the double copy", whose factor 2
the chapter derives three ways and leaves open as "one or two factors of two".

The tree defines the lattice's stiffness (`RH.LatticeStiffness.Stiff`, Tom 2026-12-30 "just keep it simple lattice stiffness"):
a ring of points of the modular table tied by its own springs `Σ d(z_i, z_{i+1})²`, one point moved by a twist (shear, `z ↦ z + t`)
or a squeeze (height times `eᵗ`). Squeeze has stiffness `2` at every shape, shear `2/y²` (`shear_stiffness`, `squeeze_stiffness`),
and at the golden hole of rung `n` shear over squeeze is `φ^{−2n}` (`golden_stiffness`).

Here, joined by name:
* **`rung_stiffness`**: at every golden rung `n ≥ 1` both stiffnesses exist and their ratio is `φ^{−2n} = (φ^{−n})²`.
* **`electron_rung`**: at the chapter's electron rung `n_e = 107` the ratio is `φ^{−214} = (φ^{−107})²`, and `(25/27)` times it is the
  chapter's `α_G = (25/27)φ^{−214}` (the identification of that number with `G m_e²/ħc` is **speculative**, as in the chapter).
* **`proper_equal`**: in proper length (a twist by `t·y`) shear has stiffness `2`, the same as squeeze.

**What it teaches.** The factor two in `214 = 2·107` is the square in the metric `(dx² + dy²)/y²`: the twist's stiffness is
`2/y²`, and on the golden rung `y² = A₊/A₋ = φ^{2n}` (`outer_sq`, `area_ladder`). One rung of the ladder is `φ` in `y` and
`φ²` in the stiffness ratio, so the coupling's exponent is twice the rung. That is the chapter's "the factor of two is the
height's square" (§12.2.1, receipt 25) in the tree's own object, and it answers its Open Problem "one or two factors of two" for
this route: one, the square of the hyperbolic metric. `proper_equal` says the two moduli differ only through the unit of shear,
one whole twist of the circle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh12.Stiffness

open UpperHalfPlane RH.FabricEntropy RH.KerrComplexTime RH.HalphenFlow RH.GravityLaw.ManyPoints RH.StateCount RH.KerrPhase
  RH.LatticeStiffness Real

/-- The outer-horizon point `i r₊/a` of the golden hole of rung `n`. -/
def goldPt (n : ℕ) (hn : 1 ≤ n) : ℍ :=
  iy (rp (goldM n) (goldA n) / goldA n) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hn).1 (gold_sub hn).2) (gold_sub hn).2)

/-- **At every golden rung shear over squeeze is `φ^{−2n} = (φ^{−n})²`.** -/
theorem rung_stiffness {m n : ℕ} (hn : 1 ≤ n) (i : Fin (m + 2)) :
    ∃ k l : ℝ, Stiff (fun t => coupling (ring i (goldPt n hn) (t +ᵥ goldPt n hn))) k ∧
      Stiff (fun t => coupling (ring i (goldPt n hn) (squeeze t (goldPt n hn)))) l ∧
      k / l = goldenRatio⁻¹ ^ (2 * n) ∧ goldenRatio⁻¹ ^ (2 * n) = (goldenRatio⁻¹ ^ n) ^ 2 := by
  have hk := shear_stiffness i (goldPt n hn)
  have hl := squeeze_stiffness i (goldPt n hn)
  exact ⟨_, _, hk, hl, golden_stiffness hn i hk hl, by ring⟩

/-- **At the electron rung `n_e = 107`**: `φ^{−214} = (φ^{−107})²`, and `(25/27)` of it is the chapter's `α_G` (speculative as a
value of `G m_e²/ħc`). -/
theorem electron_rung {m : ℕ} (i : Fin (m + 2)) :
    ∃ k l : ℝ, Stiff (fun t => coupling (ring i (goldPt 107 (by norm_num)) (t +ᵥ goldPt 107 (by norm_num)))) k ∧
      Stiff (fun t => coupling (ring i (goldPt 107 (by norm_num)) (squeeze t (goldPt 107 (by norm_num))))) l ∧
      k / l = goldenRatio⁻¹ ^ 214 ∧ goldenRatio⁻¹ ^ 214 = (goldenRatio⁻¹ ^ 107) ^ 2 ∧
      25 / 27 * (k / l) = 25 / 27 * (goldenRatio ^ 214)⁻¹ := by
  obtain ⟨k, l, hk, hl, h, -⟩ := rung_stiffness (m := m) (n := 107) (by norm_num) i
  refine ⟨k, l, hk, hl, h, by ring, ?_⟩
  rw [h, inv_pow]

/-- **In proper length the two stiffnesses are equal**: a twist by `t·y` has stiffness `2`. -/
theorem proper_equal {m : ℕ} (i : Fin (m + 2)) (z : ℍ) :
    Stiff (fun t => coupling (ring i z ((z.im * t) +ᵥ z))) 2 ∧ Stiff (fun t => coupling (ring i z (squeeze t z))) 2 :=
  ⟨proper_shear i z, squeeze_stiffness i z⟩

end RH.ThesisCh12.Stiffness
