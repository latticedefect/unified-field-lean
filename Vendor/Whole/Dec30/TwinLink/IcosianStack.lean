import Vendor.Whole.Dec30.TwinLink.ChiralStack
import Vendor.Whole.Dec30.TwinLink.ScrewStack
import Vendor.Whole.Dec30.TwinLink.FrameStack
import Vendor.Whole.Dec24.ColourLattice.Eisenstein

/-!
# The icosians and ABC stacking: the screw is Eisenstein, its axis is the frames' stacking axis

Tom, 2026-12-30: "what about icosin and the abc", "prove it".

Join 528 put every twin pair in the stacking positions `C, A, B` of E8's three-fold screw `C¹⁰` (`ChiralStack.lean`). This
file says what the screw is and where its axis points.

* **The screw is Eisenstein.** `(1 − C¹⁰)(1 − C²⁰) = 3`, `|det(1 − C¹⁰)| = 81 = 3⁴`, no vector fixed (`ScrewStack.lean`,
  E8Fold's `c10_no_fixed_vendored`): E8 is a lattice over `ℤ[ω]` of rank 4, and on the icosians `1 − C¹⁰` is `x ↦ x(1 + ω)`,
  of norm 3.
* **`screw_zeta3`**: `C²⁰ = x ↦ x ζ₃` and `C¹⁰ = x ↦ x ζ₃²`, with `ζ₃` the colour lattice's own `eisEmbed (z K)`, the
  generator of `𝓞(ℚ(ζ₃))` inside the quaternions (`RH.ColourLattice.eisEmbed_z`). The twin stack of join 528 is a power of
  the colour group's `ζ₃`.
* **Its axis is `(1, 1, 1)`** (`omega_axis`): the screw's unit is `ω = ½(1 + i + j + k)`, and conjugating by it turns the
  imaginary quaternions a third of a turn about `(1, 1, 1)`, `x i + y j + z k ↦ z i + x j + y k`.
* **The frames stack along that axis** (`FrameStack.lean`): the twelve frames' axes (the fifth units' imaginary parts, the
  icosahedron) lie at heights `φ², φ⁻¹, −φ⁻¹, −φ²`, three each, in the positions `B C B C`, all turned by one twist,
  `E₆ = 256 √5 h`; at the mirror stage of the jitterbug the twist is the other way, `E₆ = −256 √5 h`. The close packing it comes
  from is `B A C` with no twist.
* **`icosian_stack_chain`**: for every table wave, the twin link, the twin stack on the screw, the screw's Eisenstein facts,
  its `ζ₃` and its axis, and the frames' stacking along it with both hands.

**What it teaches.** One unit, `ω = ½(1 + i + j + k)`, does two jobs. Multiplying by it on the right is the three-fold screw
of E8's Coxeter element, a complex structure under which E8 is a rank-4 Eisenstein lattice and every twin pair stacks
`C, A, B`. Conjugating by it is the three-fold rotation about `(1, 1, 1)`, the axis along which the twelve frames stack
`B C B C` with one twist, whose hand is the sign of `√5`. The stacking of the twin chain and the stacking of the icosians
are one axis.

**What was there**, used by name: `wave_twin_link`, `twin_stack` (join 528); `RH.Connect.E8Fold.c10_no_fixed_vendored`;
`RH.ColourLattice.eisEmbed`, `eisEmbed_z`, `RH.EisensteinCount.z` (Dec24, Dec22); `screw_norm`, `screw_det`,
`screw_icosian`, `omega_axis`, `omega_sq_value` (`ScrewStack.lean`); `frames_stack`, `golden_stack`, `mirror_stack`
(`FrameStack.lean`); `stack_readings`, `LayerA`, `LayerB`, `LayerC` (`CoxeterStack.lean`).

**Triviality check.** `screw_zeta3` is `stack_readings` with `ω² = ½(−1 + i + j + k)` matched to the colour lattice's
embedding. The content is that the twin chain's screw, the colour group's `ζ₃` and the frames' stacking axis are one
quaternion.

**NOT HERE**: that `E8/(1 − C¹⁰)E8 ≅ 𝔽₃⁴` carries the tetracode of `RH.ColourStack.word_steps`; only its order, `81`, is
proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell RH.TwelveRound
open RH.BilliardBound (HeckeRec HeckeWave)
open scoped Matrix

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **The screw is the colour lattice's `ζ₃`**: `C²⁰ = x ↦ x ζ₃`, `C¹⁰ = x ↦ x ζ₃²`, with `ζ₃ = eisEmbed (z K)`. -/
theorem screw_zeta3 (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 20 *ᵥ v))) =
      R φ (ico (coxW *ᵥ v)) * RH.ColourLattice.eisEmbed K (RH.EisensteinCount.z K) ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 10 *ᵥ v))) =
      R φ (ico (coxW *ᵥ v)) * RH.ColourLattice.eisEmbed K (RH.EisensteinCount.z K ^ 2) := by
  have hz : RH.ColourLattice.eisEmbed K (RH.EisensteinCount.z K) = R φ omega6 ^ 2 := by
    rw [RH.ColourLattice.eisEmbed_z, omega_sq_value, RH.QuaternionRung.qmk]
  refine ⟨?_, ?_⟩
  · rw [(stack_readings v).2.1, hz]
  · rw [(stack_readings v).1, map_pow, hz, ← pow_mul]

/-- **The icosians and ABC stacking.** For every table wave: the twin link; every twin pair stacks `C, A, B` on the screw
`C¹⁰`; the screw makes E8 Eisenstein (`(1 − C¹⁰)(1 − C²⁰) = 3`, index `81`, no fixed vector, `x ↦ x(1 + ω)` of norm 3); it
is the colour lattice's `ζ₃`; its unit turns about `(1, 1, 1)`; along that axis the twelve frames stack in four layers with
one twist, `E₆ = 256 √5 h`, and the mirror stage twists the other way. -/
theorem icosian_stack_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- every twin pair stacks C, A, B on the screw
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 5 ≤ p → LayerC p ∧ LayerA (p + 1) ∧ LayerB (p + 2)) ∧
    -- the screw makes E8 an Eisenstein lattice
    ((1 - RH.Connect.E8Fold.coxE8 ^ 10) * (1 - RH.Connect.E8Fold.coxE8 ^ 20) = 3 ∧
      (1 - RH.Connect.E8Fold.coxE8 ^ 20) * (1 - RH.Connect.E8Fold.coxE8 ^ 10) = 3) ∧
    ((1 - RH.Connect.E8Fold.coxE8 ^ 10).det).natAbs = 81 ∧
    (∀ v : Fin 8 → ℚ, (RH.Connect.E8Fold.cQ ^ 10) *ᵥ v = v → v = 0) ∧
    (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ ((1 - RH.Connect.E8Fold.coxE8 ^ 10) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * (1 + R φ omega6)) ∧
    Quaternion.normSq (1 + R φ omega6) = 3 ∧
    -- the screw is the colour lattice's ζ₃
    (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] (v : Fin 8 → ℤ),
      R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 20 *ᵥ v))) =
        R φ (ico (coxW *ᵥ v)) * RH.ColourLattice.eisEmbed K (RH.EisensteinCount.z K)) ∧
    -- its unit turns about (1, 1, 1)
    (R φ omega6 = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∧
      ∀ x y z : ℝ, R φ omega6 * ⟨0, x, y, z⟩ * star (R φ omega6) = ⟨0, z, x, y⟩) ∧
    -- the twelve frames stack along (1, 1, 1) in four layers, with one twist
    (∀ z ∈ fifths,
      ((htR (axisOf z) = φ ^ 2 ∧ handR (axisOf z) = 1) ∨ (htR (axisOf z) = φ⁻¹ ∧ handR (axisOf z) = -φ ^ 3) ∨
        (htR (axisOf z) = -φ⁻¹ ∧ handR (axisOf z) = φ ^ 3) ∨ (htR (axisOf z) = -φ ^ 2 ∧ handR (axisOf z) = -1)) ∧
      e6R (axisOf z) = 256 * √5 * handR (axisOf z)) ∧
    -- the two golden stages are the two hands of the twist
    (∀ c ∈ contacts 2, e6R (stretch φ c) = 256 * √5 * handR (stretch φ c) ∧
      e6R (stretch φ⁻¹ c) = -(256 * √5 * handR (stretch φ⁻¹ c))) := by
  refine ⟨wave_twin_link hw, fun p hp hq h5 => ?_, screw_norm, screw_det, RH.Connect.E8Fold.c10_no_fixed_vendored,
    fun v => (screw_icosian v).1, (screw_icosian 0).2.2, fun K _ _ _ v => (screw_zeta3 K v).1,
    ⟨(omega_axis 0 0 0).1, fun x y z => (omega_axis x y z).2⟩, frames_stack,
    fun c hc => ⟨(golden_stack c hc).2, (mirror_stack c hc).2⟩⟩
  obtain ⟨-, a, b, c, -⟩ := twin_stack hp hq h5
  exact ⟨a, b, c⟩

end RH.TwinLink
