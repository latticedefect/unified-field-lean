# Colour at one point of space (2027-01-02)

Tom, 2027-01-02: "should we build up from the basics", then "Colour at one point". The first rung of the gauge ladder:
one point, then one point with gravity, then light on the Gowdy circle, then colour on it.

`SU(2)` fields constant in space are three vectors `A₁, A₂, A₃ ∈ ℝ³`. The energy at the coupling `g` is
`H_g = −(g²/2) Δ + (1/2g²) Σ_{i<j} |Aᵢ × Aⱼ|²` on `L²(ℝ⁹)`. (Simon, 1983.)

## Fixed statements (`Vendor/Whole/Jan02/ColourPoint/`, `RH.ColourPoint`)

1. **The inequality.** For every smooth `f` of compact support, `E₁(f) ≥ ∫ (Σ |Aᵢ| − 3) |f|²`: the field at right angles to `A` oscillates at the rate `|A|`.
2. **Compact.** The states of bounded energy are a compact set: the form domain embeds compactly in `L²`.
3. **Discrete levels.** At every `g > 0` there is a Hilbert basis of eigenstates, levels `λ₀ ≤ λ₁ ≤ … → ∞`, `λ₀ > 0`.
4. **Scaling.** `λ_n(g) = g^(2/3) λ_n(1)`.
5. **The gap.** `λ₀(g) < λ₁(g)`: one vacuum, positive almost everywhere, unchanged by turning the colours.
6. **Light.** With one colour the commutator is zero: for every `ε > 0` there are infinitely many orthonormal states of energy at most `ε`, so there is no list of levels and no gap.
7. **Classically nothing holds it.** The energy is zero on fields of every size that line up.

Not in it: any volume dependence. This is one point; it says nothing of `SmallBox` at large `β` or of the gap on `ℝ⁴`.

## Log

| Statement | Status | Lean |
|---|---|---|
| 1 the inequality | proved | `Colour.lean`, `commutator_holds` |
| 2 compact | proved | `Compact.lean`, `compact_form`; `colour_compact` |
| 3 levels | proved | `Levels.lean`, `exists_levels`, `level_pos` |
| 4 scaling | proved | `level_scaling` |
| 5 the gap, one colourless vacuum | proved | `Vacuum.lean`, `first_lt_second`; `OnePoint.lean`, `gap_pos`, `vacuum_colourless` |
| 6 light | proved | `Light.lean`, `light_low`, `light_no_levels` |
| 7 classically free | proved | `flat` |
| the potential is the tree's `strength` | proved | `Join.lean`, `potential_is_strength` |

Recorded as join 1115. Next rung: the same field at one point of a universe that moves (Root I with colour).
