# Gravity and colour at one point (2027-01-02)

Tom, 2027-01-02: "Next step", after `dag/plans/2027-01-02_colour_at_one_point.md` (join 1115). The second rung: the `SU(2)` field at one point of a
closed universe that moves, `A = Σ φ_i σ^i T_i`, each colour along its own side.

## On paper

`F^i` has the electric part `φ_i'` and the magnetic part `B_i = φ_i − φ_j φ_k`. With `π_i = φ_i'/X_i`, `X_i = e^(2b_i)`:
- constraint: `dewitt(b') + wallPot b + (κ/e²) Σ X_i (π_i² + B_i²) = 0`;
- gravity's wall is `½ e^(4b_i)`, the field's is `e^(2b_i) h_i`, `h_i ≥ 0`: one plane `b_i = 0`, half the steepness.
- Quantised on the slice `s`: `hypLap + c s² wallPot(−β) + s² Σ e^(−2β_i) (−a² ∂_i² + b² B_i²)` on `L²(half-plane; L²(ℝ³))`.
- The field's part is positive, so it can only raise the energy; on a cut-off Hecke wave it goes to zero (`s² e^(−2sβ) β² ≤ 1`). So the limit is gravity's.
- Relabelling the axes permutes the colours too. The symmetry is joint: `u(gz) = χ(g) R_σ⁻¹ u(z)`.

## Fixed statements (`Vendor/Whole/Jan02/ColourRoot/`, `RH.ColourRoot`)

1. **Abstract**: a positive addition that vanishes on recovery sequences does not change the limit of the projections.
2. **Walls with colour**: for `f` odd under the relabellings and `χ` a field state unchanged by permuting the colours, the solution of the joint equation with
   the source `f ⊗ χ` tends to `u ⊗ χ`, `u` the limit of `QuantumWalls.dirichlet_walls`: on the tile `L u = f − (1 + η) u`, whose eigenfunctions are the Hecke waves.
3. **Classical**: the stress of the field, and Einstein's equations with it: the constraint above and the three forces; the field's own three equations.

Not in it: field states that change when the colours are permuted (there the other waves of the ideal triangle come in); fields along more than one side for one colour.

## Log

| Statement | Status | Lean |
|---|---|---|
| 1 abstract | proved | `AddWeight.lean`, `tendsto_with_weight` |
| 2 walls with colour | proved | `Joint.lean`, `Walls.lean`, `walls_with_colour` |
| 3 Einstein's equations with the field | proved | `Classical.lean`, `einstein_colour_iff`, `stress_all` |
| 3 the field's own equations | proved | `FieldMotion.lean`, `yangMills_colour_iff`, `field_hamilton` |
| all in one | proved | `Root.lean`, `gravity_and_colour_at_one_point` |

Recorded as join 1124. Next rung: light on the Gowdy circle (Root II for Einstein–Maxwell); first, on paper, the table of that field.
