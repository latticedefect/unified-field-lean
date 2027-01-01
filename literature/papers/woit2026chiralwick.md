Peter Woit, *Notes on Wick Rotation and Chiral Field Theories*, preliminary version, 14 July 2026, 15 pp.,
<https://www.math.columbia.edu/~woit/twistorunification/chiralwick-sketch.pdf>; read whole from the PDF beside this file.

## Read in full against the tree, 2026-12-31

### (a) What the paper does

It is a sketch, with no theorem of its own.

- §§2–3: Wick rotation and Osterwalder–Schrader on one oscillator. The conjugation `Θf(τ) = conj f(−τ)` gives the physical states from the
  Euclidean theory with no analytic continuation: `⟨f, g⟩ = S₂(Θf, g)`.
- §4, two dimensions. Complexified space-time is a product, coordinates `(z_R, z_L)`. In the Minkowski real form each is real; in the Euclidean
  one conjugation exchanges them. So a theory with `z_R` only has no Wick rotation. He keeps one hand, holomorphic on a sphere, and gets the
  Minkowski theory from a conjugation that exchanges the two hemispheres (`SU(1,1)`, form of signature `(1,1)`).
- §5, four dimensions. The same with twistor space `ℂP³` for the sphere and `SU(2,2)` for `SU(1,1)`: a Hermitian form `Φ` of signature `(2,2)`
  cuts it into `PT⁺`, `PN`, `PT⁻`. The theory lives on `PT⁺`, its boundary values on `PN` are the Minkowski one.
- §6, proposed, not derived: the left `SU(2)` of Euclidean rotations is the electroweak `SU(2)`, broken by the choice of `Φ`; `U(1)` and `SU(3)`
  from the line bundle and its quotient on `PT`. No charges, no generations, no dynamics.

**Two slips of sign, neither used later.** p. 3: with `z = t − iτ`, `τ > 0`, the function (1) is holomorphic in the lower half plane, not the
upper. p. 9: with `x_L = x + t` positivity of `H ± P` gives the upper half plane in `x_R` and the lower in `x_L`; the upper in both, and the
Euclidean conjugation `(−z̄_L, −z̄_R)` as printed, need `x_L = −(x + t)`. With `x_L = x + t` it is `(z̄_L, z̄_R)`, used below.

### (b) Overlap table

| Paper | The library's statement | Relation | Difference |
|---|---|---|---|
| §5.3, a function on twistor space gives a right-handed massless field | `RH.DiracTwistor.weyl_field`, `every_spin` (`Dec26/DiracTwistor/DiracTwistor.lean:178, 187`) | same statement | no cohomology, no `Φ`; not coupled to a self-dual connection |
| §5, one chirality is a complete theory | `RH.DiracTwistor.dirac_iff` (`GammaMatrices.lean:69`): Dirac without mass is Weyl's equation and its mirror | same object | the tree works at real events |
| §4, the two real forms of `(z_R, z_L)` | the pair of Hecke's quadratic, `(α, β) = (x − t, x + t)`, `x = λ/2`, `αβ = q`: `RH.HalfTurns.dual_eq_conj_iff` (`Dec26/HalfTurns/HalfTurns.lean:289`), `RH.GravityLaw.KerrChiral.rp_iff_no_bulk_time` (`Dec24/GravityLaw/KerrChiral.lean:166`), `RH.PastExtremal.vacuum_two_horizons` | same algebra | the dictionary is ours, not a theorem on fields |
| §3, `Θ` and the positive form | `RH.OpenaiLawBridge.wilsonExpectation_reflection_nonneg` (`Dec24/OpenaiLawBridge/Slice.lean:331`) | same statement, for Wilson's lattice | not chiral |
| §5, in Minkowski signature the second hand is the conjugate of the first, in Euclidean signature it is free | `RH.DiracTwistor.hand_values`, `one_hand_iff` (`TwoHands.lean:210, 256`), `spin_is_a_move` (`SelfDualKerr.lean:288`) | same statement, for the curvature of a hole | he states it for spinors; the tree has it for gravity |
| §5.1, `Φ`, `PT⁺`, `PN`, `PT⁻`; §5.2, the quaternionic conjugation | none | absent | see (c) |
| §6, electroweak `SU(2)` | `RH.ThesisCh8` `su2L_root`, `one_generation` (`Dec30/ThesisCh8/Generations.lean`) | different object | the tree's `SU(2)_L` is a root of `E₈` with the right charges; nothing identifies it with rotations |

### (c) `Φ` in the tree's coordinates (computed, not in Lean)

On `RH.PositiveGeometry.tw p l` (`PenroseLightCone.lean`) the form is `Φ(T) = Im(conj T₁ · T₂ + conj T₀ · T₃)`, signature `(2, 2)`. At `p = X + iW`, `X` and
`W` real events, and `n` the direction of the ray `l`,

  `Φ(tw p l) = |l|² (W_t + n · W) / √2`.

So real events lie on `PN`, and the line of `p` lies in `PT⁺` exactly when `W` is timelike and future: the forward tube. Checked at 20,000 random
points to `10⁻¹⁴`.

**The hole.** Kerr's centre is `W = (0, 0, 0, ±a)` (`complex_distance`), which is spacelike. So its line lies in neither half: `PN` cuts it along the equator
`n_z = 0`. Along the hole's two principal rays `√2 Φ/|l|²` is `± a cos θ`, the imaginary part of the distance `r − i a cos θ` (5,000 points, `10⁻¹⁵`).

### (d) What it says about the open items

- **The mass gap at weak coupling: nothing.** `Θ` gives a space of states, and the tree has it on the lattice at every `β ≥ 0`. It does not give the gap:
  `RH.TwoEnds.known_not_enough` (`Dec29/TwoEnds/ManyVacua.lean:102`) has models with reflection positivity and a defect as near 1 as one likes.
- **Root II: untouched.** `rootIIJoint` is a statement on states and their evolution in real time; no Wick rotation is in it.
- **A lead, not proved.** The cheapest clog has one hand in the limit (`RH.ClogLimit.cheapest_one_hand`, `Dec29/DiracHands/ClogHand.lean:192`). One-handed connections
  are Ward's holomorphic bundles on twistor space (classical), which is the space Woit works on.

Cited in: nothing yet.
