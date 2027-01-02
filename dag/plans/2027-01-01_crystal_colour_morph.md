# The crystal's step along the colour morph, on the Wick ladder — 2027-01-01

Tom: "Compute it" (the crystal's one-step factor along `ColourMorph`, against the Weinberg angle); "its mophed from su2 to su3", "its not
centered anymore", "the flip is frobienius", "its dilation relativity that is moving it e.g. vac corrections". Numerics (Sage's Python,
run inline, nothing saved), Gaussian at weak coupling. Not Lean.

**Model.** `RH.CrystalStep`'s one-point SU(3) crystal with flux: four links per layer, `W = (C, C⁻¹, S, S⁻¹)`, faces
`st U V = Σ_{i<j} (3 − Re tr(z_ij U_i V_j V_i⁻¹ U_j⁻¹))` (`Layer.lean`). `ColourMorph`'s held colour in gauge-covariant form: a unit vector
`φ(t) ∈ ℂ³` per layer and `κ Σ_i (1 − Re φ(t)†U_i(t)φ(t+1))` (its `e^{κ(Re U₃₃ − 1)}` in unitary gauge). Weight `e^{−b(st + ρ·hop)}`,
`ρ = κ/b` fixed as `b → ∞`: the step of each mode is a ratio of quadratic forms, independent of `b`. Classical layer by BFGS along `ρ`,
fluctuations in the axial gauge `U₀(t)` fixed (24 link + 5 colour coordinates per layer), steps `|λ|` from `det(A − λR − λ⁻¹Rᵀ) = 0`.
Read on `WickAngle`'s ladder by `sin(turn) = 2f/(1 + f²)` (`f = tan(turn/2)`).

**Check.** `ρ = 0`: eight modes at `2 − √3 = 0.267949` and eight at `4 − √15 = 0.127017` per step, as `Numbers.lean` has them
(`rr c`, exponent 4 per colour).

**Results.**
1. **The morph runs from the SU(3) rung to the SU(2) rung.** `ρ = 0`: the gluons' slowest step `2 − √3`, the `q = 3` rung
   (`tan 15°`, `sin² = 1/4`). `ρ ≥ 100`: `0.171574 = 3 − 2√2` (to `10⁻⁶`), the `q = 2` rung (`sin² = 1/9`). At that end the links lie in
   the SU(2) that fixes the held colour, and the `ℤ₃` flux of SU(3) is the `−1` flux of SU(2) on the four clock–shift faces (cost
   `4 × 5/2 = 10`, the held colour costing nothing). **Only for two of the three colours**: computed on that SU(2) crystal directly,
   `σ_x` and `σ_z` have the step `3 − 2√2` and `σ_y` has none (all its roots on the unit circle). The SU(2) flux on those four faces has
   Pfaffian `0` mod 2, so its vacuum has a modulus and the SU(2) end has one flat colour at this order.
2. **Not centred.** Over the flux vacua the held colour's best overlap `Σ_i Re φ†U_iφ` is `1 + √3 = 2.7321` in centre phase 0 and
   `2.1375` in phases 1, 2: the held colour lifts the centre ghost at first order, by `0.5946 κ` per step.
3. **The held colour's own mode** is the slowest state on the SU(3) side: `f + 1/f = 1 + √3`, `f = 0.4354`, for small `ρ`, rising to
   `0.589` at `ρ = 10`.
4. **The gluons split** `2 + 1 + 2 + 1 + 2` (at `ρ = 1`: `0.249285, 0.249925, 0.255958, 0.260037, 0.279248`); the fast ones likewise.
5. **The classical layer jumps** between `ρ = 10` (deformed flux, cost `8.67`) and `ρ = 30` (the SU(2) layer, cost `10`).

**The Weinberg angle.** Every value of `sin²` between `1/9` and `1/4` is crossed, by several branches, at couplings that nothing singles out.
The lowest gluon branch meets `f_W = tan(θ_W/2)` at `ρ = 0.649` (MS-bar `0.23122`), `0.903` (on-shell `0.22337`), `0.403` (low-energy
`0.2386`); other branches meet it at other `ρ`. So the morph puts the Weinberg angle between its two ends, as `no_integer_rung` does, and
does not place it.

**Dilation shifts.** From `q = 3` to `q_W = 2.852` the stretch `√q` shrinks by `2.5%`. Ch. 7's vacuum factor `1 − δ_W/N₊ = 0.99968`
moves `sin²` from `1/4` to `0.2499`: about 80 times too small to carry the strong rung there. The morph itself is the shift that reaches
it (the stretch from `√3` to `√2`).

**Next, if wanted.** (a) In Lean: the SU(2) end, `3 − 2√2` for the crystal with `−1` flux, as `CrystalStep` has `2 − √3` for SU(3).
(b) The same crystal for SU(4) with its `ℤ₄` flux: if its step is `(√4 − 1)/(√4 + 1) = 1/3`, the ladder's rung `q` is the number of
colours.
