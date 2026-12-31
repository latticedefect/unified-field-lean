# All of Einstein's vacuum equations: the momentum constraint, on paper

`rootIIJoint` has Einstein's equations for `P` and `P'`. The equations for `λ`, `λ_t = |w_t|² + e^{−2t}|w_θ|²` and `λ_θ = 2⟨w_θ, w_t⟩` in the metric of the half plane, have a periodic solution exactly when the field equations hold and the total momentum `∮⟨w_θ, w_t⟩ dθ` is zero at one time.

**Statement** (`VacuumPair`, `FollowsVacuum`, `VacDefs.lean`). `(P, P')` periodic, its points in one open copy of the table. Some periodic `λ` makes it a solution of all of Einstein's vacuum equations if and only if unit states of bounded energy of the lattices follow it, with energy tending to the energy of its waves and
momentum tending to `0`. (One direction for a solution after `T0`, of class `C³`; the other on the open interval of times, for class `C²`.)

Notation as in `ONLY.md`: `a = L/m`, `c₀ = 1/(2a)`, `w` the path, `F` a function of the core. `S_j = log_{z_j} z_{j+1}` the step from `z_j` to `z_{j+1}`: the tangent vector at `z_j` of length `d(z_j, z_{j+1})` that points there. `y_j² ∇_j d² (z_j, z_{j+1}) = −2 S_j`.

## The momentum of a state
`𝒫(F) = (ħ/a) Im ∑_j ∫ F̄ ⟨S_j, ∇_j F⟩`: the current along the step to the next point (`momQ`). On the form domain it is bounded by the energy.

Two conditions that do not work. *States that a rotation of the lattice leaves alone*: this fixes the momentum only up to multiples of `2πħ/a`, which tends to `0`. *`𝒫 → 0` alone*: fast ripples of bounded energy, which the fields do not see, may carry a momentum that cancels that of the metric.

## 1. Two squares (`VacCold.lean`)
Let `X_j(z)` be the field `χ(z)(α(θ_j) + β(θ_j) z)` that is `w_t(t, θ_j)` at `z = w(t, θ_j)`, and `Y_j(z)` the same for `w_θ`. In the units of the classical lattice, `2 a c₀ = 1`, exactly:
* kinetic: `K = c₀ ∑ ∫ |ħ∇_j F|² = c₀ ∑ ∫ |ħ∇_j F − i a X_j F|² + ħ Im ∑ ∫ F̄ ⟨X_j, ∇_j F⟩ − (a/2) ∑ ∫ |X_j|² |F|²`;
* bonds: `c₀ ∑ ∫ d_j² |F|² = c₀ ∑ ∫ |S_j − a Y_j|² |F|² + ∑ ∫ ⟨S_j, Y_j⟩ |F|² − (a/2) ∑ ∫ |Y_j|² |F|²`.
For states that follow `w`: `ħ Im ∑ ∫ F̄⟨X_j, ∇_j F⟩ → ∮|w_t|²` (`current_at`), `∑ ∫ ⟨S_j, Y_j⟩|F|² → ∮|w_θ|²` (`steps_near`), and the last sums tend to half of these. So the energy minus the energy of the waves tends to the limit of two squares, both `≥ 0`: **no states that follow `w` have less energy in the limit, and if the
energy tends to that of the waves, both squares tend to `0`.**

## 2. The momentum
`𝒫(F) − ħ Im ∑ ∫ F̄ ⟨Y_j, ∇_j F⟩ = ħ Im ∑ ∫ F̄ ⟨S_j/a − Y_j, ∇_j F⟩`, at most the root of `(1/a) ∑ ∫ |S_j − a Y_j|²|F|²` times the root of `(ħ²/a) ∑ ∫ |∇_j F|²`: tends to `0` by 1. And `ħ Im ∑ ∫ F̄⟨Y_j, ∇_j F⟩ → ∮⟨w_θ, w_t⟩` by `current_at`. So **the momentum of states without ripples tends to the momentum of the metric**, at the
first time of every interval on which they follow it.

## 3. The velocity at one time (`VacCurrent.lean`, `current_at`)
`current_law` bounds the derivative of the current in the time, `velocity_law` says that its mean over `[σ, σ + s]` is the mean of `∫ h ⟨k(w), w_t⟩` up to small terms and `velG/s`. So the current at `σ` is within `C s + o(1)` of `∫ h ⟨k(w), w_t⟩` at `σ`, for every `s`. The slow curve is replaced by any `F` near the state with bounded kinetic
energy: `𝒳` is antisymmetric and `ħ‖𝒳F‖` is bounded.

## 4. Every vacuum metric is reached (`VacPacket.lean`, `VacCold.lean`)
The packet at the start has `ħ∇_j F = i p_j F + small`, `p_j` the momentum of the classical lattice, so its energy tends to the classical one, and that to the energy of the wave (`fol_sharp`). Later: by the first law the energy falls at twice the rate of the bond energy, on the lattice and for the wave (`waveE_deriv`); the bond energy of states that follow
`w` is in the limit at least that of `w`, uniformly up to the part of the state that is far; so the energy stays at most that of the wave, and by 1. it is at least that. The states are followed a little beyond the interval, so that 2. applies at every time of it, and the momentum tends to that of the metric, which is `0`.

## 5. The classical half (`VacClass.lean`)
`∂_t flux = ∂_θ density` for solutions of the field equations, so the total flux does not depend on the time, `λ(t, θ) = ∫ density dt + ∫ flux dθ` is well defined, solves the two equations, and has period `L` when the total flux is zero.
