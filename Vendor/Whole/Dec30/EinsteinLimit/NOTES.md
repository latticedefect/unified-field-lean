# The quantum lattices of tables follow Einstein's equations: the proof on paper

Aim: `Root.ClassicalLimit L f Q` with `Q ħ` the lattice of `N ħ + 1` tables, Planck's constant `ħ`, `Z = 1`, and `N ħ → ∞` as `ħ → 0`, for every evolution of the lattices (they exist).

Write `m = n + 1`, `a = L/m`, `N₀ = m/L = 1/a`. Points `z_j = x_j + i y_j` of the half plane, `j` cyclic (`finRotate m j` is the next one).

## 1. The equations
* **Gowdy.** With `Z = Q + i e^{−P}`: `Z_tt = e^{−2t} Z_θθ − (i/Im Z)(Z_t² − e^{−2t} Z_θ²)` (`IsWave`). Under `z ↦ (αz+β)/(γz+δ)` and `z ↦ −z̄` the equation keeps its form.
* **The lattice** (`IsLatticeWaveMap`, `ConeClassic.lean`): `z_j' = y_j (a_j + i b_j)`, with `G = d²`:
  `a_j' = a_j b_j − ½ N₀² e^{−2t} (gx(z_j, z_{j+1}) + gx(z_j, z_{j−1}))`, `b_j' = −a_j² − ½ N₀² e^{−2t} (gy + gy)`.
  As one complex second-order equation: `z_j'' = −(i/y_j) z_j'² + N₀² e^{−2t} (E(z_j, z_{j+1}) + E(z_j, z_{j−1}))` with
  `E(z, w) = −½ y (gx(z,w) + i gy(z,w)) = ρ (δ + i δ²/(2 Im w))`, `δ = w − z`, `ρ = rho (cosh d(z,w))`, `rho = x/sinh x` (`grad_log` in `Dist.lean`).
  `rho` is `1`-Lipschitz on `[1, ∞)` with `rho 1 = 1` (`rho_lip`), and `cosh d − 1 = |δ|²/(2 Im z Im w)`.

## 2. The classical lattice stays near a Gowdy wave (`Classical.lean`)
`Z_j(t) = Z(t, j a)`, `e_j = z_j − Z_j`. The `Z_j` solve the lattice equation up to a defect of size `C a`, uniformly in `j`, `t ∈ [σ, τ]`, since `Z` is `C³`:
`Z(θ ± a) − Z = ± a Z_θ + ½ a² Z_θθ + O(a³)`, `(1/a²) ∑_± E(Z_j, Z_{j±1}) = Z_θθ + (i/Im Z) Z_θ² + O(a)`.
The error solves `e_j'' = e^{−2t} N₀² (e_{j+1} − 2e_j + e_{j−1}) + X_j`, `|X_j| ≤ C (|e_j| + |e_j'| + N₀|e_{j+1} − e_j| + N₀|e_{j−1} − e_j|) + C a`, as long as `|e_j|, |e_j'|, N₀|e_{j+1} − e_j| ≤ r₀`, a fixed small number.
Energy `𝓔 = ∑_j (|e_j'|² + e^{−2t} N₀² |e_{j+1} − e_j|² + |e_j|²)`: `𝓔' ≤ C 𝓔 + C m a² = C 𝓔 + C' a`, `𝓔(σ) = 0`, so `𝓔 ≤ C'' a`, and `|e_j|, |e_j'|, N₀|e_{j+1} − e_j| ≤ C''' √a → 0`: the bounds that were assumed.
To have the solution on all of `[σ, τ]` (`ClassicalOde.lean`, `ClassicalField.lean`): the slope `d_j = N₀(e_{j+1} − e_j)` is carried as a third unknown, the state is retracted on one ball of the maximum norm, and a first-exit
argument with the energy estimate shows that the solution never reaches the edge of the ball, for large `n`. The error is at most a constant over `√(n + 1)` in position, velocity and slope.

## 3. The quantum lattice follows the classical one, at a fixed number of points
`i ħ φ' = c₀ (ħ² ∑ −y_i²Δ_i + e^{−2t} cpl) φ`, `c₀ = m/(2L)`. Real coordinates `J = Fin m × {x, y}`. Along a lattice wave map `q(t)` with momenta `p`, `q' = 2c₀ D p`, `D = diag(y_i²)`:
`Θ(t, ξ) = S + p·ξ + ½ ξ·Mξ + ħβ`, `ξ = z − q(t)`, `φ = χ(ξ) e^{iΘ/ħ}`, with
`M' = −(W + Kᵀ M + M K + M D₂ M)`, `D₂ = 2c₀ D`, `W`, `K` real, `W`, `D₂` symmetric. `M` is complex symmetric with a positive imaginary part (`exists_riccati`).
The residual is `(O(|ξ|³) + ħ O(|ξ|)) e^{iΘ/ħ}` plus terms where `χ` varies, which are bounded by `B|ξ|³` as well since `χ` is constant near `0`; in `L²`, divided by `ħ‖φ‖`, it is at most a constant times `√ħ`, the constant depending on `n`.
So the exact evolution stays near the packet (inside the proof of `follow_rayPath`: within a constant times `ħ^{1/4}`), and the packet sits within any `η` of `q(t)`.

In Lean: `Track.lean` (the comparison of two evolutions; the lowest energy, subtracted in `IsLatticeFlow`, only turns the phase), `Coord.lean`, `Residual.lean` (the equations `Ray` and the remainder), `Packet.lean`, `Bounds.lean`,
`Measure.lean` (the area of the tables against Lebesgue measure, Gaussian integrals), `Phase.lean` (the data along a lattice wave map), `Follow.lean` (`follow_rayPath`).

## 4. All solutions at once (`Diagonal.lean`, `Limit.lean`)
Solutions on rational intervals `[a, b]`, moved into the table by one `g ∈ W`, are a separable set in `C([a,b] × [0,L])`; take a dense sequence. For each member and each accuracy the lattices follow it for all large `n` and then all small `ħ`.
A diagonal choice `N ħ → ∞` serves all of them, and a state that follows a member at accuracy `η` follows every solution within `η` of it.
The states are chosen for each `ħ` with an accuracy that goes to `0`; the fields are continuous functions of the configuration and the sums over the lattice tend to the integrals over the circle.

## 5. A power of `1/ħ` (`RateLimit.lean`)
The proof of §3 compares with fixed bounds and loses `e^{−C(n+1)²}`. Measured against the packet's own norm the factors exponential in the number of points cancel. With `m = n + 1`:
* **Stability** (`ClassicalStable*.lean`, `exists_lattice_stable`): the variations of the classical lattice near a Gowdy wave are at most `C m²` times their start, by the energy estimate of §2 applied to the linearised equation.
* **Width** (`RiccatiBound.lean`): so `‖M‖ ≤ 2·card J·C m² = 4C m³` and `Im M ≥ (4C m³)⁻¹`.
* **Moments** (`GaussForm.lean`): for `Q(ξ) ≥ c|ξ|²`, `∫ |ξ|^{2k} e^{−Q/ħ}` is at most a power of `m`, times `(ħ/c)^k`, times `∫ e^{−Q/ħ}`; no determinant is left. The area weights `y_j^{−2}` change by a bounded factor in all on a ball of radius `1/(8m)`.
* **Remainder** (`Uniform.lean`, `Residual.lean`, `StepRate.lean`): with a cut-off of radius `ρ/m` the constant of the residual is at most a constant times `m¹⁸` (`resK_poly`).
* Together the square of the relative error is at most a constant times `ħ m³⁶ m¹² = ħ m⁴⁸` (`relE_poly`), so `ħ m⁴⁸ → 0` is enough: `m = ħ^(−1/49)`. The power is what the estimates give and has no meaning.

## 6. The target and what is open in it (`Target.lean`, `Demands.lean`)
`RootIIJoint`: (1) `N ħ ≥ ħ^(−α)`; (2) every solution is followed by unit states of bounded energy; (3) such states follow nothing but solutions of the field equations. Proved: (1) with `α = 1/49`, and (2) (`everySolution_rate`). Open: (3).
* **The bound of the energy** (`EnergyStart.lean`, `EnergyFollow.lean`, `EnergyRate.lean`). At the first time `a` the packet has energy `c₀(ħ² ∑ y_j²‖∇_jφ‖² + e^{−2a} ∫ cpl |φ|²)/‖φ‖²`, `c₀ = m/(2L)`; `|p_j| ≤ C/m` and `cpl ≤ C/m` near the path, and the rest is a power of `m` times `ħ`. Afterwards the energy does not increase
  (`gowdy_energy_antitone`), and the lowest energy is not negative (`energyLe_of_start`). The bound is `4e C² L + 2 e^{−2a} (C + 2)²/L + 1` with the constant `C` of the classical lattice (`energy_start`): it does not depend on `n`, on `ħ` or on the
  accuracy `η`. For the last the stability lemma is stated with one constant for all accuracies (`exists_lattice_stable`).
* **(3), on paper, not in Lean.** States of bounded energy that follow `(P, P')` have a kinetic and a gradient energy that may exceed those of the path by a defect. In the field equations the two enter as their difference, and that the defects are
  equal is the virial theorem for the difference of the state and its path (`d/dt ⟨ξ·p⟩`, with `ξ → 0`). In Lean it needs a cut-off near the path that keeps the states away from the walls of the table.

## 7. What is not claimed
* **The converse.** Solutions are followed; nothing says that every path followed by states is a solution. The lattice follows the wave map equations, which are Einstein's equations for `P` and `P'`. The equations for `λ` need on top that the
  total momentum round the circle is zero (`Root.total_flux_zero`), and the lattice also follows wave maps that break this (`Flux.lean`, `follows_nonzero_flux`, from the independent checker).
* **A clause without dynamics.** `ClassicalLimit` alone does not test the evolution of a general `GowdyField`, whose fields `φ τ` may depend on the time; for the lattices, whose fields do not, it does (`Strict.lean`, `frozen_fails`).
* The state depends on the solution and on the interval of times.
At a fixed `ħ` nothing is said about `n → ∞`; that is the order of the limits in `Root.GowdyExistence` and `RootIIRen`, which stay open.
Solutions that touch the walls of the table are outside `ClassicalLimit`, whose hypothesis is the open table.
