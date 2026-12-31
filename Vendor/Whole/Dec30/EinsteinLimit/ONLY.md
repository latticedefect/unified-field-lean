# What is followed solves the field equations for `P` and `P'`: the third demand of `RootIIJoint`, on paper

**Statement** (`OnlySolutions`, `Target.lean`). Unit states of bounded energy of the lattices on `N ħ + 1` tables follow, as `ħ → 0`, a periodic metric `(P, P')` of class `C²` whose points stay in one open copy of the table. Then `P` and `P'` solve Einstein's field equations for `P` and `P'` (`onlySolutions_rate`). The equations for `λ`, with the momentum constraint, are not in it: the lattice also follows metrics that no `λ` makes a vacuum metric (`followed_not_vacuum`, `OnlyCheck.lean`).

The number of points is `N ħ = ⌈ħ^(−1/49)⌉`. What is used of it: `N ħ → ∞`, `ħ (N ħ + 1)² → 0` for the errors, and `ħ (N ħ + 1)⁴⁸ → 0` for the bound of the lowest energy. The observables are those of section 2.

Notation: `m = n + 1`, `c₀ = m/(2L)`, `r = ħ c₀` the rate, `ε = e^{−2t}/ħ²`, so `ħ r ε = c₀ e^{−2t}`. `θ_j = j L/m`. `w(t, θ)` the path, moved into the table by one `g ∈ W`. `V = cpl` the sum of the squared distances of neighbours. `y_t` the given states.

## The idea
The lattice is unchanged when all its points are moved by one motion of the half plane. The motions `z ↦ z + s` and `z ↦ e^s z` have the fields `k(z) = 1` and `k(z) = z`, together `k = α + β z`. Their currents are linear in the velocity, so they pass to a limit in which only the positions
converge strongly. In the limit they say, for every test function,
`∂_t ⟨k(w), w_t⟩ = e^{−2t} ∂_θ ⟨k(w), w_θ⟩` in the metric of the half plane.
At every point `1` and `w` span the plane over the real numbers, because `Im w > 0`. So the two laws are the wave map equation, and that is Einstein's two field equations.

The walls of the table break the symmetry, so the fields are cut off inside the table. The cut-off costs terms with the kinetic energy of the part of the state that is far from the path. That part is small, but its energy need not be small: a small part of the state can be very fast. The Schrödinger equation is
linear, so the fast part can be split off at the start.

## 1. The fast part is split off (`OnlySlow.lean`, `exists_slow`)
Let `S ≥ 0` be the Hamiltonian at the start on the first `M` waves, in the units of the classical lattice, `⟨y, S y⟩ ≤ E`. For `μ > 0` put `u_μ = (1 + S/μ)⁻¹ y`. Then `S u_μ = μ (y − u_μ)`. Let `b(μ) = μ ‖y − u_μ‖²` and `e(μ) = μ ⟨y, y − u_μ⟩ ∈ [0, E]`.
* `e(2μ) − e(μ) ≥ b(2μ)/2`: with `y = (S + 2μ)(S + μ) r` the difference is `μ² (⟨S² r, S r⟩ + μ ‖S r‖²) ≥ 0`.
* So `∑_i b(2^{i+1}) ≤ 2E`, and one `μ` among `2, 4, …, 2^K` has `b(μ) ≤ k` when `K k ≥ 2E`.
* For it `‖y − u_μ‖ ≤ √(k/μ)` and `‖S u_μ‖ ≤ √(k μ)`: **the product is at most `k`**. The energy of `u_μ` is at most that of `y`.
Later times: on the first `M` waves `H = T + ε B`, `T` the Laplacians (they keep the first waves), `B` the bonds cut to the first waves. Along the finite equation `d/dt ‖H u‖² = 2ε' Re⟨B u, H u⟩ = −4ε (Re⟨V F, T F⟩ + ε‖B u‖²)`, and for each bond and each of its ends
`∫ d²|∇F|² + Re ∫ F̄ ∇(d²)·∇F ≥ ∫ (d|∇F| − |F|)² − ∫|F|² ≥ −‖F‖²`. So `d/dt ‖H u‖² ≤ 8 ε m ‖u‖²`: in the units of the classical lattice the growth is of the order `ħ² c₀² m`, which tends to `0`. The evolution keeps `‖y − u‖`, and the energy does not increase.
The finite solutions converge to the evolution (`Sys.lim_spec`), uniformly on compact times (`Sys.holder`). The bonds leave the first waves by a uniformly small amount (`bond_tail`).

## 2. The states sit on the path uniformly (`OnlyNear.lean`, `concentrate`)
The observables are `min(dist(z, W a_v), 1)` for a dense sequence `a_v`: `1`-Lipschitz, and near `a_v` in the table they are the distance to it. If `⟨e^{iΦ}⟩ → e^{ic}` for `Φ = Φ_v(s h)`, all real `s`, and `|Φ|` is bounded, then `Φ → c` in the measure `|y|²`: `‖(e^{iΦ} − e^{ic}) y‖² = 2 − 2 Re e^{−ic}⟨e^{iΦ}⟩ → 0`.
The energy gives `m ⟨V⟩ ≤ C`, so outside a set of measure `C/M` neighbours satisfy `d(z_i, z_j) ≤ √(M |i − j|/m)`. A function on the circle that is equicontinuous and has small averages against finitely many bumps is uniformly small. Finitely many `v` see the compact path. So the measure of `{∃ j, |z_j − w(t, θ_j)| ≥ ρ}` tends to `0`.

## 3. The current on the lattice (`OnlyCurrent.lean`)
`X = χ k`, `χ` a cut-off equal to `1` on an open set `U` round the path. `𝒳 F = ∑_j h_j (X(z_j)·∇_j F + ½ q(z_j) F)`, `q` the divergence of `X` for the measure `dx dy/y²`.
* `⟨G, 𝒳 F⟩ = −⟨𝒳 G, F⟩`: `∑ ∂_a (X^a g/y²)` has integral `0`, `X` having compact support inside the table.
* `2 Re⟨V F, 𝒳 F⟩ = −∫ (∑_j h_j X(z_j)·∇_j V) |F|²`.
* `2 Re⟨−y_j²Δ_j F, 𝒳_j F⟩ = ∫ T_ab Re(∂_a F̄ ∂_b F) + Re ∫ F ∇q·∇F̄`, `T_ab = ∂_a X^b + ∂_b X^a − (2 X^y/y) δ_ab`: `0` where `X = α + β z`, so only `z_j ∉ U` counts. For `i ≠ j`, on finite sums of waves, `2 Re⟨−y_i²Δ_i F, 𝒳_j F⟩ = 0`, since `𝒳_j` keeps the wave of the point `i`.

## 4. The energy far from the path (`OnlyEnergy.lean`)
With `ϑ` smooth, `1` where some point is `ρ` away from the path and `0` where none is `ρ/2` away: `⟨ϑ² F, H F⟩ = ∑ ‖ϑ ∇F‖² + 2 Re ∑ ⟨ϑ ∇ϑ F, ∇F⟩ + ε ∫ ϑ² V |F|²`. So the energy far from the path is at most `2 (‖ϑ F‖ ‖H F‖ + C m/ρ² ‖F‖²)`. With 1. and 2. this is at most `2k + o(1)` in the units of the classical lattice.

## 5. The sum over the bonds (`OnlyFlux.lean`)
`h_j k(z_j)·∇₁d² + h_{j+1} k(z_{j+1})·∇₂d² = (h_j − h_{j+1}) k(z_j)·∇₁d²`, the motions keeping the distance. So `c₀ ∑_j h_j X(z_j)·∇_j V` is within `C (ρ + 1/m)(1 + c₀ V)` of `∫ h' ⟨k(w), w_θ⟩ dθ` when all points are within `ρ` of the path, and at most `C (1 + c₀ V)` on the whole table.

## 6. Assembly (`OnlyStep.lean`, `Only.lean`)
On the slow curve `F_t` of 1.: `M(t) = ħ Im⟨F, 𝒳 F⟩` has `M' = −e^{−2t} ∫ h' ⟨k(w), w_θ⟩ + error`, by 3., 4., 5. And `G(t) = (L/m) ∑_j h_j ⟨χ(z_j) Re(k̄(w_j) (z_j − w_j))⟩/(Im w_j)²` is small and has `G' = M − ∫ h ⟨k(w), w_t⟩ + error`.
So for `φ` with compact support `∫ φ' ∫ h ⟨k, w_t⟩ = ∫ φ' M + small = −∫ φ M' + small = ∫ φ e^{−2t} ∫ h' ⟨k, w_θ⟩ + small`. The errors are at most a constant times `ρ + √k + ` a term that tends to `0` with `ħ` for fixed `ρ`, `k`.
The energy in the demand is counted from the lowest one; the lowest energy is bounded by that of the packet at a constant path.

## 7. Two laws are the field equations (`OnlyPde.lean`)
The two laws hold for `w = g·(P' + i e^{−P})`; the tested laws give the pointwise ones, `w` being of class `C²`. Then the wave map equation holds for `w`, and with it for `P' + i e^{−P}`, since `g` is an isometry.
