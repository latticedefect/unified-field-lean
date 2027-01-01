# Root II on the lattice relabelled together, second half: what is followed solves the equations

Tom, 2026-12-31: "Go after it". The first half is join 693 (`Vendor/Whole/Dec31/UnfoldedLimit/`). The table's proof: `Vendor/Whole/Dec30/EinsteinLimit/ONLY.md`.

## Searched first
The tree: no second half on this lattice; the table's proof splits the fast part with the table's eigenvectors (`OnlySlow.lean`) and keeps every function a finite sum of waves. This lattice has no eigenvectors at coupling 0 (`no_ground_state`). emad-ii/physics, all 264 files: Ehrenfest's equation for
bounded observables on finitely many sites (`Derivations/Operators.lean`); no limit `ħ → 0`, no wave map, nothing on what is followed.

## The statement (target)
Unit states of bounded energy of the unfolded lattices on `ptsN ħ + 1` points follow, in every smeared field at every time of `[τ₀, τ₁]`, a periodic metric `(P, P')` of class `C²`. If the points `(t, θ)` at which the metric is off the walls are dense, then `P` and `P'` solve Einstein's field equations.
No hypothesis that the metric stays in one copy of the table. The smeared fields see each point only up to its own relabelling, so a string folded at a wall looks the same; that is why the argument is local, on arcs off the walls, and passes to the walls by continuity.
Not covered: metrics on a wall on an open set (the polarised ones).

## The argument
Units: `S_t = ħ r × (form at time t)`, `r` the rate (it does not depend on `t`). `y_t` the states, in the form domain.
1. **Smoothing without eigenvectors.** `u_t = (1 + S_t/μ)⁻¹ y_t`, by the form. Then `S_t u = μ (y − u)` is a vector of the state space; energy `u ≤` energy `y`; `‖y − u‖² ≤ E/μ`. In the time `u' = −(i/ħ) μ (y − u) − p`, `p = (1 + S/μ)⁻¹ (S'/μ) u`, and `‖p‖² ≤ E/μ`, because `S'` is `−2` times the bonds.
2. **Far from the path.** For a multiplication `ϑ` by an invariant function: `‖ϑu‖² + S(ϑu, ϑu)/μ = Re⟨ϑ²u, y⟩ + (ħr/μ) ∑ ∫|∇ϑ|²|u|²`. So the part of `u` far from the path, and its energy, tend to `0` with `‖ϑy‖`. This one line replaces the splitting of the fast part.
3. **The current.** `k = α + βz`, `m_s(z) = e^{βs} z + αs`, motions of the half plane. `η` a cut-off in one copy of the table. `v = η u` has `S v = η S u − (terms with ∇η)`. Compare the energy of `v` with that of `v` with one point moved by `m_s`: the kinetic energy does not change.
   `Re⟨Sv, v_s − v⟩ = ½(S(v_s) − S(v) − S(v_s − v)) ≤ ½(S(v_s) − S(v))`, for `s > 0` and for `s < 0`; divide by `s`: equality in the limit. So `2 Re⟨Sv, k·∇v⟩ = −ħrε ∫ (k·∇V)|v|²`. No second derivatives, no density of the core for the operator.
4. **The bonds.** As in `OnlyFlux.lean`, bond by bond.
5. **Where the states sit.** Fields give each point of the arc near some copy of the path; the energy makes neighbours close; so all points of the arc use one copy.
6. **Assembly.** `M = ħ ∑ h_j Im⟨ηu, k·∇ηu⟩`, `G = (L/m) ∑ h_j ⟨η²Re(k̄(w)(z − w))/Im w²⟩`; `∫φ'M = −∫φM'`, `G → 0`. First `ħ → 0`, then the radius `→ 0`, then `μ → ∞`.
7. **Pointwise, then the walls.** Tests on small arcs give the equations where the metric is off the walls; they hold on the closure.

## Files (`Vendor/Whole/Dec31/UnfoldedOnly/`)
1. `Smooth.lean` (1, in the setting of `FormFlow`), 2. `Mult.lean` (2), 3. `Shift.lean` (3), 4. `Bonds.lean` (4), 5. `Near.lean` (5), 6. `Law.lean` (6), 7. `Only.lean` (7 and the theorem).

## Done, 2026-12-31 (join 736)
`rootIIUnfolded` (`Joint.lean`), no hypothesis, standard axioms. 26 files, in order: `Smooth`, `Mult`, `Far`, `Site`, `Motion`, `ShiftCore`, `Shift`, `Bonds`, `Law`, `Along`, `Gauge`, `Compare`, `Near`, `Flux`, `FluxArc`, `Conc`, `Field`, `Snap`, `Step`, `Time`, `Tested`, `LawArc`, `Falls`, `StartEnergy`, `Only`, `Joint`.
Steps 1 and 2 of the argument are `Smooth`, `Mult`, `Far`; 3 is `Site` to `Law`; 4 is `Flux`, `FluxArc`; 5 is `Gauge` to `Near` and `Conc`; 6 is `Field` to `LawArc` (`tested`); 7 is `Only` (`onlySolutionsU`). `Falls` and `StartEnergy` bound the energy of the first half's states.

## Left
1. ~~Metrics on a wall over an open piece of space and time (polarised ones).~~ Done 2027-01-01, `RH.GravityLaw.OnTheWall.onlySolutionsAll`, `polarised_followed` (join 784).
2. ~~The momentum constraint and `λ` on this lattice, as `rootIIVacuum` on the table.~~ Done 2027-01-01, `rootIIVacuumUnfolded` (join 782).
3. That `IsUnfoldedFlow` has one solution; then the bound on the energy is for every evolution.
