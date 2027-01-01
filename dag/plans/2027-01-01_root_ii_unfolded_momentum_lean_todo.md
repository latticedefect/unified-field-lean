# The momentum constraint across the walls: work list

Tom, 2027-01-01: "go after the momentum constraint across the walls". Target: what `rootIIVacuum` (`Dec30/EinsteinLimit/Vacuum.lean`) says on the table, for the lattice relabelled together, whose universes cross walls (`rootIIUnfolded`, `Dec31/UnfoldedOnly/Joint.lean`).

**Searched first (2027-01-01), whole disk.** By plain words (momentum constraint, total momentum, total flux, momentum round the circle, generator of the shift, level matching, diffeomorphism constraint, across the walls), our names (`momQ`, `VacuumPair`, `RootIIVacuum`, `waveE`) and formulas. Found and used by name: `vacuumPair_of_flux`, `pair_smul`, `pair_metric`, `waveE_deriv`, `waveE_riemann` (classical half, no walls in it); `hasDerivAt_ps`, `mulQ`, `tg`, `inv_tg`, `fk` (`UnfoldedOnly`); `VacPacket*` (the packet with sharp energy). Not found: a momentum, or `λ`, for the unfolded lattice. The completed square is not new: on the table it is `bond_square`, `kin_ge` (`VacSquare`, `VacState`; `VACUUM.md` §1), and for the two hands `handsS_le`, `handsT_le` (`Dec29/DiracHands`). New here is the field: a gradient of observables that no relabelling changes, so that no copy of the table is chosen.

## The argument

Units: `a = L/(n+1)`, `v_j = (ħ/a)(−i∇_j)`, `S_j` the step from `z_j` to `z_{j+1}` (components `−½ dB j j`). `K = ½ a ∑ ‖v_j u‖²`, `U = ½ a⁻¹ ∑ ‖d(z_j,z_{j+1}) u‖²`, energy `K + e^{−2t} U`, momentum `P = ∑ Re⟨S_j u, v_j u⟩`. All of it is unchanged by a common relabelling, so no copy of the table has to be chosen for the whole circle.

1. **One square.** For numbers `λ, μ` and any field `X_j`: `½ a ∑ ‖(λ v_j + μ S_j/a − X_j) u‖² ≥ 0`, so `λ²K + μ²U + λμP ≥ λV(X) + μS(X) − ½Q(X)`, with `V = ∑ Re⟨X_j u, a v_j u⟩`, `S = ∑ ⟨X_j·S_j⟩`, `Q = a ∑ ⟨|X_j|²⟩`.
2. **The field is a gradient of observables.** `X_j = ∇_j ∑_k c_k(t, θ_j) g_k(z_j)`, `g_k` three functions that every relabelling of the point leaves alone (`χ`·(x, y, 1) carried along). Then
   `V` is the rate of change of the mean of `∑ c_k g_k` minus `∑ ċ_k g_k`; `S` is `∑ c_k (g_k(z_{j+1}) − g_k(z_j))` up to the squares of the distances, so `−a ∑ c_k' g_k` by parts; `Q` is the mean of another such function. So all three limits need only that the fields are followed. **No arcs, no gauge, no current law.**
3. With `c_k` chosen so that `∑ c_k g_k` vanishes on the universe and has there the gradient `η (λ w_t + μ w_θ)`, `η` a cut-off off the walls: the limit is `∫∫ (η − ½η²) |λ w_t + μ w_θ|²`. Letting `η → 1` off the walls: `liminf ∫ (λ²K + μ²U + λμP) dt ≥ ½ ∫∫ |λ w_t + μ w_θ|²`, if the universe meets the walls in a null set of space and time.
4. `λ = e^{t/2}`, `μ = ±e^{−t/2}`: where the energy tends to that of the waves, `∫ P dt → ∫∮⟨w_θ, w_t⟩`. So momentum zero over stretches of time gives flux zero, and `λ` closes up.
5. Conversely: packets that start with the energy of the waves, and the first law `E(t) = E(s) − 2∫ e^{−2r} U` with step 3 for `λ = 0`, keep it; then 4.

## Work list

- [x] `Mom`: `momU`, `stepU`, continuity, the square.
- [x] `Fields`: `tq`, limits of means with continuous weights, the step expansion, `S`, `Q`.
- [x] `Rate`: unsmoothed law of the mean on `[s,t]`; smoothed states tend to the state in the form domain; `FirstLaw`.
- [x] `Coef`: the coefficients `c_k` along a universe through walls; the classical identity.
- [x] `Lower`: step 3. `Momentum`: step 4.
- [x] `SharpStart`, `SharpFollow`: step 5.
- [x] `JointVac`: the joint theorem, the universe across a wall in it. Build, axioms, records.

## Done, 2027-01-01 (join 782)
`rootIIVacuumUnfolded`, in `Vendor/Whole/Jan01/UnfoldedMomentum/` (`Mom, Step, Mean, Rate, Coef, Space, Lower, Momentum, OnlyVac, EveryVac, JointVac`) and `UnfoldedSharp/` (`StartSharp, FollowSharp`). Two changes from the plan: the momentum is over stretches of time, and the walls are met in a null set.
