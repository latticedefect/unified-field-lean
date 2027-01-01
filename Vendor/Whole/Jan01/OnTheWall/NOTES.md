# Root II, the lattice relabelled together: universes on a wall over an open piece

## Searched (2027-01-01)
`search_tree.sh` and rg: polarised / polarized, on a wall, mirror, odd state, Dirichlet wall, image packet. No second half and no first half on a wall anywhere.
Used: `UnfoldedOnly/` (`Smooth, Mult, Site, Motion, Shift, Law, Along, Snap, Only`), `UnfoldedLimit/` (`NoReturn, Limit`), `Jan01/UnfoldedMomentum/Mean` (`rare`, `mean_limit`: universes on walls allowed).
`tested`/`waveAt_off` cannot be instantiated on a wall: every cut-off there is a `SiteF` in the open tile (no return under `W`); on a wall the region returns under the reflection `σ`.

## The argument, second half (target: `OnlySolutionsU` WITHOUT `OffWalls`)
Point `w₀` on exactly one wall, relabelled to `Re = c`, `c ∈ {0, 1/2}` (the arc `|z| = 1` goes to `Re = 1/2` by `1/(1 − z)`). `D` a small ball: `gD` meets `D` only for `g ∈ {1, σ}`, `σ z = 2c − z̄`.
1. `xt`: a function read with the point `j` in `D`, for functions even (or odd) under `σ`. Unfolding: `2 ∫_{one copy} = ∫_{all}`.
2. Motion `m_s z = e^s (z − c) + c`: an isometry, a one-parameter group, commutes with `σ`. So `θF ∘ m_s` is again odd: same comparison of energies as `law`, no second derivatives.
3. `s = log|z − c|` is even. Field of the motion `= (|z−c|²/y²) ∇s`; the factor is `1` on the wall. So the current is that of the observable `s`, up to the distance from the wall.
4. Bonds: `d(m_s p, q) = d(p, m_{−s} q)`, so the two ends of a bond cancel; what is left is `(h_{i+1} − h_i) · 2 (s(z_{i+1}) − s(z_i))`.
5. Result: `∫φ'' ∮ h s = ∫ φ e^{−2t} ∮ h'' s`, so `s_tt = e^{−2t} s_θθ`: the polarised equation for `P = −s`. Limits by `mean_limit`.
6. Points on several walls: either the universe is constant near them (equation trivial), or they are limits of points on exactly one wall. So no hypothesis on walls is left.

## First half
The polarised metrics `(P, P' = a)`. `P' = a + s`, `P` unchanged, is again a wave, a translate along `Re`, off the walls when `2(a + s)` is not an integer. `fol_U` bounds the energy by the stability constant of the classical lattice and the least height of the universe; neither sees a translation. So one bound serves all `s` (`fol_shift`), and `s → 0` with `ħ`.
Needed: at no time of `[τ₀, τ₁]` is `P` the same at all points of the circle. Otherwise the translate is one point at that time, which a relabelling can fix.

## Done (axioms: propext, Classical.choice, Quot.sound)
In order of import: `Fold` (a function read near a wall), `Slide` (the motion), `Moved`, `Observe`, `LawW` (`lawW`), `AlongW`, `Bond` (`pl_near`), `Force` (`force_bd`), `FarW` (`concW`), `Cost`, `ForceMean` (`w_force`), `OneTime`, `Weak` (`weak_wave`), `Walls` (`exists_wl`), `AllWalls` (**`onlySolutionsAll`**, `rootIIAllWalls`, `polarised_wave`), `Polarised` (**`polarised_followed`**, `polarised_both`, `wavy_on_wall`).
Used from another session, not edited: `Jan01/UnfoldedMomentum/Mean.lean` (`rare`, `mean_limit`).
`fol_shift` and `follow_of_fol` repeat the proofs of `fol_U` and `exists_follow` with the constants in another order; the originals can be replaced by them when those files are next edited.

## Left
1. First half: universes that at some time of `[τ₀, τ₁]` are fixed as a whole by a relabelling and are not covered by `polarised_followed`: polarised ones that are at some time the same round the circle (the Kasner metrics among them), and those on the arc `|z| = 1` as a whole or on another geodesic wall (`P'` not constant).
2. The momentum constraint and `λ` for universes on a wall.
3. A statement at a fixed `ħ`.
