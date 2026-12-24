# KerrGeodesic: check of the Lean

All files of the module, `Defs.lean`, `Horizon/Basic.lean`, `Horizon/Ingoing.lean` (to the tortoise coordinate) and the note were read.
Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`.

- Build: `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrGeodesic` printed `Build completed successfully (9936 jobs).`, no error.
- Axioms: `scripts/lean_queue.sh .../Axioms/KerrGeodesic.lean` printed 44 theorems, each `[propext, Classical.choice, Quot.sound]`.
- Forbidden constructs (sorry, axiom, native_decide, unsafe, implemented_by, #eval, admit): no hit in the module's files, comments included.

## Targets

| Target | Lean | Verdict |
|---|---|---|
| 1a null directions | `KerrGeodesic/Principal.lean:37`, `:52` | ok; about `RH.QueensKerr.kerr` itself, `Σ ≠ 0`, `Δ ≠ 0` |
| 1b geodesics | `Principal.lean:64`, `:163`, `:178`, `:200`, `:244` | ok; `IsGeodesicOn` where the point is in `kerrDomain` |
| 1c tortoise as time | `Principal.lean:163`, `:184`, `:238` | ok, `0 ≤ a < M`; `rstar` (`Horizon/Ingoing.lean`) is the function of `tortoise_hasDerivAt`, which its derivative uses for `a > 0` |
| 2a photon orbits | `Photon.lean:212`, `:217`, `:238` | ok; `r₀ ≠ 0`, and `Δ ≠ 0` for `kerrBL` only; the right side is `YangMills.KerrOrbits.PhotonOrbit M (a^2) r₀` |
| 2b tree statements | `Photon.lean:252`, `:257`, `:291`, `:301`, `:307`, `:324`, `:338` | ok; the five statements about `PhotonOrbit` |
| 3a Killing charges | `General.lean:253`, `:261`; `Carter.lean:192`, `:198`, `:204` | ok |
| 3b Carter | `Carter.lean:35`, `:100`, `:209`, `:214` | ok |
| 4a photon sphere | `Schwarzschild.lean:81`, `:123`; `Photon.lean:338` | ok |
| 4b ISCO | `Schwarzschild.lean:157`; `Isco.lean:328`, `:336`, `:348` | ok; stability is for equatorial perturbations (`Isco.lean:30`) |

## Vacuity

- The restriction to `kerrDomain` in 1b is needed (`t` diverges at `Δ = 0`) and its parameter set contains every `ε s > r₊` off the axis
  (`Principal.lean:178`).
- The `Δ ≠ 0` in 2a is needed: at `Δ = 0` Lean's inverse is `0` and every circle passes (`Photon.lean:223`, `:238`).
- Every definition of a geodesic here unfolds to the equation of `Defs.lean` (`General.lean:34`, `:42`). No hypothesis is a named open Prop.
- `EqMotion` is inhabited (`Isco.lean:170`), circular orbits exist above `3M` (`Schwarzschild.lean:198`), so `StableOrbit` is not empty of
  content: it is refuted for `r₀ ≤ 6M` by constructed geodesics.
- `Veff` is a closed formula, and it is tied to the geodesic equation by `EqMotion.energy_equation` (`Schwarzschild.lean:227`).

## Numbers

Quick test `compute/sage/gravity_law/KerrGeodesic/verify/check.py`, output `check.out`; Christoffel symbols by the formula of `Defs.lean`, `M = 1`:

- Principal rays at `a = 0.6, −0.6, 1, 1.3`, both signs, three radii: null to 5e-14; residual of the geodesic equation at most 3e-7
  (finite difference of the velocity).
- Circles at the real roots of `r(r−3)² = 4a²`, `a = 0, 0.3, 0.9, 1, 1.5`: one sign of `Ω = ±(3r²+a²)^(-1/2)` solves both equations to 6e-11
  or better (both signs at `a = 0`); at `a = 1`, `r = 4` it is `−1/7`, at `r = 1` it is `1/2`. Three radii off the curve have no solution on a grid.
- One orbit at `a = 0.8`, `r` from 8 to 4.84, off the equator: `E, L, μ², K` constant to 2e-11 and the radial equation to 3e-12.
- `a = 0`, circle with `ṙ = −0.001` added: falls to the horizon from `r₀ = 5, 5.9, 6`; stays within 0.05 at `r₀ = 6.5, 8`.

## Docstrings that differ from the Lean

- `Principal.lean:8` cites `principal_isGeodesicOn`; no such declaration exists (`principal_isGeodesicAt`, `principalRay_isGeodesicOn` do).
- `Principal.lean:57`: `IsPrincipalAt` is described as `r = ε s`, `θ` constant; the structure has only the `t` and `φ` slopes, and `ε`, `θ₀`
  occur in none of its fields. `principal_isGeodesicAt` asks for `r = ε s` and `θ = θ₀` separately, so no theorem is affected.
- `Principal.lean:9`: "`t ∓ r*(r)` is constant along every curve in a principal direction"; the theorem is for curves with `r > r₊`.
- `Photon.lean:129`: the docstring of `ring_eq` gives the norm as `(3r² + a²)β² − α²`; the statement is `(r² + a²)β² − α² + (2M/r)(α − aβ)²`,
  and the two agree only where the force vanishes.
- `Photon.lean:202` says "at every radius"; the statement has `r₀ ≠ 0`.
- `Photon.lean:299` calls the circle the horizon generator with the horizon's angular velocity; the statement has the number `1/(2M)` and
  no reference to a horizon velocity.

## Remarks

- Explicit rays (`principalRay`) are given for `0 ≤ a < M`, and rays by integration for `a² > M²`. For `a < 0` or `a² = M²`,
  `principal_isGeodesicAt` covers any curve along the direction, but no such curve is exhibited in Boyer–Lindquist coordinates.
- `Vendor.lean` lists `GravityLaw.Defs` and `GravityLaw.OpenaiTwo` only, not this module.
