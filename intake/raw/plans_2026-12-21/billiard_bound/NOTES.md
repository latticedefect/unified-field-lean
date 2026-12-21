# billiard_bound: the energy bound on Hartnoll–Yang's table

Tom, 2026-12-21: "what would you need to prove quantum gravity", then "Build the bound".

Hartnoll–Yang (arXiv:2502.02661 eq. 4–6, read in `plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md`): near a
spacelike singularity Einstein's equations at one point of space are a particle on the table `0 ≤ x ≤ ½`, `x² + y² ≥ 1`.
The Wheeler–DeWitt wave solves `−y²Δψ = λψ`, `λ = s(1 − s)`, with `ψ = 0` on the three walls.

## Where the Lean went

`Vendor/Whole/Dec21/BilliardBound/`, namespace `RH.BilliardBound`, 72 theorems and 14 definitions, standard axioms
(`Axioms.lean`, output `axioms.out`). Each module compiles in about 10 s at about 6.5 GB, most of it imports.

| Module | Theorems | What it states |
|---|---|---|
| `Slice` | 5 | `f(a) = f(b) = 0` gives `(π/(b − a))² ∫|f|² ≤ ∫|f′|²` |
| `Table` | 26 | the table, its slices, Tonelli over the slices, the partial derivatives and their continuity |
| `EnergyBound` | 17 | `energy_bound`, `mass_bound`, `energy_bound_integral`, `energy_bound_three` |
| `Green` | 17 | `green_trunc`, `green` |
| `WaveDoor` | 7 | `eigenvalue_mul_norm`, `eigenvalue_ge`, `wave_on_half_line`, `odd_wave_on_half_line` |

## The result

- **The bound.** For every `C¹` function on the upper half plane that vanishes on the walls,
  `4π² ∫ |ψ|² dx dy/y² ≤ ∫ |ψ_x|² dx dy` over the table (`energy_bound`, in `[0, ∞]`, no integrability assumed).
  - The proposal was `3π²`, from "every slice has width at most ½ and `y ≥ √3/2`". The slice at height `y` has width at
    most `y/2` (`width_le`), which gives `4π²`. `3π²` is `energy_bound_three`.
- **The door** (`wave_on_half_line`, on `RH.SelbergHalf.selberg_iff`). A nonzero finite-energy `C²` wave of eigenvalue
  `s(1 − s)` has `Re s = ½`, `Im s ≠ 0` and `(Im s)² ≥ 4π² − ¼`. `λ` is any complex number at the start: its reality
  comes from Green's identity.
- **Odd automorphic waves** (`odd_wave_on_half_line`). The walls come from `RH.HartnollTurok.odd_automorphic_walls`. This
  is Selberg's bound for the odd level-one waves of finite energy, which `HARTNOLL_READING.md` had as cited.

## How the proof goes

1. One slice. For `k < π/(b − a)`, `(f′ + k tan(k(x − m)) f)² = f′² − k²f² + (k tan(k(x − m)) f²)′`. Integrate, then let
   `k → π/(b − a)`. The tangent stays finite on the closed interval, so nothing is singular at the ends.
2. Green's identity without a divergence theorem. The `x` part is integrated along horizontal slices and the `y` part
   along vertical ones. Every slice ends on a wall, except at the cut `y = Y`.
3. The cusp. The flux through height `Y` has a limit as `Y → ∞` and is integrable in `Y`, so the limit is `0`. No decay
   is assumed.

## What it needs

- **Existence.** That a nonzero wave exists is not proved. It needs the operator's discrete spectrum (compactness of the
  finite-energy functions on the table, which the slice inequality makes plausible at the cusp: at height `y` the
  constant is `4π²y²`), then regularity of the eigenfunctions.
- `RH.SelbergHalf.hilbertPolya_half` asks for an operator from a space to itself. It is not applied here: smooth functions
  of compact support in the table are such a space, but contain no eigenfunction. `wave_on_half_line` goes through
  `selberg_iff` instead.
- Not covered: even level-one waves (no wall at `x = 0`, `x = ½`), De Clerck–Hartnoll–Yang's table in `ℍ³`, any other level.
- It is one point of space near a singularity, not a quantisation of the whole metric.

## Quick test (as measured)

`scratch/rayleigh.py` (`sage -python`, Rayleigh–Ritz with 1, 9, 25 and 56 functions that vanish on the walls):
- lowest energy over norm `101.78, 91.198, 91.147, 91.1413`, all above `4π² = 39.478`. The last agrees with the first
  odd Maass eigenvalue `¼ + 9.5337²` (from memory).
- lowest `∫|ψ_x|²` over norm `69.45, 55.30, 51.94, 48.88`, falling and above `4π²`.
