# WaveBasis: verification (2026-12-24)

Files read in full: `WaveBasis.lean`, `WaveBasis/{Kernel,Operator,Compact,Family,Joint,Basis,Diagonal,Laplacian}.lean`,
`Axioms/WaveBasis.lean`, `notes/WaveBasis.md`, `Defs.lean`. From the files they rest on, only the definitions and the statements
used were read (`tile`, `H`, `E`, `Hop`, `heckeOp`, `hypLap`, `lap`, `Walls`, `energy`, `table`, `HeckeWave`, `half`, `lam_real`, `green`,
`integral_halfPlane`).

## Compile
- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.WaveBasis`: exit 0, `Build completed successfully (10941 jobs).` In the module's files one
  warning, `Compact.lean:247:8` (deprecated `ContinuousLinearMap.sub_apply`).
- `scripts/lean_queue.sh …/Axioms/WaveBasis.lean`: exit 0, 22 lines, each `[propext, Classical.choice, Quot.sound]`.
- `compute/sage/gravity_law/WaveBasis/verify/Check.lean`: exit 0; `diagOp_isSelfAdjoint`, `lap_eq`, `Hop_wave` (not in `Axioms/WaveBasis.lean`): same three.
- Word search for `sorry axiom native_decide unsafe implemented_by #eval admit extern partial debug.skipKernelTC`: no construct.

## Targets
| target | Lean | verdict |
|---|---|---|
| 1 | `waves_span`, `Basis.lean:172` | ok |
| 2 | `exists_waveBasis`, `WaveBasis.lean:32` | ok |
| 3 | `finite_im_le`, `tendsto_im`, `Laplacian.lean:454,463` | ok |
| 4 coefficients | `lap_coeff`, `Laplacian.lean:381` | ok |
| 4 self-adjoint, closure | `diagOp_isSelfAdjoint`, `Diagonal.lean:165`; `closure_lapOpOdd`, `closure_lapOp`, `Laplacian.lean:414,409` | ok |
| 5 | `Hop_basis`, `Hop_coeff`, `Hop_hasSum`, `Basis.lean:193,197,203` | ok |

- The one hypothesis of 3, 4 and 5 is `IsWaveBasis b ψ s lam` ("`b j` is the class of the Hecke wave `ψ j`"). `exists_waveBasis` proves
  that such a `b` exists, with no hypothesis, so it is neither open nor empty; `Check.lean` applies one to the other.
- `HeckeWave` (`HartnollAdelic/WaveCoeff.lean:210`) is not trivial: `ne` asks for a nonzero value on the table, `lap` is `hypLap`.
- `hypLap` is `−y²(∂ₓ² + ∂ᵧ²)` by derivatives. The eigenvalue is not put in by definition: `diagOp` is defined by the expansion, as the
  target asks, `lapOp` and `lapOpOdd` by the pairs `(f, hypLap f)`, and the closure theorem joins them.
- `closure_*` states `IsClosable`, so `closure` is not Lean's default value; `lapOp_graph`, `lapOpOdd_graph` show the operators' graphs are
  the intended pairs. `Check.lean` proves the domain of `lapOpOdd` holds a pair with both entries nonzero.
- `IsTableFn` asks for smoothness on the open half plane, so a function must extend smoothly across the walls. The target's odd functions do.

## Numbers (`compute/sage/gravity_law/WaveBasis/verify/num.py`, a quick test, mpmath under Sage)
- `∂/∂t kap = D (kt t)` at two points: equal to 24 digits. The mass of `kap t` at t = 0.2, 0.5, 0.9 (`mass.py`)
  is 4.674785342521e−43 each time, against `4π hb(0)` = 4.674785342825e−43, its value by hand (quadrature error 1e−10).
- The odd wave of `R = 9.5336952613…`, coefficients solved from automorphy: `hypLap ψ/ψ = 91.1413453364 = s(1−s) = ¼ + R²`;
  `T_2 ψ/ψ = −1.510851797`, `T_3 ψ/ψ = −0.7901569963`, each `√p a_p`; the three walls are zero to 1e−24. No sign or factor is off.

## Docstrings that say more than the Lean
1. `WaveBasis.lean:16-19`: that Einstein's equations near a singularity are the motion on this table, and that "its Wheeler–DeWitt operator
   is this Laplacian", is not stated in the module. In `DeWittWave` the Wheeler–DeWitt operator `wdwOp` acts on three scale factors, and
   `hypLap` is its part on the table. Same: `Basis.lean:13-14`, `Diagonal.lean:15-16`, `Laplacian.lean:17-18`.
2. `Operator.lean:17`, `Compact.lean:12`, `Family.lean:17-18` point to `exists_good` and `finite_good_le`, which do not exist in the module;
   the theorems are `exists_joint` and `finite_joint_le`.
3. `Compact.lean:11`: "eigenvalues that tend to `0`" is not stated by any theorem of the module.
