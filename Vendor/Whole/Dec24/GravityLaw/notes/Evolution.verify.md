# Evolution: check of the statements

## Compile, constructs, axioms
- `scripts/lean_queue.sh` on `Vendor.Whole.Dec24.GravityLaw.Evolution`: "Build completed successfully (10937 jobs)", exit 0; on `….Evolution.Metric`:
  "Build completed successfully (10965 jobs)", exit 0. Only linter warnings, none from this module.
- `scripts/lean_queue.sh` on `Axioms/Evolution.lean`: exit 0, 30 theorems, each `[propext, Classical.choice, Quot.sound]`.
- No sorry, axiom, native_decide, unsafe, implemented_by, extern, admit or #eval in the module's files.

## Targets
1. ok. `schOp_reduce`, `isWheelerDeWitt_iff` (`Evolution/Equation.lean`). `C²` in `s` is assumed; both operators are explicit.
2. ok. `kg_const`, `kg_pos`, `kg_neg` (`Evolution/KleinGordon.lean`). `kg` is the integral of the target; the closed formula `kg_combo` is proved.
3. ok. `U_wave`, `U_group`, `U_unique` (`Evolution.lean`). `K` is the closed span of the waves of the family.
4. ok. `schrodinger_coef` for every `f` in `K`; `schrodinger`, `schrodinger_iff` in norm; `energy_energy` and
   `hypLap_wave` for the square; `restore_waveFn` for the Wheeler–DeWitt equation.
5. ok. `born_probability`, `born_compl_tile`; `volume` on Mathlib's upper half plane has density `1/y²`.
6. ok. `energy_spectrum`, with `gap_le` from `wave_on_half_line`. The spectrum contains every `γ_j`, so it is not empty.

The hypotheses are inhabited: `nonempty_waveFamily`, from `exists_heckeWave_seq`. No named Prop is a hypothesis.

## Tests (`compute/sage/gravity_law/Evolution/verify/`)
- `Restate.lean`: targets 1, 2 (sign on a mode), 5 and the spectrum's nonemptiness written out raw and closed by the module's theorems; exit 0.
- `check.sage`, `sage.out`: residual of the reduction below 4e-14 at three points; `Ω` on a mode is `±2γ` at `s = 0.3, 1, 5`; both radial
  solutions satisfy the equation; `waveOpC_eq`'s factor `−½ s⁻²` agrees to 5e-16 at two points; `√(4π² − ¼) = 6.2633`.

## Docstrings that say more than the Lean
- `Evolution.lean:183`: "The square of the generator is `hypLap − ¼`" and "the generator is the positive square root"; the theorem
  is for finite combinations of waves only, and no operator `hypLap − ¼` on `K` is defined.
- `Evolution/Diagonal.lean:18-19`: the same, "with the square root of `hypLap − ¼` as its generator", in a file with no `hypLap`.
- `Evolution.lean:22-23`: "the quantum theory whose states are the Wheeler–DeWitt solutions on the table"; the states are the
  closed span `K` of one chosen orthogonal sequence, and `K` is not proved to be all of `L²` of the tile.
