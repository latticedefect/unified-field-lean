# Evolution: time, the inner product and unitarity for the Wheeler–DeWitt solutions

Lean, namespace `RH.GravityLaw.Evolution` (all under `Vendor/Whole/Dec24/GravityLaw/`):
- `Evolution/Diagonal.lean`: the unitary group with given frequencies on a Hilbert basis, its self-adjoint generator, when the
  evolution is differentiable, the spectrum of the generator. Abstract Hilbert space, Mathlib only.
- `Evolution/Family.lean`: the waves as a family `WaveFamily` (`s_j = ½ + iγ_j`, `γ_j > 0`), the space `K`, its Hilbert basis.
- `Evolution/Equation.lean`: `wdwOp`, `schOp`, the reduction, the linear space of solutions, the separated solutions.
- `Evolution/KleinGordon.lean`: the form `kg`.
- `Evolution.lean`: `U`, the generator `energy`, the solutions, the probability, `wheelerDeWitt_evolution`.
- `Evolution/Metric.lean`: the join to `RH.GravityLaw.DeWittWave` (a leaf; `Evolution.lean` does not import it).

## Searched and found
`rg --no-ignore --hidden -i`, over `*.lean`: `BilliardBound|HeckeWave|hypLap`;
`wheeler|klein.?gordon|one.?parameter.*(unitary|group)|schrödinger|unitaryGroup.*continuous`;
`time.?evolution|unitary.?(evolution|flow)|one_parameter|oneParam|kleinGordon`; `HilbertBasis`;
`IsSelfAdjoint.*LinearPMap|LinearPMap.*(spectrum|resolvent)|→ₗ.[`. Over `*.md *.sage *.py *.tex`:
`klein.?gordon|wheeler.?de.?witt`. The file lists were read, some cut at 30 to 80 names; the Lean opened or read by matching
lines is below. The notes, Sage and Python hits were not opened, except `quantum_gravity_needs/READ_BILLIARD.md` (its opening)
and the matching lines of `NEEDS.md` (row B5 is this module).
- Imported: `Vendor/Whole/Dec22/HartnollAdelic/WaveCount.lean` (`exists_heckeWave_seq`), `WaveCoeff.lean` (`HeckeWave`),
  `Vendor/Whole/Dec21/BilliardBound/` (`wave_on_half_line`, `hypLap_eq`, `Table`, `Operator`'s `H` and `inner_eq`),
  `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean` (`lap`), `Definitions/Def_RH_Triangle_Scattering.lean` (`hypLap`),
  and, in `Evolution/Metric.lean`, `Vendor/Whole/Dec24/GravityLaw/DeWittWave.lean`.
- Read by matching lines, not used: `Vendor/Nov02/BKOperator.lean` (self-adjoint partially defined operators),
  `Vendor/Nov02/BKModular.lean` (the dilation subgroup), `.lake/ym_gap/YMGap/ComplexTime.lean` and `GapSupport.lean` (imaginary
  time for the YM theory), `Vendor/Whole/Nov01/BCSpec.lean`.
- `Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Packets.lean` has a Klein–Gordon form on a null coordinate, `i ∫ (ḡ h′ − ḡ′ h)`:
  the same sign convention as `kg`.

## Targets
| target | Lean | status |
|---|---|---|
| 1 reduction | `schOp_reduce` (`schOp (reduce Ψ) τ = e^{τ/2} wdwOp Ψ (e^τ)`), `isWheelerDeWitt_iff` (an iff) | proved |
| 2 conserved | `kg_const`; closed formula `kg_combo` | proved |
| 2 signs | `kg_pos` on `posSpan`, `kg_neg` on `negSpan`, `kg_pos_neg` (the two orthogonal) | proved |
| 3 unitary group | `U_wave`, `U_group`, `U_unique` | proved |
| 4 Schrödinger | `schrodinger_coef` (every `f`, on the expansion), `schrodinger` (norm, `f` in the domain), `schrodinger_iff` (differentiable exactly there), `energy_isSelfAdjoint` | proved |
| 4 the square root | `energy_energy` (square is `hypLap − ¼` on finite combinations), `energy_nonneg` | proved |
| 4 solutions | `restore_waveFn`, `restore_waveFn_eq` | proved |
| 5 probability | `born_probability`; `exists_norm_one`, `born_compl_tile` | proved |
| 6 spectrum | `energy_spectrum` (closure of the frequencies, inside `[√(4π² − ¼), ∞)`), `energy_lower_bound`, `gap_le` | proved |
| all together | `wheelerDeWitt_evolution` | proved |

Not asked for, proved: `kg_eq_inner` (the Klein–Gordon form of two evolved states is `2 ⟨f, energy g⟩`); `waveOpC_eq` and
`field_solves` (the equation in `s` is `−2 s²` times the wave equation of `DeWittWave.dewittMetric`, and every finite combination
solves that wave equation on the nappe).

No named Prop is left as a hypothesis. No sign or factor of a target changed: with `Ω = i s² ∫ (Ψ̄ ∂_s Ξ − ∂_s Ψ̄ Ξ)` as written,
`Ω(s^{−s_j}ψ_j, s^{−s_j}ψ_j) = 2γ_j ‖ψ_j‖²` and its partner has `−2γ_j ‖ψ_j‖²`.

## What the statements mean
- `exists_heckeWave_seq` gives `Im s_j ≠ 0` of either sign. `WaveFamily.ofSeq` keeps its waves and sets `γ_j = |Im s_j|`; a wave
  with exponent `s` is one with exponent `1 − s` (`heckeWave_one_sub`), so nothing else changes. Every theorem is for an
  arbitrary `WaveFamily`; `nonempty_waveFamily` shows there is one.
- `IsWheelerDeWitt Ψ` asks for `C²` in `s > 0` and in `z`, zero on the walls, and `s² Ψ_ss + 2s Ψ_s + hypLap Ψ = 0` for `s > 0` on
  the upper half plane. The derivatives in `wdwOp` are therefore derivatives of differentiable functions.
- "Positive" is: real, and `> 0` at each nonzero element of the span. "Conserved" is for all `s, t > 0`.
- `hypLap − ¼` acts on functions, `energy` on classes in `K`. `energy_energy` ties them on finite combinations, which are dense.
  For a general `f` in `K` the equation is the one on the expansion, and in norm exactly for `f` in the domain.
- `K` is the closed span of one sequence of orthogonal waves. That `K` is all of `L²` of the tile is not claimed.
- The measure is `volume` on Mathlib's upper half plane, `dx dy / y²`, restricted to the tile.
- `pmapSpectrum` is defined here: the complement of the points where `A − z` has a bounded inverse onto the domain.

## Next step
`WaveBasis` (being written in this folder) is about the waves spanning `L²` of the tile. A complete orthogonal sequence of Hecke
waves given to `WaveFamily.ofSeq` makes `K` the whole space, and all the theorems here apply to it unchanged.

## Build
`lake build` of `Evolution`: "Build completed successfully (10937 jobs)." Of `Evolution.Metric`: "Build completed successfully
(10965 jobs)." `Axioms/Evolution.lean` printed:
```
'RH.GravityLaw.Evolution.nonempty_waveFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.gap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.schOp_reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.isWheelerDeWitt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.radial_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.sep_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.solSpan_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_combo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_pos_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.U_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.U_group' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.U_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.energy_isSelfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.schrodinger' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.schrodinger_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.schrodinger_coef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.energy_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.restore_waveFn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.kg_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.born_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.exists_norm_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.energy_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.energy_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.wheelerDeWitt_evolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.waveOpC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Evolution.WaveFamily.field_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
```
