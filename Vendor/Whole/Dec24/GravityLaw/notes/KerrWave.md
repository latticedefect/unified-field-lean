# KerrWave: the wave equation of the Kerr metric, its hidden conformal symmetry, and s(1 − s)

Lean: `KerrWave.lean` and `KerrWave/{Contracted, Separation, Fields, Hidden, Temperature, Join, Static}.lean`, namespace
`RH.GravityLaw.KerrWave`. No `sorry`, no named `Prop` left as a hypothesis.

## Searched

Over `*.lean`, whole repository with `--no-ignore --hidden`: QueensKerr, hidden conformal, Boyer–Lindquist, Maloney, Teukolsky,
Castro/Strominger, Legendre; and, leaving out `.lake/packages`, sl2 / sl(2 / casimir (lines also naming a bracket, vector field,
differential operator or Kerr). Over `*.md *.sage *.py *.tex` (the second list with `.lake/packages` left out): hidden conformal,
1004.0996, Teukolsky, near region, Boyer–Lindquist; castro, hidden symmetry, separation of variables, carter, spheroidal, Kerr/CFT,
conformal weight. The match lists were cut at 30 to 80 files. Of the matches these were opened: the files under Reused,
`intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean` (first 70 lines), `plans_2026-12-14/kerr_cft/NOTES.md` and the matching lines
of `NEEDS.md`, `READ_KERR.md`, `READ_THESIS.md`, the thesis chapter 4 and the diagnostic. The other matches were not opened. In what was
read there is no wave equation on a hole; `RH.KerrCFT` has the two temperatures as definitions.

## Reused

- `GravityLaw/Defs.lean` (`waveOpC`, `quad`), `GravityLaw/Calculus/Partial.lean` (rules for `coordPartial`).
- `GravityLaw/Horizon/Basic.lean`: `kerrBL`, `kerrInv`, `inverseMetric_kerrBL`, `eq_kerrBL_of_quad`, `kerrDomain`, `kerrExterior`.
- `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean`: `kerr`. `Vendor/Whole/Nov07/KerrComplexTime.lean`: `rp`, `rm`, `D`, `omp`, `omm`.
- `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`: `tL`, `tR`. `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean`: `lap`.
- The fields are those of arXiv:1004.0996, written from memory (the paper was not opened) and checked in `compute/sage/gravity_law/KerrWave/check.sage`
  (output `check.out`): brackets, commuting, both Casimirs, near-region split, all residuals 0.

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. `Σ □Φ` on a mode | `contracted_kerr`, `sig_mul_waveOpC`, `sig_mul_waveOpC_mode`, `sig_mul_waveOpC_mode_div` | proved, no named hypothesis; every sign as in the target. `w`, `m` complex; `R`, `S` complex and `C²` at the point; `p` in `kerrDomain`. The first form does not divide by `R S` |
| 2. Separation | `separation`, `separation_of_ne_zero` | proved. `separation` needs `R ≠ 0` and `S ≠ 0` at one point each only; `K` enters as `radialOp R = K R`, `angularOp S = −K S` |
| 3. Hidden symmetry | `cms_brackets`, `cmsBar_brackets`, `cms_commute` (vector fields: `lieBr_cms`, `lieBr_cmsBar`, `lieBr_cms_cmsBar`), `cas_cms_eq_nearOp`, `cas_cmsBar_eq_nearOp`, `nearOp_mode3`, `radialOp_eq_near`, `dropped_le` | proved for `0 < M`, `a ≠ 0`, `a² < M²`, `r > r₊` |
| 3, more | `temperature_right`, `temperature_left` | proved: within the family `fam` of triples, equality with the near-region operator forces `β² = (2πT_R)²` (no `t` in the exponential), `β² = (2πT_L)²` (`V₀ = u₀∂_t`, `v₀ = 0`). `horizonV_eq`: the first-order operators in it are `(r_±² + a²)(∂_t + Ω_±∂_φ)` |
| 4. Join | `casimir_eq_neg_lap_iff`, `cas_of_lowest`, `cas_weight`, `cas_weight_half`, `nearRadialOp_weight`, `static_separation`, `staticWave_solves` | proved, with a sign: `l(l + 1) = −lap 2 s` iff `s = l + 1` or `s = −l` |
| All together | `sig_mul_waveOpC_eq_casimir`, `kerr_wave_casimir` | proved |

## Which terms the near region drops

`radialOp = nearRadialOp + (r² + 2M(r + 2M)) w² + (a²w² − 2amw)` (`radialOp_eq_near`). The last bracket is constant, so it moves into
the separation constant: `K_CMS = K + 2amw − a²w²`. The term dropped is `(r² + 2M(r + 2M)) w²`, of modulus at most `7ε²` if
`|w| r ≤ ε` and `|w| M ≤ ε` (`dropped_le`). As operators, with nothing dropped:

`Σ □Φ = C Φ + Δ_{S²} Φ − (Σ + 2M(r + 2M)) ∂_t²Φ` (`sig_mul_waveOpC_eq_casimir`).

At `w = 0` nothing is dropped (`radialOp_static`, `static_separation`).

## What the join says and does not say

- The relation has a minus sign: the Casimir is `−s(1 − s)`. The record's waves have `lap 2 s = s(1 − s)`, at `s = ½ + iν` equal to
  `¼ + ν²`; there the Casimir is `−(¼ + ν²)`. The static waves `staticWave M a l` have Casimir `l(l + 1) ≥ 0`, that is real
  `s = l + 1`, not `s` on the half line.
- `cas_weight` gives an eigenfunction for every complex `s`, so also on the half line. It is `C²` and nowhere zero outside the
  horizon, but for `s ≠ 0` its azimuthal number `−2πi(T_L + T_R)s` need not be an integer, so nothing here says it is single-valued
  under `φ → φ + 2π`. No boundary condition is imposed anywhere, so nothing here selects a spectrum of `s`.
- The vector fields `V_{±1}`, `V̄_{±1}` contain `e^{±2πTφ}` and are not invariant under `φ → φ + 2π`: the symmetry is local.
- The extremal hole `a² = M²` and `a = 0` are not covered: the fields divide by `T_R` and by `a`.

## Next step

A boundary condition: state for `static_separation` with an `S` that is `C²` at both poles that `s = l + 1` or `s = −l` with `l` a
natural number. Second: the Casimir as the wave operator of a three-dimensional anti-de Sitter metric in the coordinates `w⁺, w⁻, y`,
through `Covariance.waveOpC_pullback`, which joins it to the half-space waves.

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.KerrWave`: `Build completed successfully (10898 jobs).`

`scripts/lean_queue.sh …/Axioms/KerrWave.lean`:

```
'RH.GravityLaw.KerrWave.contracted_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.sig_mul_waveOpC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.sig_mul_waveOpC_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.sig_mul_waveOpC_mode_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.separation_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.lieBr_cms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.lieBr_cmsBar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.lieBr_cms_cmsBar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cms_brackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cmsBar_brackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cms_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cas_cms_eq_nearOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cas_cmsBar_eq_nearOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.radialOp_eq_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.dropped_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.nearOp_mode3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.horizonV_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.sig_mul_waveOpC_eq_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cas_of_lowest' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cas_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.cas_weight_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.nearRadialOp_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.casimir_eq_neg_lap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.static_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.legendre_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.staticWave_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.kerr_wave_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.temperature_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.KerrWave.temperature_left' depends on axioms: [propext, Classical.choice, Quot.sound]
```
