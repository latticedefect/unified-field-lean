# sac_port — OpenAI's proof of synthetic Riemann–Roch, compiled on our pin

Tom, 2026-12-27: "port the SAC proof so Spectral.Zeta is unconditional", "but amke sure you don't just overport", "look to see
how it wries and reduces into my stuff".

## What was copied, and from where

The import cone of `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution` (their `result : Theorem`, the existence of a
stock of arithmetic sections and a cohomology on it with `RiemannRoch`, `Spectral.Zeta` and the rest of `Solution`) at
openai/math `0364b3e06d1c3b91010358658966a9ae79491f15`, folder `lean/`, Apache-2.0 (`Ports/OpenaiErh/LICENSE`). Walked file by
file with `../../plans_2026-12-20/bsd_rank/walk_closure.py` (raw.githubusercontent.com, never the repository):
`closure.tsv`, **3,381 modules, 29.4 MB**, importing only Mathlib and Lean. Against `Ports/OpenaiErh`: 5 identical (the
statement files ported earlier today), 3,376 new, none differing. `MANIFEST.sha256`: the 3,376 as copied, before repairs.

`Spectral.Zeta` alone needs 3,300 of the 3,381 (the cone of `SAC.Spectral.Zeta`, `SAC.ComparatorSACRiemannRoch` and
`BSD.P2.Exists`, the existence of the section system): the full `Solution` is 81 files more and keeps the one cohomology `R`
that satisfies both `RiemannRoch` and `Spectral.Zeta`. A bare `Spectral.Zeta` can be met by a category rigged so that its
lengths are the formula; the content is in the construction.

## The wiring map: each piece against the tree

| piece of the cone | files | what it is | the tree |
|---|---|---|---|
| `BSD.P1` with `Common`, `CFT` (cone of `P1.Comparator`) | 876 | Artin holomorphy and RH for every Artin `L`-function; positive interpolation at the zeros | the same theorems in Alpöge's proof (`RH.AlpogePortTargets.artinHolomorphy`, `artinERH`, `artinGRH`) and `RH.riemann_hypothesis`; P2 is written on P1's objects (`Irr`, `mult`, `center`, `HS`, `ArtinRep`), so it cannot be fed Alpöge's instead. To join: OpenAI's `Artin.Statement` against `artinERH` |
| `BSD.P2.Zeta`, `Spectrum`, `Profile`, `Seam` | ~90 | the energy as a sum over the Artin zeros, the seam's transform `P(z) = ∫ e^{zt} p` | Tom's Weil form: joined (`RH.SyntheticRR.weilForm_eq_zeroSum`, from `ConnesRZ.explicit_formula` and `RH.Plans.FillM3M7.weilDistribution_conv_window`) |
| `BSD.P2.Rect`, `Diagonal`, `Edges`, `Tape`, `Wild` | ~300 | the two axes, the translates of the diagonal, local intersection at each place | Tom's surface `Vendor/Whole/Dec20/BsdRank` (`C × C`, the Frobenius graphs, the common quotient mod `pᵏ`); joined at the shift by `j log q` (`RH.SyntheticRR.h1_echo_graph`) |
| `BSD.SharedCat`, `CAT` | 179 | length categories: cuts, rank, the complete lattice of subobjects | the newer form of the rank proof's `Sheet` (`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/Cat`, ported 12-25); no file shared |
| `BSD.P2` rest, `H`, `H2`, `Flat`, `Log`, `Probe` | ~1,850 | the construction of the sections: ultraproducts, jets, the entropy inequality, tensor powers, the complexes | not in the tree |
| `BSDSpec.SAC` | 46 | the statements and their assembly | 5 ported earlier today |

No file of the cone is in the tree, and the cone imports nothing of RADCOM or of the ERH port.

## Repairs (each marked `-- PORT:`)

1. `../../plans_2026-12-12/openai_erh/port/port_edits.py` (shim imports, `Mathlib.Basic.X`, tensor zero cases): 612 files.
2. `../../plans_2026-12-20/bsd_rank/bsd_port_edits.py` (Mathlib modules absent here): 9 files.
3. `sac_port_edits.py` (this folder): four more Mathlib modules absent here (`Algebra.Group.Pi.Torsion` → `Pi.Lemmas`,
   `Basic.ExistsUnique` → `Logic.ExistsUnique`, `…BinaryProducts.ProdComparison` → `…BinaryProducts`,
   `Topology.Algebra.Group.ZPow` → `Group.Basic`), and the build failures as they are repaired (`EDITS`).

Scan of the cone: no `sorry`, no `axiom`, no `native_decide`.

`repairs.diff` is every change against the files as copied (`MANIFEST.sha256`): **1,089 of the 3,376 files**, of which
- 612 by the shared `port_edits.py` (576 `OAI.PortShim` imports for names their pin has and ours lacks, 21 zero cases of
  `TensorProduct.induction_on`, the `Mathlib.Basic.X` imports);
- 405 by a file-wide `set_option backward.isDefEq.respectTransparency false` (`scripts/oai_transparency.py`, applied by
  `scripts/oai_autorepair.py` as the build failed): their `simp` and `rw` accept goals that are equal only after unfolding
  instances, ours checks at instance transparency; the kernel still checks every proof;
- 264 by `sac_gcongr.py` (`public import OAI.PortGCongr`, the `gcongr` tags their pin puts on Mathlib lemmas);
- **98 files by hand, 151 `-- PORT:` marks**: Mathlib renames (`Sigma.ι_comp_desc` → `ι_desc`, `Pi.tsum_apply` → `tsum_apply`,
  `Finset.prod_lt_prod`, `StrictMono.range_inj`, `Subgroup.isClosed_of_discrete`, `Rat.ofScientific_def_eq_if`,
  `finsum_le_finsum'`), arguments that moved (`Measure.map_smul c μ f`, `isIntegral_algebraMap_iff` with its injectivity,
  `IsNonarchimedean` lemmas without `map_neg`/`map_one`, `TFAE.out` indices from 0), `AddMonoidAlgebra.coeff` against
  `MvPolynomial.coeff` (a `rfl` bridge), `filter_upwards` on applied sets, and goals our tactics leave in a different order
  (`convert` leaving an instance goal first, closed by `rfl`, in `P2/Recovery/Kernel/Decode`).

No statement was changed. Each repair is the same proof on our pin's names.

## Build

`scripts/oai_cone.py --batch 2 OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution` (two modules per lake call, each
inside `scripts/memguard.sh`, pool `o`), log `build.log`. Then `Vendor/Whole/Dec27/SyntheticRR/Unconditional.lean`.

**Result: 3,383 of 3,383 built, 0 failed** (the last pass 503 lake calls, 19 min; with the earlier passes about 2.5 hours).
`#print axioms OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result`: `[propext, Classical.choice, Quot.sound]`, on Lean
4.33.1 / Mathlib `0df444a`.

`Vendor/Whole/Dec27/SyntheticRR/Unconditional.lean` (in `Vendor.lean`, `Axioms/Unconditional.lean` beside it, all five standard):
`exists_cohomology` takes `w`, `A` and the one `R` with `RiemannRoch ∧ Spectral.Zeta` from `result`; the four joins of
`WeilLength` then hold with no hypothesis. One point of elaboration: `Solution.cohomology` is stated where only the
statement files are imported, so its zero morphisms on `Ind A.C` come from the bound `Abelian`; the proof's cone brings
`IndBasic`'s priority-1100 `Preadditive (Ind C)` and Mathlib's `Preadditive.Indization`, which the file sets aside
(`attribute [-instance]`) so that its statements read exactly as OpenAI's.

