# pole_port — OpenAI's pole theorem `BSDSpec.Trace.Pole.goal` compiled on our pin, and the `GL_n` join

Tom, 2026-12-27: "the new bsd paper we pulled in did you pull out and check the Riemann for standard and pairwise Rankin–Selberg
L-functions of regular algebraic polarizable cuspidal representations of GL_n over totally real or CM fields", "we don't have this
already?", then "Port 191 modules at 0364b3e0, compile Pole.goal, write the GL_n join to GeneralGLn".

The theorem is `th:automorphic` of OpenAI's *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*
(December 25, family 387); the statement and the proof, checked step by step, are in `literature/papers/openai2026bsdabelian.md`.
Its one new ingredient is the paper's `th:tensor`, which is OpenAI's Lean `BSDSpec.Trace.Pole.goal`. The rest is two inputs from the
automorphic literature (BLGGT's Galois representations, JPSS/Cogdell's functional equations) and a reflection.

## What was copied, and from where

The import cone of `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI` (their `Pole.goal : Goal canonical`) at openai/math
`0364b3e06d1c3b91010358658966a9ae79491f15` (the commit of `../sac_port/`), folder `lean/`, Apache-2.0 (`Ports/OpenaiErh/LICENSE`):
2,585 modules. Walked file by file from raw.githubusercontent.com, stopping at modules already in `Ports/OpenaiErh` (their cones are
ported): `closure.tsv`. **191 new** (1.57 MB): 99 of `BSDSpec.Trace` (Sums 26, Est 10, Log 8, Template 8, CompactKit 6, Rho 5,
Transfer 5, Pole 3, …), 68 of `BSD.P7` (Graph 15, Transport 13, Energy 11, Rank 4, Cert 3, Near 2, …: the prime graphs, energy and
transport of the Frobenius cancellation), 9 of `BSD.P2`, 15 single files. The 121 ported modules on the cone's boundary are the
upstream files at this commit (103 byte-identical, 18 identical to what the SAC port copied before its repairs). `MANIFEST.sha256`:
the 191 as copied, before repairs. Scan: no `sorry`, `axiom`, `admit`, `native_decide`; one Mathlib module absent here
(`Mathlib.Basic.Complex.Basic`, renamed by `port_edits.py`). ASTERISM indexes `Pole.goal` from source at this commit but has not
replayed it at our pin.

## Repairs (each marked `-- PORT:`)

`repairs.diff` is every change against the files as copied (`MANIFEST.sha256`): **99 of the 191 files**, 126 `-- PORT:` lines.
No statement was changed; each repair is the same proof on our pin's names.

1. The shared scripts, run first: `../../plans_2026-12-12/openai_erh/port/port_edits.py` (40 `OAI.PortShim` imports, the
   `Mathlib.Basic.Complex.Basic` import, the zero cases of tensor-product inductions), `../../plans_2026-12-20/bsd_rank/bsd_port_edits.py`,
   `../sac_port/sac_port_edits.py`, and `../sac_port/sac_gcongr.py` (56 `OAI.PortGCongr` imports; it also gave the import to three
   SAC files that use `gcongr`, `BSD/P2/Pole/Pins`, `PolesBasic`, `PolesWidth`, which build with it). `sac_port_edits.py` would not
   parse (an apostrophe inside a single-quoted string in its last entry); fixed there.
2. **17 files** given the file-wide `set_option backward.isDefEq.respectTransparency false` by `scripts/oai_transparency.py`, by
   hand or through `scripts/oai_autorepair.py` (the kernel checks every proof): `BSD/FPlace/Local`, `BSD/P2/Teleport`,
   `BSD/P7/Energy/{Flat, Mean, Studio/Fuse}`, `BSD/P7/Graph/{Density, Geom}`, `BSD/P7/Rank/{Realize, Slice}`,
   `BSDSpec/Trace/{Coind, CompactKit/Adjoint, Soft, Template/Application, Template/Colors, Template/Table, Transfer/Impl/Peel}`,
   `LatticeClosed`. The failures had Lean's note "not type-correct under the `implicit` transparency level" or were rewrites
   through `Nat.Primes`, `GalAbs ℚ` against `Gal(Qbar/ℚ)`, and `{r // 0 ≤ r}` against `NNReal`.
3. **By hand, 9 files:**
   - `Semisimple.lean`, `BSDSpec/Trace/Soft.lean` (twice): the zero case the tensor rule adds needs `⟨0, map_zero _⟩` and
     `simpa using Weak.const (ℓ := ℓ) (X := G) (0 : ℂ)`, not `simp`;
   - `BSDSpec/Trace/Sums/Fourier.lean`: our `toReal_eLpNorm` takes the measurability of `u`;
   - `BSD/P7/Places.lean`: their `Measurable.of_eval` is our `measurable_pi_lambda`;
   - `BSD/P7/Graph/Contact.lean`: their `Filter.eventuallyEqSet_iff` is our `Filter.eventuallyEq_set`;
   - `BSD/P2/Teleport.lean`: our `iInf_of_empty` is stated for `ι : Type`; `iInf_of_isEmpty` with `sInf_empty` holds for `Sort`;
   - `BSDSpec/Trace/CompactKit/Adjoint.lean`: our `FreeGroup.induction_on` names its first case `C1` (three inductions), and the
     compact-element lemma is `CompleteLattice.IsCompactElement.exists_finset_of_le_iSup` with the lattice explicit;
   - `BSDSpec/Trace/Template/Descend.lean`: our `simp` leaves `0 = ↑0`, closed by `rfl`.

## Build

`scripts/oai_cone.py --batch 2 OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI` inside `scripts/memguard.sh`, log
`build.log`, two passes: the first ended at 2,568 of 2,585 (24 min, 410 lake calls); after the last repairs the second built the
rest: **2,585 of 2,585, 0 failed** (13 min, 344 calls). Lowest available memory 26.7 GB, largest Lean process 1.9 GB. The edit
scripts rewrote some ported files with the same text; their new times made lake recompile part of the SAC cone.

`#print axioms OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.goal`: `[propext, Classical.choice, Quot.sound]`, on Lean
4.33.1 / Mathlib `0df444a` (`axioms.out`, from `Vendor/Whole/Dec27/GLnPolarized/Axioms/Join.lean`; also `IsPure.hasPole_adj` and
`IsPure.adj`, the two lemmas of the cone the join uses by name).

## The join

`Vendor/Whole/Dec27/GLnPolarized/` (`RH.GLnPolarized`):
- `Burnside.lean`: Burnside's theorem from Mathlib's Schur and Jacobson density; descent of spanning along a field embedding; for
  `ρ : G →* GL_n(K)` and `ι : K →+* ℂ`, irreducibility of `ι ∘ ρ` gives the hypothesis `hirr` of `RH.GeneralGLn.glue_unique`.
- `Reflection.lean`: on OpenAI's `HasPole`, the completion off the pole (identity theorem on the half-plane minus a point), no zero
  right of the line, the paper's `prop:reflection` (`zeros_on_line`), and `le_one_of_order` (a simple pole bounds the pole order).
- `Join.lean`: `zeros_on_line_of_pure` (standard), `rankinSelberg_zeros_on_line` (pairs), `irred_of_order` (absolute
  irreducibility from the simple pole of the completed self-product), and `span_range_eq_top_of_order`, `glue_unique_of_order`,
  `euler_factor_determined_of_order` (`GeneralGLn` with `hirr` supplied).

18 theorems, every one `[propext, Classical.choice, Quot.sound]` (`axioms.out`), checked in the LSP and built under memguard.
