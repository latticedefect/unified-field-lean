# Files of session 735210075411 (all but `leansrc/`), sorted 2026-12-24

Sources were at `intake/raw/scratch_rescue_2026-12-24/735210075411/`; the originals are in git at 5e595429b. `leansrc/` is in `LeeYang/`.

## Moved here

- `lt/AsanoGrace.lean`: moved to `Vendor.Whole.Dec23.RotorLeeYang.AsanoGrace`, unchanged.
- `lt/HeckeRotor.lean`: `hecke_rotor`, `hecke_rotor_decay` moved to `Vendor.Whole.Dec23.RotorLeeYang.PaperStatements`; its other declarations are a copy of `LeeYang/Challenge.lean`.
- `lt/Same3.lean`: the two `Iff.rfl` examples, `paper_1_1_b`, `paper_1_5_c` moved to `Vendor.Whole.Dec23.RotorLeeYang.PaperStatements`; its other declarations are a copy of `LeeYang/Challenge.lean`.
- `tools/su2.py`: moved to `su2_tube.py`: the tube is `g + g* > 0` for `D = 4`, the Lie norm is the operator norm, the plaquette factor has a zero in the tube (the numbers behind "Its method on a plaquette" in `intake/raw/plans_2026-12-23/rotor_lee_yang/NOTES.md`). Run: `/opt/homebrew/bin/python3 su2_tube.py`.
- `up/z.py`: moved to `su_n_one_site_mpmath.py`: the one-site integrals of `rotor_lee_yang/scratch/su_n_one_site.py` by a second method. Run: `/usr/local/bin/sage -python su_n_one_site_mpmath.py 'SU(3)' 3 1`.
- `src/x/main.tex`: moved to `DAmbrosio_2612.05780v1.tex`: the paper (I. D'Ambrosio, CC BY 4.0) whose Lean is `LeeYang/`.

## Deleted as copies

- `lt/Same.lean`, `lt/Same2.lean`: `LeeYang/Challenge.lean` and the examples and first theorem now in `PaperStatements` (`paper_thm_1_1_b` is `paper_1_1_b`).
- `lean/LeeYang/{Challenge,Check,Defs,Solution}.lean`: byte for byte the files of `leansrc/`, now `LeeYang/{Challenge,Check,Defs,Solution}.lean`.
- `agentB/StiffTest.lean`: `Vendor/Whole/Dec23/RotorGap/Stiffness.lean` (four docstring passages differ).
- `trA.lean` to `trE.lean`: earlier states of `Vendor/Whole/Dec23/CubeGlue/TetracodeRoots.lean`; every statement is there.
- `tetra_noroots.lean`: earlier state of `Vendor/Whole/Dec23/CubeGlue/Tetracode.lean`; every statement is there.
- `iso/a.lean`, `iso/b.lean`, `iso/c.lean` (`prod_two` over `ℝ`, three proofs): the real case of `RH.CubeGlue.prod_two`, `Vendor/Whole/Dec23/CubeGlue/FluxSum.lean`; derived from it in Lean before deleting.
- `cnt.lean` (`t10`, 27 roots with charges 1 and 0 in the first two slots): `RH.ColourGlue.card_rootsOf` at the word `(1, 0)`, `Vendor/Whole/Dec23/CubeGlue/TetracodeRoots.lean`; derived from it in Lean before deleting.
- `up/code.py`, `up/cube.py`, `up/su3.py`: earlier versions of `lattice_code.py`, `cube_check.py`, `colour_check.py` in `intake/raw/plans_2026-12-23/cube_glue/scratch/`. `su3.py` also printed the reversed-base cube in both orientations and `∫|χ|⁴`, which the filed version does not.
- `up/flux.py`, `up/plaq4.py`: earlier versions of `flux_glued_zeros.py`, `plaquette_link_field.py` in `intake/raw/plans_2026-12-23/rotor_lee_yang/scratch/`.

## Deleted as probes

- `chk.lean`, `chk2.lean`, `chk3.lean`, `agentB/ax1.lean`: only `#check`, `#print`.
- `instname.lean`: an `#eval` listing names in one module.

## Deleted as session tooling

- `apply_work.py`, `commit_head.py`, `commit_mine.py`, `file.py`, `file2.py`, `edits.py`, `edits2.py` to `edits12.py`, `edits9b.py`, `edits_none.py`: edits and commits of notes; the text is in the tree in that or a later wording.
- `mkcube.py`, `patchcube.py`: text substitutions that wrote `CubeGlue/ColourCube.lean`.
- `fltcount.py` (counts Fermat files on disk), `tools/strip.py` (text of a web page).

## Repairs

- `-- PORT:` in `PaperStatements.lean`: the repeated `Challenge` definitions are imported from `LeeYang/Challenge.lean`; the retained statements and proofs are unchanged. The module has a new header docstring.
- Proofs left as sorry: none. Renamings of declarations: none.
