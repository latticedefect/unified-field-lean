# pelavasnearylake2001 — "Properties of the instantaneous Ergo Surface of a Kerr Black Hole" (Pelavas, Neary, Lake; Queen's University, 2001)

PDF: `pelavasnearylake2001.pdf` (16 pages, 8 of text), arXiv:gr-qc/0012052v2, 19 Mar 2001, fetched from
`https://arxiv.org/pdf/gr-qc/0012052` on 2026-12-23 (Tom: "just pull the ppare from online"). Text read end to end 2026-12-23,
figures not. The thesis cites it under this key in Chapter 4 (`intake/raw/thesis_other/04_substrate/chapter.md`, l. 2447).

## What it states (`A = a/m`)
- Metric of the ergosurface (9), (10), p. 2; its area in closed form (11).
- Total curvature `T_S = 4π√(1 − A²)` (19), p. 4. Footnote 2: no analytic proof, only a numerical demonstration. The thesis has
  a proof (receipt 208: `K dA` is an exact derivative, so the integral is a boundary term).
- Two conical points on the axis, deficit `2π(1 − √(1 − A²))` each (22); Gauss–Bonnet with cone points (24), p. 5, whose polyhedral
  case is Descartes' theorem (25).
- The ergosurface embeds in Euclidean 3-space for `A ≤ 1`, the horizon only for `A ≤ √3/2` (p. 7, condition (43)).
- At `A = 1` the paper keeps `χ = 2` "with cusps". The thesis is sharper: both poles are then at infinite distance.

## Against the record (quick test, 2026-12-23; `intake/raw/plans_2026-12-23/queens_kerr/scratch/`)
On the hole of a Hecke eigenvalue `λ ≥ 2√q` at `q` (`M = λ/4`, `a = √q/2`):
- `√(1 − A²) = T_R/T_L` of `RH.KerrCFT` (`ratio`), so `T_S = 4π T_R/T_L = 4π√(λ² − 4q)/λ`. It is zero at the Ramanujan edge.
- At the photon `λ = q + 1` it is `4π(q − 1)/(q + 1)` (`photon`), with deficit `4π/(q + 1)` at each pole.
- The photon's horizon passes `A ≤ √3/2` exactly for `q ≥ 3` (`embeds`): `q = 3` is the threshold and `q = 2` the only prime that fails.
- The thesis's golden split `A = φ^(−1/2)` is the photon's hole at `q = φ³`.
`QueensTest.lean` checks `ratio`, `photon` and `embeds` (standard axioms). `T_S` itself and the embedding condition are the
paper's, checked by quadrature at `q = 2, 3, 5, 7, 11, φ³` (`prime_holes.out`), not proved in Lean.
The full comparison with the Lean black holes is in `intake/raw/plans_2026-12-23/queens_kerr/NOTES.md`.
