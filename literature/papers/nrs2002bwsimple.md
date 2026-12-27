# nrs2002bwsimple — Nebe, Rains, Sloane, *A Simple Construction for the Barnes–Wall Lattices*

arXiv:math/0207186v1, `nrs2002bwsimple.pdf`. Read in full 2026-12-27 (10 pages).

Used:
- §2, Theorem 2.1: the balanced Barnes–Wall lattice `M_m = M₁^{⊗m}` (`M₁` the `ℤ[√2]`-span of the 8-PSK points); its rational part is
  `L_m`, its purely irrational part `√2 L'_m`; generator matrix `G₁ = [[√2, 0], [1, 1]]`, `G_m = G₁^{⊗m}`.
- §3: `𝒞_m = Aut(M_m)`; Runge's theorem (3.1), the Molien series (3.2, 3.3), the unique harmonic invariant of degree 8 (3.4).
- §1: Barnes–Wall lattices are the densest known packings in dimensions 1, 2, 4, 8, 16, and less dense than other known packings from
  dimension 32 on.

Cited in: `Vendor/Whole/Dec27/BW32Clifford/Seam.lean` (the `√2` structure behind `J_k = √2 h_k` and the flag `J₀(L32rm) ≅ √2·BW₃₂`).
