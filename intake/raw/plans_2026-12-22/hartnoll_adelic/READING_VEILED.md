# Hartnoll–Zhiboedov, *A veiled BKL singularity and its holographic probes* (arXiv:2611.41791v1), against the record

Read for the same request as `READING_ADELIC.md` (Tom, 2026-12-22). 30 Nov 2026, CC BY 4.0.

**How read.**
- arXiv's HTML (`https://arxiv.org/html/2611.41791`) was read by a fetch agent: body, footnotes, tables and Appendices A–D.
  The agent did not read the reference list past about [98].
- The agent printed every numbered equation with its LaTeX. The rows below are from that list. No PDF was read, and
  nothing here was checked against the paper by me.
- Lean names were read off the tree on 2026-12-22.

## What the paper does

- **The bulk.** 11-dimensional supergravity truncated on `S⁷` (ABJM's `AdS₄ × S⁷/ℤ_k`) to 4d Einstein–`SU(2)` Yang–Mills
  with a cosmological constant.
- **The black hole.** A planar, magnetically sourced AdS₄ black brane. Its interior is Misner's mixmaster: a particle on
  `ℍ²` with "electric" walls `u = ±1` and a "magnetic" wall `u² + v² = 1` (eqs. 2.15–2.17).
- **Veils.** A magnetic bounce puts a complex extremal surface, a "veil", in the complexified geometry. The veil cuts the
  WKB contour, so the large-overtone quasinormal modes, an extra overdamped family, the complexified entanglement entropy
  and pairs of zeros of thermal one-point functions see the veil rather than the singularity.
- **Arithmetic.** None in the body: no Hecke operators, Maaß forms, primes or Gauss map. §6 cites Hartnoll–Yang and
  De Clerck–Hartnoll–Yang and calls a link to `L`-functions speculative. It also says the full 11d billiard is an
  octonionic modular domain in `ℍ⁹` (Damour–Henneaux–Nicolai, Feingold–Kleinschmidt–Nicolai).

## Equations

| Eqs. | Content | Record |
|---|---|---|
| (1.1)–(1.5) | the five headline implications | — |
| (2.1)–(2.3) | 11d uplift on `S⁷`; 4d Einstein–`SU(2)`–Λ action | — (`RH.YangMillsTheta` is `SU(2)` in two dimensions on a lattice) |
| (2.4)–(2.10) | black-brane ansatz `f, s, B, w_x, w_y`; temperature; holographic dictionary; nematic order | — |
| (2.11)–(2.13) | instantaneous Kasner exponents; `p_t = (β² − 1)/(β² + 3)`, `p_x`, `p_y` with `∑p = ∑p² = 1` | `RH.TurokRecent.kasner_not_free` (Kasner with `∑p = 1` is excluded by Turok's free boundary) |
| (2.14) | reduced Hamiltonian | — |
| (2.15)–(2.17) | **the billiard**: `H² = v²(π_u² + π_v²) + V`, walls `u = ±1`, `u² + v² = 1`, domain `−1 < u < 1`, `u² + v² > 1` | the kinetic term is Hartnoll–Yang's (`RH.SelbergHalf.lap 2`). The domain is the ideal triangle of `Γ(2)`, six copies of the table of `RH.BilliardBound`. The reflections in its walls, `z ↦ ±2 − z̄` and `z ↦ 1/z̄`, are elements of the table's group `W` (`RH.BilliardBound.ReflectionGroup`). So every odd automorphic wave vanishes on all three walls (`NOTES.md` stitch 9). |
| (2.18)–(2.20) | symmetric case; oscillatory mass inflation | — |
| (2.21)–(2.25) | ABJM dictionary; boundary sources; thermal correlators | — |
| (3.1)–(3.9) | shear perturbation; master equation; Schrödinger form; mixed boundary condition | — |
| (3.10)–(3.17) | optical distance; anti-Stokes lines; `ω_n = πn/𝒵_QNM` | `literature/papers/hartnoll2026hearsingularity.md` (Hartnoll–Zhiboedov's earlier paper, the same WKB) |
| (3.18)–(3.22) | the veil: a branch point of `h`; stationary transverse area | — |
| (3.23)–(3.28) | magnetic bounce, exact solution, veil positions `z_v^{(n)}`; electric bounce has none | — |
| (3.29)–(3.32) | complex magnetic RN-like singularity; `ω_{n0} = (π/𝒵)(n − ¼ + i log 3/(4π))`; correction with `Γ(1/6)`, `Γ(2/3)`, `Γ(5/6)` | — |
| (3.33)–(3.43) | thermal product formula; overdamped modes; complex-time singularities `t_{rsk}` | `hartnoll2026hearsingularity.md` (product formula, App. B there) |
| (4.1)–(4.13) | Ryu–Takayanagi strip, complexified; veil area law; entanglement folds | — |
| (5.1)–(5.26) | thermal one-point function (Grinberg–Maldacena); Schwarzschild exact `O(μ)` with `Γ(½ − iμ/3)²` and Hankel functions | — |
| (5.27)–(5.29) | Kasner near the singularity | `RH.TurokRecent.kasner_not_free` |
| (5.30)–(5.36) | ideal bounce (Rosen); the Kasner map in Khalatnikov–Lifshitz `u`, before `(−u, u(u + 1), u + 1)/(u² + u + 1)`, after `(u, u(u − 1), 1 − u)/(u² − u + 1)` | — (no Kasner or BKL map in the record's Lean; searched: Khalatnikov, Kasner map, BKL map, Gauss map, continued fraction) |
| (5.37)–(5.39) | contour integral; Laplace inversion; ratio of the first two zeros as a function of `u` | — |
| (A.1)–(A.11) | equations of motion; conservation laws; Smarr; Lifshitz solution, complex dimensions | — |
| (B.1)–(B.22) | Hamiltonian reduction; the canonical map to `(u, v, τ)`; three walls `V_x + V_y + V_w`; bounce kicks | — |
| (C.1), (D.1)–(D.8) | numerical check `π/(T𝒵_I) ≈ 661.5`; near-horizon Hankel matching | — |

## For the record

- The paper's billiard is the coarser, three-cusp table of `Γ(2)`, coming out of M-theory through `SU(2)` gauge fields.
  The waves of `RH.BilliardBound` are waves on it (`NOTES.md` stitch 9).
- Its §6 cites the same octonionic `ℍ⁹` rung that `RH.WallLattice` (`E₈ ⊕ U` in `E₁₀`) and `RH.FluxQuaternion` work on.
- Nothing in it bears on a hypothesis of a door.
