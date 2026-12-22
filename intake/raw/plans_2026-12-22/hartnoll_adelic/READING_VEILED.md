# Hartnoll–Zhiboedov, *A veiled BKL singularity and its holographic probes* (arXiv:2611.41791v1), against the record

Read for the same request as `READING_ADELIC.md` (Tom, 2026-12-22). 30 Nov 2026, CC BY 4.0.

**How read.**
- The whole paper, read by me from the PDF's text (`pdftotext`, 57 pages): §§1–6 and Appendices A–D. Not read: the
  figures (images) and the reference list.
- The equation list in the table was first printed by a fetch agent from arXiv's HTML. I checked each row against the PDF
  text on reading; the one correction is in the (2.15)–(2.17) row.
- The PDF is not kept in the repository. Lean names were read off the tree on 2026-12-22.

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
| (2.11)–(2.13) | instantaneous Kasner exponents; `p_t = (β² − 1)/(β² + 3)`, `p_x`, `p_y` with `∑p = ∑p² = 1` | **`RH.BilliardBound.hz_exponents`**: eq. 2.13 is `kasner ((1 + β)/(1 − β))`, on the Kasner circle (`kasner_sum`, `kasner_sum_sq`); `RH.TurokRecent.kasner_not_free` (Kasner with `∑p = 1` is excluded by Turok's free boundary) |
| (2.14) | reduced Hamiltonian | — |
| (2.15)–(2.17) | **the billiard**: `H² = v²(π_u² + π_v²) + V`, walls `u = ±1`, `u² + v² = 1`, domain `−1 < u < 1`, `u² + v² > 1` | the kinetic term is Hartnoll–Yang's (`RH.SelbergHalf.lap 2`). The paper calls the domain half a fundamental domain of `Γ(2)`, an ideal triangle with three cusps, Misner's mixmaster domain. Its area is `π`, six copies of the table of `RH.BilliardBound` (area `π/6`). The reflections in its walls, `z ↦ ±2 − z̄` and `z ↦ 1/z̄`, are elements of the table's group `W` (`RH.BilliardBound.ReflectionGroup`). So every odd automorphic wave vanishes on all three walls: **`RH.BilliardBound.hz_walls`**, and the Hecke wave there, **`hecke_wave_hz`**. |
| (2.18)–(2.20) | symmetric case; oscillatory mass inflation | — |
| (2.21)–(2.25) | ABJM dictionary; boundary sources; thermal correlators | — |
| (3.1)–(3.9) | shear perturbation; master equation; Schrödinger form; mixed boundary condition | — |
| (3.10)–(3.17) | optical distance; anti-Stokes lines; `ω_n = πn/𝒵_QNM` | `literature/papers/hartnoll2026hearsingularity.md` (Hartnoll–Zhiboedov's earlier paper, the same WKB) |
| (3.18)–(3.22) | the veil: a branch point of `h`; stationary transverse area | — |
| (3.23)–(3.28) | magnetic bounce, exact solution, veil positions `z_v^{(n)}`; electric bounce has none | — |
| (3.29)–(3.32) | complex magnetic RN-like singularity; `ω_{n0} = (π/𝒵)(n − ¼ + i log 3/(4π))`; correction with `Γ(1/6)`, `Γ(2/3)`, `Γ(5/6)` | — |
| (3.33)–(3.43) | thermal product formula; overdamped modes; complex-time singularities `t_{rsk}` | `hartnoll2026hearsingularity.md` (product formula, App. B there) |
| (4.1)–(4.13) | Ryu–Takayanagi strip, complexified; veil area law; entanglement folds | — |
| (5.1)–(5.2) | thermal one-point function (Grinberg–Maldacena); the coupling `αφW²` | — |
| (5.3) | `Δ = 3/2 − iμ`, `−μ² = m² + 9/4` | the line is the spin axis of `ℍ⁴`: with `m² = Δ(Δ − 3)`, `RH.SelbergHalf.lap 4 Δ = Δ(3 − Δ) = 9/4 + μ²`, and for real `lap`, `μ` real iff `Re Δ = spinAxis 4 = 3/2` (`RH.SelbergHalf.selberg_iff` at `D = 4`): **`RH.BilliardBound.hz_dimension`, `hz_principal_series`**. §6 calls this the principal series of `SO(3, 2)`. |
| (5.4)–(5.26) | the one-point function; Schwarzschild exact `O(μ)` with `Γ(½ − iμ/3)²` and Hankel functions | — |
| (5.27)–(5.29) | Kasner near the singularity | `RH.TurokRecent.kasner_not_free` |
| (5.30)–(5.36) | ideal bounce (Rosen); the Kasner map in Khalatnikov–Lifshitz `u`, before `(−u, u(u + 1), u + 1)/(u² + u + 1)`, after `(u, u(u − 1), 1 − u)/(u² − u + 1)` | **`RH.BilliardBound.hz_bounce`**: before is `kasner u`, after is `kasner (u − 1)`, each permuted; `kasner_cubic`: the exponents are the roots of `X³ − X² + 256/j(−u)`, Legendre's `j`. Before this there was no Kasner or BKL map in the record's Lean (searched: Khalatnikov, Kasner map, BKL map, Gauss map, continued fraction) |
| (5.37)–(5.39) | contour integral; Laplace inversion; ratio of the first two zeros as a function of `u` | — |
| (A.1)–(A.11) | equations of motion; conservation laws; Smarr; Lifshitz solution, complex dimensions | — |
| (B.1)–(B.22) | Hamiltonian reduction; the canonical map to `(u, v, τ)`; three walls `V_x + V_y + V_w`; bounce kicks | — |
| (C.1), (D.1)–(D.8) | numerical check `π/(T𝒵_I) ≈ 661.5`; near-horizon Hankel matching | — |

## Read in full: what the first pass did not have

- **§2.3, footnote 2.** A magnetic bounce inverts the Kasner exponent, `β_out = 1/β_in`; in Khalatnikov–Lifshitz's
  parameter, `q_in/q_out = ((u + 1)/(u − 1))²`. The walls of (2.17) come from subdominant walls of eleven-dimensional
  supergravity, whose full billiard is the octonionic domain in `ℍ⁹`.
- **§2.4.** Symmetric interiors (`B = 0`, `w_x = w_y`) do not bounce: they oscillate between `p_t = −1/3` (Schwarzschild) and
  `p_t = 1` (an inner-horizon regime). There is no inner horizon (App. A, from the conservation law (A.7)); this is mass
  inflation.
- **§3.3–3.6.** Only the first magnetic veil is on the physical sheet; the later ones (Table 1) are not. Electric bounces give no
  veil in this Kasner frame. The overdamped modes' spacing `π/𝒵_I` with `𝒵_I = −2 Im 𝒵_cut` is posited (3.34) and checked
  numerically (App. C: `≈ 661.5 T`), not derived.
- **§5.3–5.4.** The double zero of `W²` at each bounce forces at least two zeros of the one-point function in `μ`. By (5.38)
  `μ` is a clock conjugate to proper time to the singularity. The ratio of the first two zeros fixes `u` (Fig. 11), and
  the paper recovers `u` for four bounces of its numerical interior.
- **§6.** The authors' own caveat: the one-point computation keeps one higher-derivative term and is not controlled in ABJM.
  The `L`-function remark is theirs and labelled speculative.

## For the record

- The paper's billiard is the coarser, three-cusp table of `Γ(2)`, coming out of M-theory through `SU(2)` gauge fields.
  The waves of `RH.BilliardBound` are waves on it (`hecke_wave_hz`), and its Kasner epochs are read by Legendre's `j`
  (`kasner_cubic`; `NOTES.md` stitches 9, 11, 12).
- Its §6 cites the same octonionic `ℍ⁹` rung that `RH.WallLattice` (`E₈ ⊕ U` in `E₁₀`) and `RH.FluxQuaternion` work on.
- Nothing in it bears on a hypothesis of a door.
