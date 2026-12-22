# The M-theory vacuum read through the record: the billiard ladder and the de Sitter–Ramanujan dictionary

Tom, 2026-12-22: "can you give me a paragraph on how the paper the m-theory connects with my math and physics", "put in
more highlevel and other cited work and the so what", "give something very deep and insightful ... that only the math
would give you", "have you written that up". This file is that write-up. It is a reading of
`Vendor/Whole/Dec21/FrontierDeSitter/` and its neighbours at `main` @ `1f1e8df00`; every Lean name below was checked
against its statement on 2026-12-22. The paper is De Luca, Silverstein, Torroba, *A Frontier de Sitter model in M theory*
(arXiv:2612.30255); its equations are accounted for in `READING.md`, its Lean in `NOTES.md`.

## 1. The picture

Near a spacelike singularity, Einstein's equations decouple point by point, and the logarithms of the scale factors move
like a ball in a hyperbolic billiard (Belinski–Khalatnikov–Lifshitz; Damour–Henneaux–Nicolai, *Cosmological billiards*,
hep-th/0212256). The walls of the billiard are the simple roots of a hyperbolic Kac–Moody algebra. Feingold–Kleinschmidt–
Nicolai (arXiv:0805.3018) identify the even Weyl groups with modular groups `PSL₂` over the integers of the four normed
division algebras:

| algebra | integers | billiard |
|---|---|---|
| `ℝ` | `ℤ` | 4D gravity, `ℍ²` |
| `ℂ` | Eisenstein and Gaussian integers | 5D gravity, `ℍ³` |
| `ℍ` | Hurwitz quaternions, icosians | 7D gravity (`A₄⁺⁺`, icosians), `ℍ⁵` |
| `𝕆` | octavians | 11D supergravity, `E₁₀`, `ℍ⁹` |

Hartnoll–Yang (*The Conformal Primon Gas at the End of Time*, arXiv:2502.02661) quantized the bottom rung: the
Wheeler–DeWitt wave on `PSL₂(ℤ)\ℍ²` is a Maass form, and its Hecke eigenvalues at the primes enter as the chemical
potentials of a primon gas. De Clerck–Hartnoll–Yang (arXiv:2507.08788) did 5D on the Bianchi groups and named the
quaternionic rung as the next step, with non-commutative factorization as the obstacle.

The record climbs the same ladder from the arithmetic side (`RH.SelbergHalf.ladder_axes`: spin axes `½, 1, 2, 4` on
`ℍ₂, ℍ₃, ℍ₅, ℍ₉`): the bottom rung's billiard and its Hecke waves (`RH.BilliardBound.exists_hecke_wave`); Frobenius = Hecke
on Brandt matrices at the quaternion rung; `E₈`, the glued genus and the octavians at the octonionic rung; and, since
2026-12-22, the Hecke operator of the `ℍ⁵` rung (`RH.QuaternionRung.hurwitz_hecke`, `plans_2026-12-22/quaternion_rung/`).

## 2. Where the paper attaches

- **The top rung.** In the ten logarithmic scale factors each energy term of the paper's eq. 4.15 is a wall of the `E₁₀`
  billiard (`RH.WallLattice.energies_are_walls`). Curvature and the four fluxes have norm 2 (`wall_gram`); the walls form
  `E₈ ⊕ U` with the record's `cartanE8` (`split_gram`, `split_span`); the fluxes are roots of that `E₈` (`fluxes_in_E8`) and
  weight-4 Reed–Muller words (`flux_words`); curvature plus sourced flux is a null root and the five-branes' tension is
  half of it (`null_root`). Real roots as fluxes and null roots as branes is the dictionary of Brown–Ganor–Helfgott
  (hep-th/0401053; read in abstract only); here it is computed for one vacuum.
- **Why the first balance is extremal.** Two walls that pair to `−2` give a parabolic product of reflections
  (`RH.WallLattice.balance_parabolic`), and a parabolic element's hole is extremal (`RH.ModularHole`).
- **One rung down.** The eight fluxes the orbifold keeps are the Hurwitz units `½(1 ± i ± j ± k)`, the record's `j = 0`
  corners, and the three shears are `i, j, k`, the `j = 1728` corners (`RH.FluxQuaternion.flux_units`, `shear_units`).
  Exchanging the members of each corner pair is quaternion conjugation (`swap_star`), which is `q ↦ q²` modulo `1 + i`
  (`swap_frobenius`). The vacuum's four fluxes are one `ℤ₃` charge sector, picked by the curvature wall
  (`RH.FluxQuantumNumbers.curvature_selects`).
- **Every prime.** Conjugation on a quaternion order with integral traces and norms is Frobenius on any residue field of
  characteristic `p` whose kernel has traces in `pℤ` (`RH.RamifiedFrobenius.star_frobenius`), and every prime has a
  maximal order with such a residue map onto `𝔽_{p²}` (Hurwitz at 2, `Λ₁` at `p ≡ 3 mod 4`, Pizer's order at
  `p ≡ 1 mod 4`; `RH.PizerOrder.frobenius_every_prime`). At 167 it is the `z ↦ z¹⁶⁷` that permutes the fifteen
  supersingular `j`-invariants (`frob167_frobenius`). Boyle–Turok's sheet swap (arXiv:2109.06204; `a ↦ −a`) is the exchange
  of a Frobenius pair `m ↔ 1/m` (`RH.SheetSwap`), and conjugation is the exchange of the two roots of `X² − tr X + N`.
- **The bottom rung.** The paper's radial potential is `xⁿ(A − Bx + Cx²)`, `n = 6`, and the paper's minimum is certified
  in Lean (`RH.ReferenceWell.exists_deSitter_minimum`, lengths within 1% of eq. 4.25, `6.96·10⁻³⁵ < V < 7.04·10⁻³⁵`), with
  the Casimir constant `1/ζ(6)` (`casimir_zeta`).

## 3. The dictionary: the sign of the cosmological constant is the Ramanujan bound

Read `xⁿ(A − Bx + Cx²)` as `xⁿ` times a Hecke quadratic with eigenvalue `λ = B` and norm `q = AC`.

- **At a well, the sign of the vacuum energy is the regime of the Hecke hole** (`RH.DeSitterWell.vacuum_regime`): positive
  when `λ² < 4q` (no real horizon: the eigenvalue is tempered, its two roots complex of equal modulus), zero when
  `λ² = 4q` (extremal: the edge of the Ramanujan bound), negative when `λ² > 4q` (two real horizons: the bound broken).
- **The same in Selberg's coordinate** (`RH.HartnollTurokVacuum.vacuum_selberg`): with `s(1 − s) = AC/B²`, a well has
  positive energy exactly when `s = ½ + iε`, `ε ≠ 0`; zero energy exactly at `s(1 − s) = ¼`; negative exactly when `s` is
  real and off `½`. De Sitter is the critical line; flat space is its centre; anti-de Sitter is off it.
- **A well of positive energy needs the edge to be close** (`window_selberg`, `window_weight`, `deSitter_angle`):
  `¼ < AC/B² < ¼ + 1/(4n(n + 2))`, i.e. `0 < ε² < 1/(4n(n + 2))`, i.e. Satake angle `sin θ < 1/(n + 1)` with
  `B = 2√(AC) cos θ`. At `n = 6` this is the paper's window `¼ < AC/B² < 49/192`, `sin θ < 1/7` (`paper_angle`).
- **The photon is anti-de Sitter** (`photon_antiDeSitter`): the trivial eigenvalue `q + 1`, `q > 1`, has a well of negative
  energy for every `n`. In a Brandt matrix it is the one eigenvalue outside `[−2√p, 2√p]`; that all the others lie inside
  is Eichler's and Deligne's theorem (in the record with twenty FLT-tree statements as hypotheses,
  `RH.FLTRamanujan.Levels.ramanujan_every_level`).
- **Hasse's theorem is a no-anti-de-Sitter theorem** (`curve_energy_nonneg`): for every elliptic curve over a finite field
  with `q` elements and trace `a`, `xⁿ(1 − ax + qx²)` is nonnegative at every `x > 0`. The curves with a well of positive
  energy are those with `a > 0`, `a² < 4q`, `n(n + 2)(4q − a²) < a²` (`curve_deSitter_iff`). At `n = 6`, `(q, a) = (43, 13)`
  has one and `(31, 11)` has no well (`window_at_43`); by the quick test (`scratch/check_wells.py`) 43 is the first prime
  with a trace in the window, then 73 (`a = 17`) and 101 (`a = 20`).
- **Where the paper's vacuum sits.** At the paper's printed point, with the shears set to zero, `AC/B² = 0.25108` and
  `sin θ = 0.0655`, a Satake angle of about 3.8° from the edge (quick test `scratch/check_wells.py`, output
  `check_wells.out`; not a receipt, and not at the full eleven-field minimum).

## 4. So what

1. **A worked instance of the billiard–arithmetic dictionary.** Damour–Henneaux–Nicolai's `E₁₀` proposal and
   Feingold–Kleinschmidt–Nicolai's modular groups say that gravity near a singularity is arithmetic of the division
   algebras. Here one genuine flux vacuum of M-theory has its ingredients as `E₈` roots, Hurwitz units and a Frobenius
   involution, in the same Lean objects the record's number theory uses.
2. **The arithmetic explains the paper.** The exactly extremal first balance is a parabolic Weyl element; the vacuum's flux
   sector is selected by its curvature wall; a positive cosmological constant at a well is a tempered Hecke eigenvalue, and
   a small one is a small Satake angle.
3. **It names the next object.** What would turn the dictionary into physics is the quantum billiard with Hecke operators
   on the relevant rung: the Wheeler–DeWitt wave as a Hecke eigenform, whose eigenvalues would be `L`-function data of the
   universe's wave function. That is Hartnoll–Yang's programme one rung up. The `ℍ⁵` Hecke operator
   (`RH.QuaternionRung.hurwitz_hecke`) is its first step; the `E₁₀` rung is the end of that road.

## 5. What is not proved

- The dictionary of §3 is coefficient by coefficient on one quadratic (`λ = B`, `q = AC`). The paper has no primes and no
  curves; nothing maps the compactification to a Hecke eigenform.
- The vacuum's existence is conditional in the paper itself (its §5 and Appendix C, read, not checked).
  `exists_deSitter_minimum` covers the reference potential only.
- Nothing identifies the internal volume with the scale factor of the record's spacetime files.
- That the walls of the full theory generate `E₁₀` is taken from the literature, not proved.
- At 167 the join is one field and one automorphism. Deuring's identification of the fifteen cells with the ideal classes,
  with Atkin–Lehner acting as `frob167`, is the open input of `RH.Thesis.Bridge167`.
- The Frobenius theorems of §2 are number theory that holds without M-theory.

## 6. Sources and how they were read

| source | read |
|---|---|
| De Luca–Silverstein–Torroba, arXiv:2612.30255 | in full, every numbered equation (`READING.md`) |
| Hartnoll–Yang, arXiv:2502.02661 | in full (`plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md`) |
| De Clerck–Hartnoll–Yang, arXiv:2507.08788 | in full (`literature/papers/declerck2025wdwbianchi.md`) |
| Feingold–Kleinschmidt–Nicolai, arXiv:0805.3018 | arXiv HTML v2 to §6.2, by a fetch agent (`plans_2026-12-22/quaternion_rung/NOTES.md`) |
| Boyle–Turok, arXiv:2109.06204 | eqs. 3, 4, 6 (`RH.SheetSwap`) |
| Damour–Henneaux, hep-th/0012172; Damour–Henneaux–Nicolai, hep-th/0212256 | cited from the record's thesis chapter and §6 of `NOTES.md`; not reread here |
| Brown–Ganor–Helfgott, hep-th/0401053; Brown–Ganguli–Ganor–Helfgott, hep-th/0409037 | abstracts only |
| Belinski–Khalatnikov–Lifshitz; Eichler; Deligne; Deuring; Pizer | standard results, cited for the statements above |
