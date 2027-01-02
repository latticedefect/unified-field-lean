# What the night of 2 January is worth, piece by piece

Tom, 2 January: "write it all up then see if it's impactful and explain what is going on".

82 pieces: joins 1024 to 1106, not 1025. All are built, with standard axioms, and committed locally. Nothing is pushed.

## The short answer

**Nothing of the night moves an open target.**
- Only two things are open on the targets, both of Yang–Mills: the gap at weak coupling, and its transport along OpenAI's family. No piece touches either.
- RH, GRH, the rank part of Birch and Swinnerton-Dyer, and Root II were proved before the night. Nothing of the night is used by their proofs.

**Until this morning, none of it was used by anything else in the tree.** Twelve pieces now enter the one theory statement `RH.OneTheory.theory` (listed below). The rest are leaves.

**Most of it is classical mathematics, proved again in Lean on the tree's own objects.**
- That has real but modest value. It makes the tree's objects usable, it checks the thesis, and it turned up several errors in the thesis.
- It is not new mathematics. Where it felt new, it was usually a classical theorem under the tree's names.
- The split primes were worse: the tree already had Chebotarev with error in a stronger form (Alpöge's `ChebotarevBound`), and the night did not find it.

## By kind

### 1. Classical theorems, proved here on the tree's objects (most of the night)

| What | Classical name | Joins |
|---|---|---|
| Born's rule from additive chances | Busch's theorem | 1076 |
| a mirror of square `−1` needs pairs | Kramers | 1033, 1039, 1060, 1063 |
| warm halves of one pure state | the thermofield double | 1085 |
| Bell for the warm golden pair; no signalling | CHSH, no-signalling | 1061, 1086 |
| chance as a current on a network, with light in the links | continuity equation, Peierls phase | 1037, 1088, 1096 |
| determinant as a product over prime walks; fermions and bosons | Bowen–Lanford, Ihara | 1042, 1054, 1066, 1074 |
| prime number theorem of the network | the prime geodesic theorem for regular graphs | 1084 |
| pole of the walk product counts spanning trees | Hashimoto, Northshield: the complexity in the Ihara zeta | 1079, 1083 |
| a defect holds a wave only above a strength; a walk comes home in 2D, not in 3D | Koster–Slater, Pólya, Kesten | 1081, 1099–1101 |
| quarks close when `N` divides `a − b` | `N`-ality | 1102 |
| the colour stabiliser of `e₇` is `su(3)` and acts on the hole | classical | 1047, 1094 |
| Jarlskog for three families | classical | 1029 |
| class number formula of `ℚ(ζ_p)`; the Dedekind gas | classical | 1077, 1078 |
| a Galois field splits a prime all or nothing | classical | 1098 |
| primes splitting completely, with square-root error | **a special case of Alpöge's effective Chebotarev, already named in the tree** | 1105, 1106 |
| marginal orbits of Kerr; light bends twice as much | classical GR | 1040, 1057 |
| Hecke's step and covers as Lorentz boosts | `SL₂(ℝ) ≅ SO(2,1)`, read on the tree's objects | 1034, 1095 |
| the rank mirror of a curve | Kramers together with `w = (−1)^rank` (both were already in the tree); new only as one statement | 1104 |

### 2. Readings on the tree's objects, true but thin

- *Hasse's bound is causality* (1026): `4q − a² ≥ 0`, read as an interval.
- *Flips missing are points* (1065, 1093): `#E = q + 1 − a`, read as an energy.
- *The zeros can never be warm* (1085): the spectrum is symmetric, so `Σ e^{−βγ}` diverges.
- *The speed of a curve* (1073): `a/(2√p)`.
- *The golden shadow is a stretch along one axis* (1090): a 3 by 3 Gram matrix.
- *Twelve is the one square Fibonacci number* (1071).
- *Crystal layers and balls* (1069, 1070).

These are correct and well labelled. Each is one or two lines of algebra once read.

### 3. Corrections to the thesis: the most useful output

- **§4.3.3c.**
  - The icosahedron sits at `3φ²` and `7φ²`, not at `7 + 8φ` and `11 + 16φ`.
  - Six of its vertices lie between the shells, not beyond Shell 2.
  - What stands, and more strongly: only the cuboctahedron spans both shells, at any size (1090).
- **§5.3.6c.** The table and its sentence disagree on which share is the mass.
- **Chapter 7.** Koide's 2/3 and the diagonal's 2/3 are not one projection (1030).
- **Chapter 8.** The octonions single out no direction of time (1051).
- **Chapter 11.** KO-dimension 6 is false for the step (1033, 1060).
- **The chain.** No ball of the crystal holds 137 or 144 places (1070). The fourth shell is 92, not 89 (1069).

### 4. Repairs that help the tree

- `RankMirror` and `ElectronWave` built after memory stops.
  - The way `RankMirror` was fixed, as a Lean `module` on OpenAI's theorems, may help other heavy files.
- Effective Chebotarev is now filed under its own names, so a search finds it.
- One import line would take most of the Fermat port out of 208 files. Tested, not made: `dag/plans/2027-01-02_lighter_imports.md`.

## The twelve lines now in the one theory statement

In `RH.OneTheory.theory`:

- **Numbers**
  - the rank mirror (1104)
  - split primes (1105)
  - the network's prime number theorem (1084)
  - the network's class number formula (1083)
- **Bridges**
  - Hasse is causality (1026)
  - Hecke's step is a boost (1034)
  - a cover is a boost, and its rapidity is its clock (1095)
  - flips missing are points (1093)
  - only light misses none (1065)
  - the zeros are never warm (1085)
  - only constants commute with the step (1089)

By the measure above, these are the best of the night as bridges. None is deep.

## What is going on

The night was set up to join parts of the tree. Four agents each found "an exact statement with an object in the tree that nobody has proved".

That rule selects for *statements that are easy to prove*. On a tree this large, most of those are classical theorems that had not yet been stated on its objects. The gate asked whether a theorem was already in the tree under another name. It did not ask whether the theorem is known mathematics, or whether it helps an open target. So the night produced many correct, labelled, classical pieces, and no progress on the Yang–Mills gap.

## What would be impactful

Work aimed at the two open items:

- **The gap at weak coupling** (`SmallBox N β` at large `β`). In the tree's terms, `NoZeros` past the proved range, or `RunBound`.
- **Its transport along OpenAI's family.**

A night on these would read `dag/YM_MAP.md` and ym_gap first, and take its items from there, not from the thesis lists.
