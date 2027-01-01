# The record

Every result of the project, by subject, with its Lean names. [The front page](../../README.md) is the short version.

**Reference**

| Page | What it holds |
|---|---|
| [Milestones](milestones.md) | the thirty-two major results in full, the minor ones by subject, and what is new here |
| [Where it stands](standing.md) | each headline theorem, whose proof it is, what rests on a published theorem, whose build is deferred, and what is open |
| [Every page of the site](pages.md) | each live page, with what it proves and what it does not |
| [The theorems](theorems.md) | tables of statement, Lean name and whose proof it is |
| [The picture](the-picture.md) | the mathematics in two pages: one quadratic, one rapidity, one inversion, one table, the balance |
| [The dictionary](dictionary.md) | number theory, gravity and gauge theory side by side, one row to an identity |
| [The claims](claims.md) | twenty claims, each kept apart from what is proved under it |
| [What is open](open.md) | every open statement, by its Lean name, and what is being proved now |

**By subject**

| Page | What it holds |
|---|---|
| [The step, its hole and its charge](the-step.md) | the one object: a lattice changed at a prime, its quadratic, its charge, its boost, the ladder of number systems |
| [Gravity and the waves](gravity.md) | from Einstein's equations to quantum waves near a singularity, black holes, the two statements of quantum gravity |
| [Gauge theory and the mass gap](gauge-theory.md) | where a gap is proved, what weak coupling needs, confinement, light against gluons |
| [Networks of curves, and Hecke waves](networks-and-waves.md) | the supersingular networks, Serre's law, one statement for both open targets, the Hurwitz quaternions |
| [Jacquet–Langlands on the network](jacquet-langlands.md) | the 167 network against the forms of level 167 at every prime, the Brandt step at every level, the forms new at `ℓ` as the modes of the edges, `W_ℓ` at every pair of primes |
| [Two, three, five and the silent primes](silent-primes.md) | the derivation chain's `2, 3, 5` as one Frobenius pair, the primes at ranks 8 and 24, the five levels with one node and no wave, Deuring's curve at each and its `24, 12, 6, 4, 2` turns, triality on the colour planes |
| [Meet the integers](integers.md) | the integers as a flow, the length where two pieces meet, `SU(3)` from one number at the prime 2, several waves as a sheet of plaquettes, Langlands at every rank |
| [The map between two geometries](the-map.md) | a flow whose closed loops are the primes, the map to it, the place of a lattice on each loop, a leg of the shtuka as one turn, the line of `ℤ` over all the loops and its returns, and what this connects |
| [Primes and the zeta function](primes-and-zeta.md) | what the proved Riemann hypotheses give, and the forms the statement takes here |
| [Elliptic curves, abc and the arithmetic theorems](arithmetic.md) | rank, congruent numbers, abc, Beal, isogenies, point counts |
| [Hodge classes, Frobenius and purity](hodge-and-frobenius.md) | divisors, complex multiplication, Tate's theorem in a model, purity from the Weil conjectures |
| [Lattices, codes and the shtuka's ranks](lattices-and-codes.md) | even unimodular lattices, their Hecke steps, the codes under them, ranks 16, 24 and 32 |
| [Positive geometry](positive-geometry.md) | the amplituhedron, the cosmohedron, the associahedron, the Grassmannian |
| [The Collatz map](collatz.md) | loops and escaping orbits |

## How to read an entry

- **Proved** means that `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. A hypothesis that a theorem takes is named where the
  theorem is stated. A name with no prefix is in the namespace of the entry's other names.
- **Computed** means a number from a script or a page. It is not a theorem.
- **A reading** says how words from physics match a statement. No theorem states a reading.

## How to add one

Each page is a list of entries under `##` headings, newest work beside the older work it extends. An entry has, in this order: what is proved, in a sentence
a mathematician outside the project can read, with every hypothesis; the Lean names; what is computed and not proved; what is open. When a later theorem
settles something an entry calls open, change the entry. The first table of the front page changes only when a headline result does.

All entries were compared with their Lean statements on 28 December 2026.
