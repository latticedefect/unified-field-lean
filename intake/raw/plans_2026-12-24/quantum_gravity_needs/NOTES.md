# quantum_gravity_needs: what has to be shown for a theorem of quantum gravity (2026-12-24)

Tom, 2026-12-24: "can you review the rh-lean we've changed now that RH is proven and we have a lot I want to prove quantum
gravity here what do I need to show unconditionally to do this".

A reading, not a build. No Lean was written, so nothing went into the tree and nothing is filed in `dag/backlog.tsv` or
`dag/STATE.md`.

## Files

| File | What it is |
|---|---|
| `NEEDS.md` | the answer: the state of the tree, the target, the statements to show (A classical gravity, B the billiard from Einstein's equations, C the whole metric), what the proved theorems give, the named hypotheses left in existing joins, where to start |
| `READ_KERR.md` | what the black-hole Lean states, quoted at `file:line`: the metric, field equations, dynamics, thermodynamics, the arithmetic join |
| `READ_BILLIARD.md` | what the billiard and cosmology Lean states: derived or defined, the waves, their `L`-functions, the classical side, beyond one point of space |
| `READ_THESIS.md` | what the thesis claims about gravity and what its Lean states; the numbers; what the thesis itself lists as missing; the Turok letter |

The three readings were made by agents reading signatures and definitions, not proofs. Each ends with its own "Not read"
list. `NEEDS.md` §7 lists what was not done.

## The finding in four lines

- Einstein's equations for a spacetime are not yet a Lean statement, and their pieces are on disk: Christoffel symbols, the
  Riemann tensor and curvature in dimension 2 (OpenAI's `OAI.SmoothLocal.Geometry`, used in `LadderGap.lean` for the
  half-plane), and the thesis's exact Sage Ricci tensor of Kerr, vanishing for `h = Cr`. The first version of `NEEDS.md`
  said they were absent after greps that left out `.lake`; its correction section lists what the full search found.
- Every gravity object is defined by the closed formula for its answer; the joins to arithmetic are identities of one
  quadratic for all real parameters.
- Proved with no hypothesis: infinitely many orthogonal odd Hecke waves on the table, on `Re s = ½`, with their
  `L`-functions. The table and the wave equation are definitions, and it is one point of space.
- No declaration states what a quantum theory of gravity is, so there is no target yet.

## Corrected elsewhere in the same commit

`intake/raw/plans_2026-12-21/billiard_bound/NOTES.md`, "What it needs": it said one wave is proved and that the `λ_p` are
not tied to the Fourier coefficients. Both were superseded by `HartnollAdelic` (`WaveCount.lean`, `WaveLOne.lean`).
