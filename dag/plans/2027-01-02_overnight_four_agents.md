# Overnight run: four agents, the physical idea first, the thesis as the material (2027-01-02, fourth version)

Status: **running since 03:45 on 2 January 2027** (log in section 7). Tom, 2 January: many new joins, in all four areas; "stay on it for a little bit but if stuck note it and move on"; merge and note duplicates; "it's important though we have the physical idea of what going on";
"a lot of stuff ported from the thesis which isn't complete or developed and wired in", "or checked".

## RULE 1, above everything else in this plan

**Search the whole tree before writing anything, and before calling anything missing.** Tom, 2 January: "but make sure", "#1rules".

- By the mathematics and not by the name: the formula, the object, the number, and what it is called on the other side. It will be here under another name.
- With `lean_tree_search` (`files: "all"`) and `lean_local_search`, and `sh scripts/search_tree.sh` with single words. A whole sentence finds nothing, and an empty result for a sentence means nothing.
- Over everything on disk: `Vendor/`, `Theorems/`, `Definitions/`, `Solutions/`, `Ports/`, `intake/`, `.lake/ym_gap`, `.lake/alpoge_dl`, `.lake/flt_fetch`, the notes, the plans, the Sage.
- Then the hits are opened and read. A list of hits is not a search.
- **The proof that it was done:** before any Lean, each agent sends a table: what it searched for, what it found (`file:line`, name, statement), and how each thing will be used by name. The main session answers it first. This holds for every new item, not only the first.
- The word "missing" or "open" is not written without the searches that found nothing beside it.

## 1. The physical idea every agent starts from

*Confirmed by Tom on 2 January 2027 ("It's right"). It is a hypothesis about nature and not a theorem, and every agent starts from it.*

1. Space is made of rotating holes, glued plane by plane. They fit as self-dual lattices only in 8, 16, 24, … dimensions. The four we see are the shadow of `E₈` with a direction of time.
2. Each prime is one of those holes, its horizons in the ratio `p`. Frobenius is the step out, and the step back is gravity. Light shears the lattice; gravity compresses it.
3. Light is the one wave that closes, the same everywhere. The electron is not a thing on the lattice: it is a wave that misses closing by one cell, 428 against 429. Its mass is that miss.
4. The eight of `E₈` are three colours and time, each with a plus and a minus.
5. The smallest action is a flip, `h/π`. The fabric is flips and their rate. An antiparticle is the same wave backward in time.
6. Near a singularity the states of space are the Hecke waves. That is where the physics and the number theory are one thing.

## 2. Where the thesis ports stand

Counted by a script from the source, so a few either way.

| | |
|---|---|
| The chapter folders in `Vendor` (4 to 12, 14, and `ThesisDirac`) | 3,591 theorems, no `sorry` |
| of those, statements about numbers alone (`14 = 15 − 1`), with no object in them | about 500, most in chapters 4, 6, 7 and 8 |
| Tom's own framework, `intake/raw/thesis_lean_framework` | 2,608 theorems: 1,044 end in `sage` or `sorry`, 347 more rest on `native_decide`, 19 say only `True` |
| Lines of the chapter lists marked `[out]`, "a reading, so no Lean" | about 400. **This is where the physical idea was left behind** |
| Used by nothing outside the thesis | chapter 11, quantum mechanics |
| Used by one folder outside it | chapter 7, the masses, and parts of 5 and 9 |

A theorem about numbers alone is true and says nothing of the physics. That is the main thing not developed.

## 3. First pass: one pattern each, through the whole tree

Tom: "there is also a lot of patterns we have, the balance, things relativistic equations =, frobenius summing and multiplying, that could be low hanging fruit". So the night starts here, and the thesis comes second.

Each agent takes one pattern, finds every place that has it, the thesis ports included, and proves that two places are the same case of it. The counts are of names in the source, so they say where to start and not how many joins there are.

| | pattern | where it is now | what is not done |
|---|---|---|---|
| 1 | **The balance**: what goes in comes out, and the total is zero. Product formula, Arakelov degree, Gauss's law, charge, momentum, light in a cell | 51 folders | the number theory balances are on one object (`closing_steps`); the conserved quantities of the physics are not on it |
| 2 | **Relativistic equations that are one equation**: `E² = p² + m²`, a boost, a speed, a time dilation | 117 folders | only 21 of them also have the next pattern, though a prime's step is a boost |
| 3 | **Frobenius adds and multiplies**: `α + β = λ`, `αβ = q` | 60 folders | the one quadratic is defined separately in at least five places: `kerrDelta`, `Del`, `horizon`, `heckeQ`, `frobPoly`. Each pair needs its one-line join if it has none |
| 4 | **The inversion**: `x ↦ q/x`, doing it twice gives nothing, or a sign on a spinor | 69 folders | the swap of horizons, `s ↦ 1 − s`, time backward and Fricke, each pair checked |

Pattern 4 is my choice, from the big picture's four hubs; the first three are Tom's. Two places that only have the same shape are not joined: the join has to carry the object of one to the object of the other.
An agent goes on to its thesis chapters when its pattern stops giving joins.

## 4. Second pass: the thesis, by part of the picture (Opus)

| | its part of the picture | thesis | the rest of the tree it joins to |
|---|---|---|---|
| 1 | Space and gravity (1, 2) | 4, 12, 14 | holes, Einstein, Root I and II, the shadow |
| 2 | Light and the forces (2, 5) | 5, 9, 10 | the networks, Hecke operators, the lattice gauge theory |
| 3 | Matter (3, 4) | 6, 7, 8 | `E₈`, codes, the electron's ring, triality |
| 4 | Quantum and primes (5, 6) | 11, and the derivation chain on measurement | the waves, `ζ`, curves and ranks, the gas of primes |

New Lean goes to one folder each, `Vendor/Whole/Jan02/Night{Space, Light, Matter, Quantum}/`.

**For each section of its chapters, an agent:**

1. **Says the physical idea** in two plain sentences, from Tom's text and not from the Lean.
2. **Checks the port against it.** Does the Lean say what the section says, about the real object, or only about its numbers? Is it proved?
3. **Develops it.** A number gets its object: the theorem is that the object has that number. A line marked `[out]` is read again, and whatever exact statement is in it gets proved. What is only a reading stays marked as one.
4. **Wires it.** Searches the whole tree for the same object under another name, and proves the join using both by name.
5. **Stuck after two honest tries:** notes where it stopped, and goes on.

A join that only renames something does not count, and two things with the same number are not joined by that. If Tom's statement is wrong, the agent writes the corrected one beside it and says so.

## 5. What the plans already hold, given to the agents

Tom: "we also have stuff in plans as well". The folder has 118 files. The exact statements still open in them are work that is already thought out, so each agent takes its own after its pattern and alongside its chapters.
**Marks in the plans lag behind the Lean.** An item is searched in the tree first; some will be done already, and then the agent marks it and goes on.

| | from the plans | where |
|---|---|---|
| 1. Space | Kerr at `a = M` exactly; Newton's `1/r` as the only radial harmonic; Kerr's marginal stability at every spin; the crystal's own counts (4 + 4 + 4, Mackay's shells, no shell of 137 or 144); only three dimensions close the square; the FCC defect threshold; chapter 12's open lines | derivation chain D, G; nuggets 11, 15, 20; ch. 12 |
| 2. Light | the lattice's `dF = 0` and its divergence theorem; the plaquette as `½a⁴F²`; `su(3)`'s structure constants; the Y-junction at 120°; the pentagon chain at `σ = ½`; the travelling photon in space; Bowen and Lanford's product for the network; the rest of the Dirac triple | chain B, C, F24; nugget 13; ch. 5 priorities 4, 5 |
| 3. Matter | Koide's 2/3 and the colour diagonal as one theorem on one crystal; the spinor's hop on five points is minus `T₂` on the golden plane, so `n` hops give `φⁿ`; Jarlskog: two families give none, three do; the golden identities stated exactly; `su(3)` on the equal-spin cell; why the rows of chapter 6 are characters of `ℤ/12`; `ℚ(α)` has no proper subfield | chain C14, E, G30; chain reading, "next" 3; ch. 6 priority 3; nuggets 10, 18 |
| 4. Quantum and primes | Tsirelson's bound is Ramanujan at 2; the Bell pair and the snapped state; no signalling in general; no `XP − PX = c` in finite dimension; the crystal's lattice sum has no zero right of ½; the warm gas of the ideals, and the class number formula as a product over characters; the golden abelian surface; the centre's leading coefficient as a determinant | chain A2 to A6, F; gas list 4 to 6; ch. 5 priority 3; OpenAI list 14 |

**Duplicates are already listed**: `2026-12-30_tree_stitch.md` has 84 theorems proved in two or more folders, 34 of them already checked to be the same. Each agent takes those in its area.

Read for this: the lists of the derivation chain, `fresh_start`, chapters 5 and 6, the audit, the stitch plan, the OpenAI and CASCADE lists, and the to-do files of 1 and 2 January. **Not read:** most of the October and November plans, by title the route to RH,
which is closed; and the hints register, of which I read only the headings.
The chain's own list marks some of its claims as wrong or as fits to measurement. Those stay marked so.

## 6. Running it

- One Lean build at a time; the four take turns. The main session checks each statement and its axioms, writes the records, and commits each piece locally. No push.
- Duplicates are merged where nothing else imports the file, and noted where something does.
- No agent uses git, deletes anything, or edits a file that another session has open.
- Nothing new from 88% of the week's usage; stop at 92%. The Mac has to be on power.

**In the morning,** for each section read: the idea, whether the port was right, what was proved, what it is joined to, where it stopped.

## 7. The log

| time | who | what | result |
|---|---|---|---|
| 03:42 | main | power | on battery at 47%; adapter (70 W) attached at 03:42:49 |
| 03:45 | main | start | usage 82% of the week; no Lean process on the Mac; five other sessions open (twins, k-tuples, gravity simulation, two bodies, MCP), their uncommitted files left alone |
| 03:50 | main | four agents launched (Opus): Space, Light, Matter, Quantum | each searching its pattern; no Lean until its found-table is answered |
