# The Cambrian explosion of mathematics: storyboard of the animated cut

Written by `scripts/explainer/storyboard.py` from the section modules `scripts/explainer/sec/<id>.py` and this heading file; edit those,
not this one. Each section gives its idea, the words spoken, and what every claim rests on: a theorem of the tree (with its file),
classical mathematics, a claim not yet reviewed, an open question, or a schematic drawing.

Tom, 2026-12-26: "space it out and start math cambrian explosion then list them, assume they are all true, we use them and should show,
and then how are they proved, how are they connected"; "no so what or why or really a thread, no animation or cool looking topology";
"you shouldn't be narrating arithmetic"; "you shouldn't be focusing this by explaining the Lean"; on the first animated cut: "its a good
start but could be improved a lot", "you should work in the penrose process its pretty good, myers perry", "26 is leech? vs 24 we have the
32?", "don't we have naviar stores with the penrose light cones focus and respeating", "its not clear you haven't woven and explained how
things works clearly despite the lean proof giving you tremendous geometric insight"; on the reworked cut: "what about pointclaire and ricci flow its everwhhere in our stuff",
"its also in the penrose light cone", "also the eurler product is everywhere", "you should put the poinclarie in and how we use it",
"what about the myers perry stuff?", "its getting better the video but it could be refined", "can you use siri", "yeah siri is way better",
"you missed the poinclair in the intro what the hell"; on the two parts that go deeper: "okay should we do a another section with deep diving you sort
of skimmed a few things that were pretty relvent", "penrose proces, dirac twister, glueing flux and building up through the aplituduendone, meyers perry and weyl
positivity, ? sataek angles and movement, thermo flips of the rungs", "the wick rotation !!", "and the folding, adn how the codes come from e8", "ricci flow on the fibers, and the
spinning higher dimesion black holes look like a quark", "goo deep on turok, deep on penrose", "cycltomic function icosion", "sean hartnold, and related to him, we have M theory as
well I guess", "the glued fractal grassmanian iis e8, how a myers perry blackhold replicates it", "turok sheet swap", "born rule, kriene index, gram", "hawkins was proved,
thermondynamics", "alan connes stuff", "yeah the hecke wave is massive"; and "I also think the state is stale some of the video is not as current".

**The question through all five parts.** So many proofs at once: are they really separate, or is there one mechanism underneath, and why
does it look like physics?

**Three ideas that return.** (1) Measure something one place at a time, and the places have to balance: change a thing at one prime and
something else must give. (2) A flip that swaps two sides, and what happens at its mirror, one half. (3) Twist saves you from collapse.

**Rules.** The voice explains ideas and never reads symbols or numbers. The pictures move to show why. Every object is computed from its
definition; a schematic picture says so on screen. Nothing about Lean on screen. The colours keep their meaning: gold is kept or shared,
the larger root, the outer horizon; blue is new or turned, the smaller root, the inner horizon; yellow is the edge and the mirror at one
half; teal is the price; green is the vacuum; red is a focus, a failure or an open question.

**Videos.** `dag/viewer/explainer_part1.mp4` to `explainer_part5.mp4` (1920 x 1080, 30 frames a second, a chapter per
section, subtitles as a soft track). To render: `/usr/local/bin/sage -python scripts/explainer/render.py <workdir> <part> [section ids]`; to
look first: `scripts/explainer/stills.py`.

**How it was checked.** Each section was written from the Lean proof behind it, then read by a second agent who had not written it: every
sentence against the statement it rests on, every number on screen recomputed with separate code. What that changed, against the cut of
2026-12-26 16:57:

- *Leech is rank 24.* 26 is Leech with a plane added, where it becomes one lattice with the Golay code's lattice; 10 and 18 are the same step
  at ranks 8 and 16. Rank 32 is in: four E eights on the corners of a square, with both halves of the corner rule (all four match up to an
  even step, and the sum is even). The Golay code alone does not give Leech: its lattice has 48 short vectors, and one step at two removes them.
- *10, 18, 26 and strings.* Ten and twenty-six are spacetime dimensions; eighteen is the lattice of charges where the two heterotic strings on
  a circle are one theory. That there is a reason behind the numbers is a reading, and the screen says so.
- *The Riemann hypothesis* gives the square root up to a slowly growing factor, not a fixed corridor.
- *abc* needs "no shared prime", and forbids an endless supply of bad triples, not one. *Fermat* fell in 1994.
- *Beal:* no single flag tilts too far. A counterexample brings four lines where the plane has room for two; that leaves a finite range, searched
  by computer.
- *The price:* it is an inequality (the primes never win more than infinity pays); the two diagonals of a square together cost more than either
  pair of opposite sides; the second proof is by Alpöge, an anonymous collaborator and Claude, and what is machine-checked is that both proofs
  charge the same average reach.
- *GRH:* one lattice reached by two roads, a ceiling and a floor on its volume.
- *Birch and Swinnerton-Dyer:* the rank part only; the old digits scene had nothing to do with a curve.
- *Yang–Mills:* invented curves replaced by a simulated SU(2) field and a real graph; the gap is proved for SU(2) up to 2/5, open at weak
  coupling (every SU(N) up to 1/14); confinement at strong coupling is for every SU(N); the Penrose share is for SU(2), and confines only if it falls exponentially in
  the sheet's area.
- *Navier–Stokes:* the claimed collapse is unforced and repeats, smaller each time; it is said as a claim throughout. What the project shares
  with it is a method (average the term with no sign) and one counting lemma, nothing about solutions.
- *Kerr:* temperature is the angle spread over the horizon's area; a zero of zeta is a lost crossing of an over-spun hole, an identity true of
  every point of the line; why those points is open.
- *Turok's sheet swap, the horizon swap and the modular flip* are three different moves, and the third is the first two together.
- *Notes on the line one half:* no leak through the walls is not enough; the table is also too narrow for a slow note.

Added to Part III the same evening, checked the same way:

- *The Ricci flow, the light cone and Poincaré* (`p3_ricci`): one push, two laws. The light cone sorts what the flow does: outside it, a surface
  ruled by light rays closes onto the cone; inside it, Poincaré's half-plane opens for ever, on the same clock. His question needs "three
  dimensions"; of the blobs with the same *scalar* curvature the round one lasts longest (at equal volume that is false); surgery ends with every
  piece gone, not with every piece round. In Yang–Mills the existence proof follows the flow only part of the way, and no gap follows from it.
- *How Poincaré is used* (`p3_gap`): the gap is the slope below which no pattern's strain falls. The same inequality for waves on a line, charged extra at
  the logarithms of the primes, would give the Riemann hypothesis again; it holds only for waves with one weighted average taken out. For
  the field it is proved in every finite box with a share that shrinks with the box; a share that does not is what is missing.
- *His first guess* (`p3_knot`): the dodecahedron space, where every loop bounds a surface and some still cannot be pulled shut.
- *The Euler product* (`p3_euler`): a sparser grid is the overlap of one grid for each prime, in one way; a prime's factor is a tower of grids, and the
  prime at the end of the quadratic counts the roads that double back; the layers of the product give out at one and at one half. The product
  says nothing about zeros by itself, and the flip says only that a zero has a twin; what settles it is the balance.
- *Myers and Perry's hole* (`p3_penrose`, `p3_ladder`): the hole is shown first, turning in one plane, then two, then three; each plane becomes a page. The
  steps out of E eight at two, 135 of them, sort into four boosts, of which three move, and a hole in eight dimensions has three planes of spin; the plane adds one
  to both. The two counts are theorems; that both count the turning pairs of directions is classical.

**Refined** (Parts I to III). Every section was watched against its words: no picture stands still for more than about two seconds, labels are readable on a phone, each
section opens on the last picture of the one before, and the pictures start on the word. The voice is Siri, the Mac's system voice; `engine.py` finds the words by
matching the stops of the text with the pauses of the recording (`cue`).
The sentences that were reworded for it went to a second reader again, who found: *Beal*'s finite range is searched by computer except for three fourth powers, which
are Fermat's; the second half of the *rank* proof is a separate proof, not the first run backwards; a *fair price* never charges a thing more than the dearest of a few
fakes that add up to it, and "a few" matters (for one exact fake the strict statement is false); in *Yang–Mills* a question about the big grid is answered by the fine one
averaged over the big pictures it can become, not by the same loop on the fine grid; the endings: the gap hangs on a threshold and is open, the fluid's claim does not end
there, and the project's common form covers the zeros only over the whole numbers.
*Poincaré in the opening* (`p1_burst`): of the seven questions shown, his is the only one answered before 2026. His line runs from 1904 to 2003, his loops are pulled shut, the
flow (computed, by the solver of `p3_ricci`) rounds the space off, and the point it shrinks to is the end of the line; "Keep that flow in mind. It comes back" is Part III. He
stands in the middle of the ring at the end of the section, and has a branch on the tree of the finale.

**Brought up to date** (Parts I to III, 26 December, late; every scene set against that day's tree, then read by a second agent). Quantum gravity at one point of space is a theorem
(`RootI`), and the billiard says so, with its scope; confinement at strong coupling for any number of colours; the gap in two dimensions at every coupling, and the rough coarsening that
always reaches a gapped theory; the claim about fluids rested on a file that was not public then; abc over every number field; the primes as even as they can be in every number field and
class, and the misses on every curve; Poincaré's question one dimension up, for smooth spaces: a claim, machine-checked, of December 2026. The finale asks five open questions and hands
over to the sky of Part IV.

**The fluid, brought up to date** (1 January 2027; I.1, I.6, I.7, II.10, III.5). The certificate behind Alpöge and Buckmaster's collapse is public since 31 December 2026 and is being checked by a second
program; OpenAI has a second proof with no force, of 28 December. The words and labels that said "not public" are changed here and in the section modules. **The videos are not rendered again: they still say the old
words**, and the chapters of 27 December that were edited in the modules are in this file now too.

**Parts IV and V: one turn.** A zoom and a turn are one motion, read in real or in imaginary time: the Wick rotation. Part IV follows it with Neil Turok (heat, the rungs, the universe with
two sheets, the billiard table, the black mirror), Sean Hartnoll (the gas of primes), the M-theory vacuum, Alain Connes (primes as loops) and the angles of the primes; one Hecke wave, the table's
lowest note, is its character. Part V follows it with Roger Penrose: the next aeon, the energy of a spinning hole, the impossible staircase, flux, the codes, the cyclotomic functions, the fold, the
icosians, the amplituhedron, twistors, the gluing, and the light cone, whose one minus sign is what the Riemann hypothesis asks for. Chapters meet on shared pictures (`p4_join.py`).
Each pair of chapters had an author, then a reader who had not written it, then the author again. What the readers changed, chapter by chapter, is in the section notes below; the largest: the spirals of
the sky were drawn mirrored (IV.1); light near a spinning hole returns after one complex period, not after either repeat (IV.2); every rung's hole is four-dimensional, and the box of the two holes is
anti-de Sitter space (IV.3); in the black mirror time runs forward on both sides (IV.8); the digits of the zeros from a few primes are Connes, Consani and Moscovici's (IV.9); the lines of flux move
for free at every coupling, but having one is what the coupling decides (V.4); one plane added at a time builds the count of E eight and the hole alike (V.11): that is the join, and no map from one to
the other is known; the hands' centres are two spins apart (V.10).
