# The Cambrian explosion of mathematics: storyboard of the animated cut

Written by `scripts/explainer/storyboard.py` from the section modules `scripts/explainer/sec/<id>.py` and this heading file; edit those,
not this one. Each section gives its idea, the words spoken, and what every claim rests on: a theorem of the tree (with its file),
classical mathematics, a claim not yet reviewed, an open question, or a schematic drawing.

Tom, 2026-12-26: "space it out and start math cambrian explosion then list them, assume they are all true, we use them and should show,
and then how are they proved, how are they connected"; "no so what or why or really a thread, no animation or cool looking topology";
"you shouldn't be narrating arithmetic"; "you shouldn't be focusing this by explaining the Lean"; on the first animated cut: "its a good
start but could be improved a lot", "you should work in the penrose process its pretty good, myers perry", "26 is leech? vs 24 we have the
32?", "don't we have naviar stores with the penrose light cones focus and respeating", "its not clear you haven't woven and explained how
things works clearly despite the lean proof giving you tremendous geometric insight".

**The question through all three parts.** So many proofs at once: are they really separate, or is there one mechanism underneath, and why
does it look like physics?

**Three ideas that return.** (1) Measure something one place at a time, and the places have to balance: change a thing at one prime and
something else must give. (2) A flip that swaps two sides, and what happens at its mirror, one half. (3) Twist saves you from collapse.

**Rules.** The voice explains ideas and never reads symbols or numbers. The pictures move to show why. Every object is computed from its
definition; a schematic picture says so on screen. Nothing about Lean on screen. The colours keep their meaning: gold is kept or shared,
the larger root, the outer horizon; blue is new or turned, the smaller root, the inner horizon; yellow is the edge and the mirror at one
half; teal is the price; green is the vacuum; red is a focus, a failure or an open question.

**Videos.** `dag/viewer/explainer_part1.mp4`, `explainer_part2.mp4`, `explainer_part3.mp4` (1920 x 1080, 30 frames a second, a chapter per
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
  coupling; confinement and the Penrose share are for SU(2), and need the share to fall exponentially in the sheet's area.
- *Navier–Stokes:* the claimed collapse is unforced and repeats, smaller each time; it is said as a claim throughout. What the project shares
  with it is a method (average the term with no sign) and one counting lemma, nothing about solutions.
- *Kerr:* temperature is the angle spread over the horizon's area; a zero of zeta is a lost crossing of an over-spun hole, an identity true of
  every point of the line; why those points is open.
- *Turok's sheet swap, the horizon swap and the modular flip* are three different moves, and the third is the first two together.
- *Notes on the line one half:* no leak through the walls is not enough; the table is also too narrow for a slow note.
