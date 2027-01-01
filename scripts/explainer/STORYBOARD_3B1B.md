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

---

# Part I · What fell

## I.1 A Cambrian explosion (`sec/p1_burst.py`)

**The idea.** The Cambrian explosion, in life and in mathematics: one ribbon of time, read twice. The viewer comes away with a shape: a very long quiet line and then a burst, first for life, then, on the same ribbon with the years changed, for seven famous questions, one of them answered a generation ago. The film opens on the burst itself, runs the ribbon back to the single cells, and comes forward to the burst again. Then one zoom into the last sliver of the same ribbon, from a billion years to two centuries, and another, from two centuries to eight weeks; both are drawn to scale, from the dates.

**Voice.** Half a billion years ago, life on Earth did something strange. For about three billion years before that, it had stayed small and simple: single cells, dividing. Then, in what was geologically an instant, most of the body plans we still see today appeared together. It's called the Cambrian explosion. Mathematics has just had one. Here are some of its most famous questions, each a line from the year it was asked. They sat open for decades. The oldest of them, about the prime numbers, waited more than a century and a half. Only one had ever fallen. In nineteen oh four, Henri Poincaré asked: if a closed space of three dimensions lets every loop be pulled shut, must it be a sphere? Almost a century later, Grigori Perelman proved it must, with a flow that rounds space off. Keep that flow in mind. Now look closely at the end of the line, at this autumn. In about eight weeks, one after another, the rest gave way. Nearly all came with a proof written out in full, so a computer could check every step. The claim about fluids is still being checked. In five parts, we take them at face value. What do they say? How were they proved? Why do they seem to talk to each other? Then we go deeper, guided by the work of Neil Turok, Sean Hartnoll, Alain Connes and Roger Penrose.

**What rests on what.**

- life began close to four billion years ago and stayed small and mostly single-celled for about three billion years -> classical
- the Cambrian explosion, about 540 million years ago, produced most animal body plans still alive -> classical
- the years the questions were asked: Riemann 1859; Birch and Swinnerton-Dyer 1965; abc 1985 (Oesterlé, Masser); Beal 1993; Yang–Mills
  existence and Navier–Stokes as Clay problems 2000 -> classical; "more than a century and a half": the counter runs from 1859 to 2026
- Poincaré asked it in 1904: a closed three-dimensional space in which every loop can be pulled shut is the three-sphere; Perelman's three papers,
  November 2002 to July 2003, prove it with Richard Hamilton's Ricci flow (and surgery, not said here) -> classical; of the seven questions shown it is
  the only one answered before 2026
- the space of beat 4: a rotationally symmetric three-dimensional space, each circle standing for a sphere, and its Ricci flow, computed in `prepare` by the
  solver of p3_ricci; it rounds off without pinching (its narrowest place is 0.75 of its shoulder at the start, gone half way) and vanishes at 0.274; the eye
  moves closer as it shrinks -> computed; the loops are drawn on the surface that stands in for it
- Yang–Mills existence, OpenAI, 28 October 2026 -> intake/raw/yangmills_ym/submissions/openai-20261028
- the Riemann hypothesis, Levent Alpöge, 20 November 2026, certified by the Lean FRO and the Mathlib Initiative -> CLAUDE.md;
  leanprover-community.github.io/blog/posts/riemann-hypothesis
- Navier–Stokes blowup, Alpöge and Buckmaster, 20 November 2026 -> claimed; "still being checked": README of github.com/tristanbuckmaster/navier-stokes, read 1 January 2027: the certificate is public since 31 December 2026 (1.4 TB, huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate), with the program that verifies it;
  a second program had 514 of 866 conditions that day. A second proof by OpenAI, 28 December 2026 -> p1_fluids
- five parts: what the results say, how they were proved, how they are connected, then two parts that go deeper (Turok, Hartnoll and Connes in the fourth, Penrose in
  the fifth) -> the plan of the film; the well with four floors is a drawing of "deeper"
- abc: Alpöge and collaborators 7 December, OpenAI 12 December 2026 -> intake/raw/plans_2026-12-14/abc_port/NOTES.md; en.wikipedia.org/wiki/Abc_conjecture
- Beal, OpenAI, 14 December 2026 -> intake/raw/plans_2026-12-14/beal_port/NOTES.md
- the rank part of Birch and Swinnerton-Dyer, OpenAI, 19 December 2026 -> CLAUDE.md; thenextweb.com/news/openai-birch-swinnerton-dyer-rank-conjecture-proof
- the animals and the branching are drawings, not a phylogeny -> schematic drawing

**Changed from the last cut.** Fermat's last theorem no longer falls this year (it fell in 1994); each question is a line from the year it was asked to the day it fell, to scale; the claimed one is drawn as claimed; the burst is shown by a true zoom from two centuries to eight weeks. Poincaré (26 December, Tom: "you missed the poinclair in the intro"): his line, 1904 to 2003, his question and Perelman's flow, and his place in the middle of the ring. Brought up to date 26 December: the fluid claim's missing file; the five parts and their guides. Brought up to date 1 January 2027: the file is public; the last sentence of beat 7 is new. Changed 27 December (script edit): the claim one dimension up has moved to p3_ricci; the time is the flow's, which runs to the end of beat 4. Refined 26 December: opens on the burst; Fermat's line is gone (nobody said what it was, and it was older than "the oldest of them").

## I.2 The Riemann hypothesis (`sec/p1_riemann.py`)

**The idea.** The Riemann hypothesis: every zero is one wave in the primes, and how far the zero sits from the middle line is how fast its wave grows. The viewer should come away seeing that "all zeros on the line" and "the primes are as even as they can be" are one sentence: slide a mirror pair of zeros off the line and the right-hand wave must break out of the square-root corridor; slide it back and the wobble outgrows the square root by at most a slowly growing factor (log squared is proved; a fixed corridor is only what the computed range shows).

**Voice.** How evenly are the primes spread? Walk along the numbers, and at every prime, and every power of a prime, take a step up, as tall as that prime's logarithm. Stand back, and the staircase becomes a straight ramp. Take the ramp away, and what's left is the wobble. Riemann found what the wobble is made of. Every zero in this strip is one wave. Add up the first hundred, and the steps of the primes appear. How high a zero sits sets how fast its wave wiggles. How far across it sits sets how fast its wave grows. On the middle line, every wave grows exactly as fast as the square root. So measure in square roots, and each one runs level, inside one straight corridor. What if a zero sat somewhere else? They can only leave the line as mirror pairs. Two neighbours meet, and part, one to each side. The left one fades. The right one grows faster than the square root, so however little it leans, go far enough, and it breaks through the wall. Slide them back, and the wobble never again outgrows the square root by more than a sliver. Every zero on the line, and primes as even as they can be: one sentence, said twice. That's the Riemann hypothesis, and it's now proved. The same goes for every number system of this kind. Each has its own primes, its own zeros, and one line down the middle. But primes are about how numbers multiply. What happens to them when you add?

**What rests on what.**

- The staircase that steps up by log p at every prime p and every power of p is Chebyshev's psi, and it runs along the ramp
  y = x -> classical (prime number theorem); drawn from the sieve, up to one million.
- The wobble psi(x) - x is minus the sum over the zeros rho of x^rho / rho, less log 2 pi and (1/2) log(1 - 1/x^2) -> classical
  (Riemann, von Mangoldt); beat 2 draws its first hundred terms on the bare staircase.
- The corridor of beats 4 to 7 draws the tree's own form, which converges absolutely: the staircase averaged over a short stretch from x to
  x + h, (psi_1(x + h) - psi_1(x)) / h = x + h/2 - sum of ((x + h)^(rho + 1) - x^(rho + 1)) / (h rho (rho + 1)) + small, here h = 0.03 x ->
  `Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean:126 rieszKernel`, `:208 riesz_rect` (residues at 1 and at every zero of the rectangle),
  `:642 riesz_error`, `:801 psi1_sub_bounds` (back to psi). Averaging multiplies the wave of rho by a constant and leaves its growth
  x^(Re rho) and its pitch as they are. The blue curve is the same average taken over the actual primes.
- One zero b + ig and its conjugate give the wave 2 |x^rho / rho| cos(g log x - arg rho): g is the pitch, x^b the growth -> the formula.
- On the line the growth is exactly sqrt(x), so in units of sqrt(x), against log x, every wave is a pure tone -> the formula.
- Zeros off the line come as b + ig, 1 - b + ig and their conjugates -> classical (functional equation and conjugation). Two zeros on
  the line can leave it only by meeting first -> classical (that symmetry, and zeros moving continuously).
- What if two were off the line: the drawn curve is the same sum over the first hundred zeros with the two lowest ones moved. It is
  labelled "what if" on screen. No such zeros exist -> `Theorems/`, `RH.riemann_hypothesis`.
- The corridor drawn is plus or minus sqrt(x). The real wobble stays in it wherever it has been computed past 11 (up to 10^19) ->
  classical (Buethe). What is proved for all large x has an extra factor: C sqrt(x) log^2 x ->
  `Vendor/Whole/Dec26/NFExplicit/VonKochTests.lean:41 psiBound_of_numberFields`.
- The square-root bound (in that form, or with any x^(1/2 + eps), or from one side only) gives back the Riemann hypothesis, so the two
  are one statement -> `Vendor/Whole/Dec12/VonKoch/VonKoch.lean:137 riemannHypothesis_of_psiBound`, `:146 riemannHypothesis_of_psi_sub_le`.
- "As even as they can be": the wobble does reach the size of sqrt(x) again and again, since there are zeros on the line -> classical.
- The Riemann hypothesis is proved -> `RH.riemann_hypothesis`; for every number field -> `Ports/OpenaiErh/OAI/NumberTheory/
  ExtendedRiemannHypothesis/Main.lean:16 dedekindZeta_criticalLine`, `RH.AlpogePortErh.erh`; the square-root error for the primes of
  every number field -> `NFExplicit/RieszVonKoch.lean:931 psiBoundK_all`.
- The wall of strips: the zeros below height 30 of seven Dedekind zeta functions (PARI's lfunzeros), and below each strip the wobble
  (psi_K(x) - x) / sqrt(x) for x from 10 to 10^5, from the splitting of the primes in that field -> computed.

**Changed from the last cut.** the statement "every zero stands on a line" is now shown as a reason. The band was sqrt(x) log(x) / 8 pi drawn on pi(x) - li(x) while the waves were drawn for psi: two different staircases; now there is one, psi, throughout. Refined 26 December: timed on the words; the strip keeps to its upper half (the lower half is its mirror image); the answer to "when you add" is left to the next section, which starts from this one's last picture.

## I.3 Adding scrambles primes (`sec/p1_abc.py`)

**The idea.** Adding scrambles primes: abc, Beal and Fermat as one fact about the plus sign. Multiplying two numbers joins their primes into one string; adding them (when they share no prime) destroys every one of those primes and makes new ones. Powers do add up to powers, but by one trick: take a sum and multiply every term by the same number, so the number you multiplied by is left in all three terms. Beal: every such sum carries that fingerprint. Fermat: with equal exponents the shared prime divides back out, so there is nothing. abc: the same scrambling measured for every sum. The viewer should come away knowing WHY the shared prime is there, and what "tilt the line" means.

**Voice.** Multiply two numbers, and their primes simply join up. Add the same two numbers, and every one of those primes is gone. Something new appears, with no trace of what went in. You get to choose two of the numbers. Make each one a single prime, repeated as often as you like. But then the third is decided for you, and it comes out as strangers. So can two perfect powers, cubes or higher, ever add up to another one? They can, by a cheap trick. Take any sum, and multiply every term by the same number, picked so that each of them fills up to a perfect power. But the trick leaves a fingerprint. The prime you multiplied by now sits in all three. Beal's conjecture says there is no other way. Whenever powers above the square add up to another, all three share a prime. If the three exponents are equal, you can divide that shared prime straight back out, again and again, until nothing is shared. And that is forbidden, so there are no solutions at all: Fermat's last theorem. The abc conjecture measures the same scrambling for every sum whose numbers share no prime. Take each prime involved just once, multiply those together, and compare with the sum. Here is every such sum up to ten thousand. Nearly all of them fall far below the line where the two are equal. The few above it are freaks, built mostly from repeated primes. abc says they stay rare. Tilt the line up by any amount, however small, and only finitely many are ever left above it. All of that is now proved, and abc in every larger number system you get by adding a root to the fractions. And there's another way to see an equation. Divide through by the right-hand side, and every solution becomes a point on a curve.

**What rests on what.**

- 8 x 9 = 72 joins the beads 2,2,2 and 3,3; 8 + 9 = 17 has none of them -> computed (`factor`)
- if a, b share no prime, a + b has no prime of either -> classical (`Nat.Coprime`; used in OAI/NumberTheory/Beal/Signatures.lean `conjecture_of_sorted_exclusions`)
- the table of beat 2: every 2^i + 3^j, i <= 13, j <= 8, factored; the gold part of a disc is the share of the number (in logarithms) that
  sits in repeated copies of a prime -> computed (`table`)
- why the third number is not free: a, b and a + b are three lines of one plane and only two can be chosen. This is how the proof of abc is
  built: one polynomial in (x, y) asked to vanish along x, y and x + y at once -> ABC/Rational/Directions.lean `fromDir`,
  ABC/Count/Statement.lean `Strong`, `AuxBound`; what it gains at a prime power p^e is (e - 1)/2 per unit, so a prime that appears once
  gives nothing -> `Strong` (b), ABC/Rational/ProbesDivisor.lean `log_divisor_lb`; the gain beats the size of the sum when
  c > rad(abc) by a fixed share -> ABC/Rational/ProbesMain.lean `gain`; that is refuted by the price -> ABC/Cost/Main.lean `no_transport`
- none of the ten attempts of beat 3 (TRIES) adds up to a power; 5 + 27 = 32, 32 + 49 = 81 and 3 + 125 = 128 (beat 7) share no prime -> computed
- 1 + 8 = 9 times 3^3 is 3^3 + 6^3 = 3^5; 1 + 7 = 8 times 7^3 is 7^3 + 7^4 = 14^3; 1 + 1 = 2 times 2^9 is 2^9 + 8^3 = 4^5 -> computed
- "take any sum": for exponents x, y, z sharing no factor in pairs, a^i b^j c^k with i = -1 mod x, 0 mod yz (and cyclically) turns any
  a + b = c into an x-th plus a y-th equal to a z-th power -> classical (Chinese remainder theorem)
- Beal: a^x + b^y = c^z with x, y, z >= 3 forces a common prime -> Ports/OpenaiErh/OAI/NumberTheory/Beal/Main.lean:31 `conjecture`
- the scan of beat 5: every pair of perfect powers (exponents >= 3, the number 1 included) with sum up to 10^12: 198 sums are again such a
  power and all 198 share a prime -> computed in `prepare`
- Fermat from Beal: a shared prime divides out of a^n + b^n = c^n and leaves a smaller solution -> Vendor/Whole/Dec14/BealBridge/BealBridge.lean:36
  `fermatLastTheorem` (from OAI.NumberTheory.Beal.fermatLastTheorem); the towers of beat 6 are a schematic drawing
- abc, the form used: for every e > 0 only finitely many coprime a + b = c have c > rad(abc)^(1+e)
  -> Ports/OpenaiErh/OAI/NumberTheory/ABC/Main.lean:63 `abc`; in the log-log picture that is the line through the origin of slope 1 + e
- abc in every larger number system you get by adding a root (of any polynomial with fraction coefficients) to the fractions: these are the number fields, each
  of them made by one such root -> classical (primitive element); abc over all of them, one constant for each degree and each e > 0, with the size of the
  system's discriminant allowed for -> Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean:48 `uniformImpl` (proved in Alpöge's project 05). Two of the systems drawn (the square root of two, i, the cube
  root of two) have nothing in common but the fractions -> classical (their degrees over the fractions are 2, 2 and 3, and the first two differ); so a petal is the disc of
  the fractions and a lobe of its own, and two petals meet in the disc only (checked when the module loads) -> schematic drawing
- the cloud: all 15,198,742 coprime sums a < b, 3 <= c <= 10^4; the points above the line: all 1,268 with c < 10^6 -> computed in `prepare`
- the record triple 2 + 3^10 * 109 = 23^5 (Reyssat) -> classical; its place in the picture is computed
- x^3 + y^3 = 1 has only the two rational points (1, 0) and (0, 1) -> classical (Fermat at 3, Mathlib `fermatLastTheoremThree`)

**Changed from the last cut.** "the sum can't be much bigger than the product of those primes" is replaced by abc's own form (tilt the line by any amount, finitely many above); the random 16,579-point sample is replaced by every sum up to ten thousand; the list of three Beal identities is replaced by the trick that makes them and by the exhaustive scan. Brought up to date 26 December: abc over every number field, as petals round the fractions. Refined 26 December: timed on the words; opens on the last picture of the section before; the example of abc is drawn large and becomes the first point of the plane; Fermat's towers fall when the voice says there are none.

## I.4 Points on a curve (`sec/p1_bsd.py`)

**The idea.** Points on a curve: chord and tangent, then the original experiment of Birch and Swinnerton-Dyer. The idea: solutions in fractions are a global thing, hard to exhaust. Reduce them modulo a prime and each one leaves a shadow on a small grid, where counting is easy. A curve with more independent points looks crowded at prime after prime, so the product of (points over prime) climbs, and its slope on Birch and Swinnerton-Dyer's own axes is the rank. The viewer should leave with: a fact about the whole curve can be read one prime at a time, and the flatness of one function at its centre is the same number. The four curves are the ones of smallest conductor with rank 0, 1, 2, 3, all of the shape y^2 + y = a cubic: 11a3 (x^3 - x^2), 37a1 (x^3 - x), 389a1 (x^3 + x^2 - 2x), 5077a1 (x^3 - 7x + 6).

**Voice.** Here's another equation, and its curve. Of all the points on it, how many have fractions for coordinates? Start with two that do. The line through them meets the curve a third time. Flip that point over, and go again. Two fractions leave the third no choice, so every new point is a fraction too. The points keep coming, but they take more and more digits to write. The digits grow like the square of the step. On some curves you run dry after a handful. On others, apart from a handful like that, one starting point builds everything, or you need two, or three, or more. That number is the rank. In the nineteen sixties, Birch and Swinnerton-Dyer tried something easier. Wrap the numbers around a clock with a prime number of hours. Every fraction point leaves a shadow on the clock. So a curve with many of them should look crowded, at one prime after another. But only just: some counts run over, some fall short, and over all the primes the misses all but cancel. Divide each count by its prime, and multiply as you go. Four curves, and four slopes. Each slope is about the rank. One function gathers all of those counts, and at its centre the rank is how flat it lies. Rank zero misses the axis. One crosses it. Two touches and turns back. Three flattens as it passes through. That these two numbers always agree is the part of the conjecture that's now proved, and checked by machine. It settles part of an ancient puzzle: which whole numbers are the area of a right triangle with fraction sides? Every one that leaves five, six or seven when you divide it by eight. Birch and Swinnerton-Dyer also predicted how steep that first bend is, and that part is still open in general. So a fact about the whole curve can be read one place at a time. Physics does the same.

**What rests on what.**

- a line through two fraction points of a cubic with whole coefficients meets it a third time in a fraction point -> classical (the sum of
  the three roots is rational); every chord drawn is computed from that rule in exact fractions (`add`): on 37a1, aP and bP give (a + b)P for the
  pairs in STEPS, then P and nP for n up to 35; in beat 3 the same rule on all four curves
- the number of digits of the n-th multiple grows like n^2 -> classical (the canonical height is a quadratic form); in the tree
  `RH.MordellWeil.canon` (Alpoge's height), its zeros are the torsion points; the digits drawn are the numerators of x(nP), n = 1..36,
  computed by Sage, drawn as one bar a point with the newest written out, and the outline is height(P) n^2 / log 10
- the rank is the number of independent starting points, points of finite order (the handful) set aside; finitely many build everything ->
  Mordell-Weil,
  `WeierstrassCurve.Affine.fg_point_of_numberField` (Vendor/Whole/Dec19/MordellWeil/Stoll)
- 11a3 has four fraction points and the point at infinity, nothing else; ranks 0, 1, 2, 3 -> computed (Sage)
- every fraction point leaves a shadow modulo a prime (its reduction) -> classical; on the grid of 5 all solutions drawn are shadows of the
  whole-number points drawn; the fraction points that fall on it are reduced exactly (denominators not divisible by 5)
- the slope of log(product of N_p/p over p <= X) against log log X is about the rank -> the experiment of Birch and Swinnerton-Dyer (1965),
  recomputed here for p < 10^6. As a limit law it is NOT what is proved (it would also need more than the rank statement); on screen the
  dashed guides have slopes exactly 0, 1, 2, 3 and the voice says "about"
- the order of vanishing of L(E, s) at the centre is the rank, for every elliptic curve over Q ->
  `RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank` (Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean:44, 49), from
  `WeierstrassCurve.Affine.Rat.weakBSD` (Ports/OpenaiErh/OAI/NumberTheory/BSD/WeakBSD.lean)
- the rank is a residue of the counts at the primes ("read one prime at a time") -> `rank_density_curve_unconditional` (same file :55)
- flipping about the centre keeps the function or changes its sign, and the sign is (-1)^rank -> `sign_eq_neg_one_pow_rank`
  (WeakBSDApplied.lean:188); drawn: the completed function on the real axis, computed (Sage, Dokchitser), scaled to 1 at the right edge
- over the primes the misses (how far each count is from one point an hour, over or short) all but cancel: added up to x, each weighed by the logarithm of its prime,
  they come to at most a constant times x log^2 x, against about x^(3/2) if they all pulled one way ->
  Vendor/Whole/Dec26/CurveExplicit/CurvePrimeSum.lean:240 `curve_trace_sum_bound`, every elliptic curve over Q, no hypothesis. "All but": the little that is left is
  what the next beat collects. On screen the bars are the misses over 2 sqrt(p), their largest possible size (Hasse), for p < 3000, and the yellow line ("what is left") is the
  weighed sum so far over its largest possible size -> computed (Sage)
- a right triangle with fraction sides and area n exists exactly when y^2 = x^3 - n^2 x has infinitely many fraction points -> classical; from the statement above ->
  Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean:138 `isCongruent_of_mod_eight`: every squarefree n that leaves 5, 6 or 7 on division by 8 is such an area.
  Every whole number that does: write n = s^2 m with m squarefree; 4 does not divide n, so s is odd, s^2 leaves 1, and m leaves what n leaves; stretch the triangle of m
  by s -> classical, one line, not written in Lean. "Part of": the other remainders are not settled here
- the three triangles, sides (3/2, 20/3, 41/6), (3, 4, 5), (24/5, 35/12, 337/60) with areas 5, 6, 7 -> classical (Fibonacci's for 5), checked in exact fractions
  when the module loads
- the size of the first nonzero coefficient is predicted by the full formula, whose proof is open in general -> not claimed by the source (paper, section 1)

**Changed from the last cut.** the counting experiment is now the centre of the section (it was missing); the L-function is shown as the same number read as flatness, on the completed function so the mirror is visible; "that is now proved" now says which part. Brought up to date 26 December: the misses cancel (end of beat 5); the triangles (beat 9). What was beat 8 is now 8 to 10, and the hand-over is beat 11. Refined 26 December: the chord rule runs again and again, in exact fractions, through four beats; the camera goes into the centre to show flatness; starts on the last curve of the section before and ends on the first grid of the next.

## I.5 Yang–Mills: a grid of twists (`sec/p1_yangmills.py`)

**The idea.** Yang–Mills: a grid of twists. Carry an arrow round a small square; the turn it comes back with is the field inside, and only that loop twist is real. In Yang–Mills theory the arrow turns in space, where order matters, so the field makes more field. Tile four dimensions with such squares, make them finer, and one measured thing (the pull between two charges) lands on one curve. The viewer should leave knowing what the field is, why a limit is the question, and what the limit does up close and far away.

**Voice.** Physics reads the world one small place at a time too. Take a square, and carry an arrow around its edge. Each side has a rule for how far to turn it. Come home, and the arrow may not match the one you left with. That leftover twist is the field inside the square. Nobody can say which way is up at a corner. So turn the corners however you like. Every rule changes, and the leftover twist doesn't. Only the loop is real. Now give opposite sides the same rule. For light, the arrow turns in a flat circle, turns simply add, and two routes to the same corner agree. In Yang–Mills theory it turns in three dimensions, in a space of its own, where order matters. There the routes disagree, so the field stirs up more field. Now tile space and time with such squares. This is a computer simulation: one slice of a jittering field in four dimensions. Cut the squares finer and each one is calmer, because every big twist is the small ones multiplied together. The question is whether the physics settles as the grid gets finer. So measure something: how hard two charges pull on each other. Coarse grid, finer, finer still. The points land on one curve. Measured against light's, the pull goes slack up close. Far apart it never lets go, because the lines of the field bunch into a tube, where light's lines spread out and fade. For fifty years that rested on physicists' calculations and on simulation. The new proof builds a limit, whose strength fades up close. And far away, on a coarse enough grid, it's proved that the pull never lets go, and that the field's ripples have a mass. In the limit, both are open. And a twist measured around a loop is also how you'd catch a whirlpool.

**What rests on what.**

- the twist of a closed loop does not change when the frame at each corner is turned; every link rule does -> classical (gauge invariance);
  in the tree `plaq` is conjugated by a gauge change and the weight is a class function (Dec25/HurwitzGauge `PlaqWeight.conj`). Drawn:
  the frames g_i, the rules theta_ij + g_j - g_i and the leftover angle are computed, not painted
- with one rule per direction (the same on opposite sides) light's routes agree and the square is empty; for Yang–Mills order matters and
  the square still holds field -> classical (F = dA + A ^ A). Drawn: the same two quarter turns in the two orders, computed as rotation matrices
- a big square's twist is the small ones multiplied together (each carried to a common corner) -> classical (the shared sides cancel)
- the flickering field -> computed here: SU(2) Wilson lattice theory in four dimensions, grid 32 x 32 x 12 x 12, beta = 2.5, one plane;
  heat bath, one sweep between frames; the coarser squares are loops of the same configuration, colour = class angle in [0, pi]
- the points of the pull -> computed here: r^2 F(r) from smeared Wilson loops W(r, t), t = 2 to 3, at beta = 2.3, 2.4, 2.5 on 12^4, 14^4,
  16^4, distances corrected at tree level; per grid one number (the size of its square) is matched, the rest is not adjusted
  (reading at t = 2 leaves a bias of a few per cent at the largest distances)
- light's pull times distance squared is constant -> classical (Coulomb); the height of its line is a choice, so where the lines cross means
  nothing. The yellow line is a smooth fit; left of the first point it is a guide for the eye
- a limit exists ("a": along a subsequence of boxes, not shown to be the only one), with a coupling that fades up close (a statement about the coupling, not about the force points drawn) -> OpenAI's submission: `YangMills.jointExistence`, `WilsonRegularity.running`
  (intake/raw/yangmills_ym; dag/YM_MAP.md 3.1), all compact simple groups; its docs/checks.md: no mass gap, no confinement asserted
- up close the pull itself grows; only its ratio to light's law falls, and that ratio is what is drawn and spoken -> the same simulation
- pure SU(2), no quarks (with quarks the tube can snap), said on screen -> the program below
- on a coarse enough grid (Wilson's lattice theory at strong coupling, small beta) both are proved, for every SU(N): the mass, as a gap that does not depend on the
  size of the box -> Vendor/Whole/Dec25/SpectralWeight/SlabRatio.lean:461 `uniformGap_fourteenth` (beta <= 1/14, every N), Dec25/PatchGap/SlabSU2.lean:391
  `uniformGap_two_fifths` (SU(2), beta <= 2/5); that the pull never lets go, which is the area law of Wilson's loops (the energy of two charges grows at
  least in proportion to their distance; that the lines bunch into a tube is not what is proved) -> Dec25/ToricCode/CentreArea.lean:78 `wilson_area_strong_su` (every
  N >= 2, 576 (1 - e^(-2 beta)) <= 1/2), from `wilson_area_strong_centre` in the same file. Each has its own coarseness; the area law's is the coarser, and there both hold
- in the limit the pull that never lets go, its tube and the mass are open -> open (README "What is open", 1); the grid drawn behind the tube, and the tube's outline, are a schematic drawing

**Changed from the last cut.** the painted field and the invented "one measured quantity" (0.98, 0.84, 0.795, 0.783) are gone; the field and the curve are now simulated. "Weaker at short distances" is shown on the simulated theory next to light, not as a textbook curve alone. Changed 27 December (script edit): beat 8 says up close and far away in turn; "strength" for the coupling. Brought up to date 26 December: what is proved on a coarse grid, and that only the limit is open. Refined 26 December: timed on the words; labels that only repeated the voice are gone; what is proved is shown on a grid that keeps being cut finer, apart from the simulated points, and what is open is written on the tube it is about.

## I.6 A whirl that pulls itself tight (`sec/p1_fluids.py`)

**The idea.** A whirl that pulls itself tight. Why a fluid might blow up: pull a tube of spinning water and it thins and spins faster; press the flow flat and there is nothing to pull; in space whirls pull on each other, so the spin can raise the rate at which it grows, and then infinitely many doublings can fit before one fixed moment. The viewer should leave knowing the loop, and why it can end in finite time.

**Voice.** Water swirls too. Leave it alone, with nobody stirring. Could it ever whip itself into an infinitely fast whirl, in a finite time? Take a tube of spinning water, and pull on its ends. The water inside has to go somewhere, so the tube gets thinner. And like a skater pulling in their arms, it spins faster. Now take a flow that is flat, like a soap film. There is no length to pull on. Each drop keeps the spin it started with, and the flow only carries it around. In open space, whirls pull on each other. Each one winds the other up and stretches it. A stretched whirl is thinner and spins faster, so close beside it the pull is harder. That is a loop: the faster it spins, the faster the spin grows. Ordinary growth doubles at a steady pace. It gets huge, but at any moment it is still finite. When the rate climbs along with the spin, each doubling can take half as long as the one before. Then all of them, infinitely many, fit in before one fixed moment. Friction fights back. The thinner the whirl, the faster it smears out, and under a steady pull from outside, the two call a truce. Levent Alpöge and Tristan Buckmaster claim that a perfectly smooth flow, left alone, can win that fight. Theirs collapses in repeats: the same picture again, smaller, every arm moved on to its neighbour's place, in less and less time. The file it rests on is public now, and still being checked. OpenAI has a second proof. Remember that loop. Light runs into it too. But first, look at all six, side by side.

**What rests on what.**

- A stretched tube of water keeps its volume and its circulation, so radius^2 * length and spin * radius^2 stay put: spin ~ length
  -> classical (Helmholtz, Kelvin; no friction); in the tree the line of vorticity is carried by the deformation, w = F w0
  (Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean, module docstring "What it says of a fluid")
- In a flat flow nothing can be pulled: the line across the plane does not move -> VortexStretch.lean:269 planar_line_fixed;
  each drop keeps its spin without friction (said on screen), and friction never raises the largest spin -> classical (2D vorticity equation, maximum principle)
- A flow with no strain stretches nothing -> VortexStretch.lean:259 norm_eq_of_antisymm (background, not spoken)
- A stretched whirl keeps its circulation, so far away its pull is unchanged; it is stronger only close by, where the core has shrunk -> classical
- Whirls pull on each other -> classical; the picture is computed: two thin vortex filaments under the regularised Biot-Savart law
- Steady growth, y' = c y, already feeds itself, at a fixed rate, and doubles in equal times; when the rate climbs with y, y' = y^2 doubles in halves of the time before and is infinite at 1/y(0)
  -> classical; Vendor/Whole/Dec25/PenroseFocusing/Focusing.lean:57 focusing is the bound. That a whirl feeds itself like y' = y^2 is a model
- Under a steady outside pull friction and stretching balance and the core keeps one width -> classical (Burgers' vortex, exact solution)
- A smooth flow with nobody stirring can collapse in finite time (not a small calm one: small smooth flows are known never to blow up, classical) -> two sources. (1) Alpoege and Buckmaster, 20 November 2026, paper in the version of 31 December; "the file it rests on" is the
  numerical certificate (README of github.com/tristanbuckmaster/navier-stokes, read 1 January 2027: the certificate is public since 31 December 2026 (1.4 TB, huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate), with the program that verifies it; they report a complete run that ended in PASS). "Still being checked": a second program, in Julia,
  had 514 of 866 conditions on 1 January 2027 (github.com/tristanbuckmaster/navier-stokes-certificate-julia). That the certificate satisfies its conditions is not part of their Lean. (2) "A second proof": OpenAI, Robust blowup in unforced 3D Navier-Stokes I to V, 28 December 2026
  (openai/math, family 388), independent of the first, with a Lean statement for every viscosity; named in the tree, their Lean not built here -> Vendor/Whole/Dec31/FluidBreakdown/FluidBreakdown.lean UnforcedBreakdown, breakdown_every_viscosity, not_navierStokesA_openai. No outside review of either was found.
  The tree itself proves no blow-up
- It repeats itself, smaller and turned: nineteen spiral arms, two wave patterns turning against each other by one arm spacing in each period of
  logarithmic time, lengths like the root of the time left -> their paper, section 1.1 and Appendix C (and arXiv:2612.09131, section 11): the arms end in nineteen vortices,
  the period is about 0.36, after half of it the field is turned by pi/19, half an arm spacing, and a half-turn about a level axis exchanges the two patterns;
  the symmetry is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean, a wave of m arms is `arms` there, and arms turned by half their spacing have the vortex's value 4 -> arms_half_spacing
- Light on the three-sphere has two hands too: one hand alone is a steady flow of a fluid on the three-sphere, and two hands of one frequency push each other, which no pressure holds
  -> Vendor/Whole/Jan01/LightVortex/SteadyLight.lean light_flow, hands_push (background, not spoken). That the two patterns of the collapse are those two hands is a likeness, not a theorem
- The picture of the arms -> illustration: a made-up field with exactly that symmetry, not their profile; that each repeat takes half the time of
  the one before is the drawing's choice (in theirs a period multiplies the time left by e^(-0.36), about 0.70, and lengths by about 0.84)

**Changed from the last cut.** the old picture was a flat swirl tightening, which is the one case where the spin cannot grow. Now the tube is in space, the flat case is shown to be the calm one, the finite time comes from the halving steps of the stairs, and the claimed collapse is drawn as what it is said to be, a picture that repeats inside itself; no engineered force (that is OpenAI's September result, a different construction). Refined 26 December: opens looking down the whirl of the section before and swings round to the tube; a magnifier on the last moment shows that the halving steps never run out; the claimed collapse now runs to the end of its sentence; ends as the sixth small picture of the next section. Brought up to date 1 January 2027: the certificate is public, OpenAI's second proof, the measured period, where the two patterns stand in the tree. The voice of beat 7 and its label are new words.

## I.7 The question (`sec/p1_question.py`)

**The idea.** The question: is there one mechanism underneath? Six live pictures from the sections before, and what they share. The viewer comes away with one observation that the rest of the video is about: each of these questions is about a whole thing (all the primes, every solution, a whole field, a whole flow), and each is measured one place at a time. So what matters is what the places owe each other. The six pictures shrink to rows of places; one place is pushed; the row turns into a beam on a pivot, which is where Part II starts.

**Voice.** So here they are: the primes, sums, sums of powers, points on curves, the strong force, and water. Six questions from corners of mathematics that hardly ever speak to each other, and six answers within a few weeks: five checked by machine, one still missing a file. Is that a coincidence? Look at how each one is asked. The primes come in one at a time. A sum of powers is taken apart prime by prime. A curve's points are counted at each prime in turn. The force is built up from one little square at a time, and a flow is followed parcel by parcel. What we want to know is always about the whole thing. What we can measure is always one place at a time. So the real question is what the places owe each other. If something changes at one of them, what has to give at the others? That turns out to be what the proofs are about. Let's open them.

**What rests on what.**

- the zeros of zeta, the staircase and the prime sums are built one prime at a time (the Euler product, the explicit formula) -> classical
- abc and Beal are statements about the primes dividing each term -> classical
- the L-function of a curve is a product over primes of local counts -> classical; `order_curveL_eq_finrank` for the rank
- Yang–Mills on a lattice is a product of one weight per little square -> classical (Wilson)
- a flow follows each parcel of fluid along its path -> classical
- that the places of a number must balance is the product formula -> classical, shown in `p2_balance`
- the rows of places are a drawing of the idea, not data -> schematic drawing
- six answers in under eight weeks (28 October to 19 December 2026); five of them written out as proofs that a computer checked -> CLAUDE.md, and the dates and sources
  in p1_burst; the sixth, the fluid, rests on a certificate that is public since 31 December 2026 and still being checked by a second program; OpenAI has a second proof, 28 December 2026 -> p1_fluids

**Changed from the last cut.** the ring of six icons with threads and a question mark asserted a link and showed nothing; now the six moving pictures themselves come back, and the shared shape is drawn out of them. Changed 27 December (script edit): six are counted, so six are named. Refined 26 December: timed on the words; six places to a row, large enough to read on a phone; the row being spoken of is the one that is lit; starts on the six frames the section before ends on.


---

# Part II · How they were proved

## II.1 Why the seesaw is always level (`sec/p2_balance.py`)

**The idea.** The balance: why a number's sizes, measured one place at a time, always cancel. A fraction is a set of prime beads. Its ordinary size is all the beads in one heap; its size at a prime is that prime's beads, read backwards, on that prime's own peg. So the two arms of the seesaw carry the same beads, and it is level for a reason the viewer can see. Then the use: a whole number that is very divisible has to be big, so one that is very divisible and small cannot exist.

**Voice.** Most of the proofs ahead finish the same way: on a balance that has to come out level. So first, let's see why it always does. Take a fraction, and break it into primes. Each prime is a bead, and a bigger prime is a heavier bead. The ones underneath divide, so they're balloons. They lift. Its ordinary size is all of those beads in one heap. Multiplying numbers just piles up their weights. But there's another way to measure a number, one for each prime. The prime five sees only fives. And it reads them backwards: the more fives in a number, the smaller it counts. Backwards means they go on the other arm. So every prime gets its own peg, and takes its own beads. Now look at the two sides. They're the same beads. One side is a heap, the other is sorted. That's the whole reason it's level. Change the number however you like, and the new bead lands on both sides at once. You can't touch one prime without something else giving. Here's how a proof uses that. Suppose something impossible existed, and out of it you could build a whole number, not zero, that's divisible by far too much, and yet is small. Small means there's no room for the beads it needs. One arm is loaded, the other can't answer, and the beam can't level. So there was no such number, and the impossible thing never existed. All the craft is in building that number. It starts with a code.

**What rests on what.**

- log N is the sum over primes of v_p(N) log p: a number's ordinary size is its prime beads added up
  -> Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean: log_eq_sum_localDeg
- the size of x at p is p^(-v_p(x)): each factor p makes it p times smaller there -> classical (Mathlib padicNorm);
  OneSitePrice.lean: log_padic_int
- the product of all the sizes of a nonzero x is one -> Mathlib NumberTheory/NumberField/ProductFormula.lean: prod_abs_eq_one
- a nonzero whole number divisible by p^m_p at each p of a set has sum m_p log p <= log |N|: too divisible and too small is zero
  -> RH.StepanovM5.sum_mult_log_le_log_abs, Vendor/Whole/Dec12/OpenaiErh/OneSitePrice.lean: total_drop_le, levelZ_price
- the number-theory proofs ahead (ERH, abc, Beal, the rank, GRH) each close on a balance over all places
  -> dag/plans/2026-12-25_big_picture.md 3.3 (table of the balances, with their Lean names)
- the bead weights, the heights of the arms and the tilt are computed: a bead weighs log p, the tilt is the sum of what has landed;
  a balloon (a prime underneath) counts minus log p
- the red number is a schematic drawing: no particular proof's number; the dashed beads are the ones its other arm would need and has no room for
- the word at the end, 10010110, is a word of the extended Hamming code (every face of the cube even) -> checked in p2_code, which starts from it
Changed 27 December (script edit): room to breathe after beats 5, 6 and 8.

**Changed from the last cut.** the bars that happened to add to zero are replaced by the beads themselves, landing on both arms; the use in a proof (a number too divisible and too small) is shown instead of asserted.

## II.2 A code is a stencil (`sec/p2_code.py`)

**The idea.** A code is a stencil: throw points of a grid away by a rule, and the ones that stay have more room. One idea carries the section. Keep only the grid points whose coordinates pass a parity rule; the survivors are further apart, so the balls on them can grow. What is lost (fewer balls) against what is won (bigger balls) is a tie in the plane, a win in space, and a bigger win the higher the dimension and the better the rule. The gauge on the right measures exactly that, in every scene. The rule for eight dimensions is seen on a cube (every face even), the one for twenty-four fails in one place (two steps along an axis), and one step at the prime two mends it. The viewer should leave knowing why a code makes a dense lattice, and what "a step" does.

**Voice.** How do you pack tightly in a space nobody can picture? Start with a grid, a ball on every point, and cut a stencil: keep a point only if its coordinates add up to an even number. The ones that stay have more room, so they grow. In the plane it's a tie: half as many balls, each twice the size. In space, the same rule wins. Half of them go, the rest nearly triple in volume, and there's the grocer's pile of oranges. Higher up you need a finer stencil, and it grows out of one bit. Take a little table of signs. Copy it across, and down, and flip the signs in the corner. Then again. Every row after the first paints half the corners of a cube. In eight dimensions, write the coordinates on the corners of a cube. Every face must add up to an even number. One odd corner spoils three faces. It takes four to pass. So whatever passes is far apart. Here are the shortest points of that grid, and here is what gets through: E eight, the tightest packing there is in eight dimensions. In twenty-four, there's a longer stencil, the Golay code. Its patterns have no odd places, or at least eight. But it has a blind spot. Two steps along one axis: nothing is odd, so it passes. Forty-eight short arrows are left. One more step, at the prime two. Make the coordinates add up to a multiple of four, and all forty-eight go at once. Then new points move in, halfway between the old. Nothing short is left, so the balls grow again. That's the Leech lattice, the tightest packing in twenty-four dimensions. Throw out half, bring in half, at one prime. Remember that move. Next, the proofs take this box of signs and give it legs.

**What rests on what.**

- plane: the even-sum points are half of the grid, sqrt 2 further apart: half the balls, twice the area each -> computed here, classical;
  the numbers on the balls are x + y, and the stencil's holes stand exactly over the even ones
- space: the even-sum points are the cannonball (face-centred cubic) stacking; ball volume times 2 sqrt 2 = 2.83 -> computed, classical
- the sign table of one bit, doubled three times, and its rows (with their opposites) as the extended Hamming code
  -> Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean: code_eq_tpow, code_rows, code_succ; one doubling = a copy across, both copied down, the
  corner copy with its signs flipped (code_succ); a row's minus signs are the corners it paints, joined by lines
- E8 = the integer vectors on the corners of a cube whose six faces have even sums
  -> Vendor/Whole/Dec24/InversionPath/FourCorners.lean:274 e8_cube_faces
- a passing pattern of odd corners has at least four (one odd corner spoils three faces; adding the others one by one spoils four, three,
  none) -> counted on screen by the code; the 16 words counted here;
  weight 4: CodeDescent.lean RMc_minWeight, lam_norm_ge
- 240 shortest vectors survive (of the 1136 grid vectors of that length and the 576 shorter ones) -> CodeDescent.lean:1108
  units_tower; the 1712 grid vectors are listed and tested here; the picture is the projection to E8's Coxeter plane
- nothing in eight dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/Viazovska.lean:61 spherePackingConstant_eight
- the Golay code has no pattern with fewer than eight odd places -> Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean golayLeech_wcount
- its lattice keeps exactly 48 short vectors, two steps along an axis -> LeechLattice.lean:772 constrA_golayLeech_roots; Dec14/CodeLadder/CodeLadder.lean:920 norm4_iff
- a sum divisible by four removes all 48 (their sum is 2 or -2) -> LeechLattice.lean:781 leechHalf_no_roots
- keep that half, add the points halfway along (-3, 1, ..., 1): that is the Leech lattice, a neighbour step at two
  -> Vendor/Whole/Dec24/PlaneJoins/LeechPlane.lean:115 leechQ_eq_neighbour; leechQ_min:199 (nothing short)
- 196560 nearest points in the end (98256 kept, 98304 new) -> counted here from the 4096 code words; LeechLattice.lean:1408 leechMin_ncard
- the balls then grow by sqrt 2, 4096 times the volume -> Vendor/Whole/Dec24/PackingJoins/NiemeierKissing.lean:120 niemeierPacking_density
- nothing in twenty-four dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/LeechOptimal.lean:72 spherePackingConstant_twentyFour
- the gauge: fullness against the plain grid = (points kept) x (growth of the ball) -> computed: 1, 1.41, 16, 4096, 16777216
- in the twenty-four dimensional picture the distance from the centre is the true length; the direction is a flat projection (it turns slowly,
  and that means nothing), and the crowded ring is a sample -> schematic drawing, said on screen; the neighbours' balls drawn as circles are a few
  of them, at the true distance

**Changed from the last cut.** the code was a list of facts beside a matrix; now it is the rule that picks the points. The Golay code was shown as if it gave the Leech lattice by itself: its lattice still has 48 short vectors, and the step at two is what removes them. Refined: a real stencil slides over the grid; the table is copied and flipped as it is said; faces are added up one by one; every timing hangs on a word.

## II.3 Tables pinned to the plane (`sec/p2_tensor.py`)

**The idea.** Tables pinned to the plane: a tensor is a relation between far-apart points. A table of numbers has legs, one for each index. Pin the legs of the identity table to two points and the table is a wire: a demand that two distant places hold the same letter. The code of the last section needs no wires at all: it is one small sign tile at each point, so it is free however far the points are moved apart. What does cost something is agreement at a distance, and the test case is two thick wires joining opposite corners of a square. The viewer should leave knowing WHY the crossing cannot be faked by one network of wires along the sides (each corner has only so many strands to share out, so one of the two cuts runs short), that many fakes added together need exponentially many copies, that a fair price must therefore charge the crossing more, and that the flat plane comes out of this.

**Voice.** How can a ruler say anything about prime numbers? First you need something made of numbers that also has a shape. Take a table. Its two sides are its legs. Choose a row on one leg, a column on the other, and read off the entry. This table says one only when the two letters match. So pin its legs to two distant points. The table has become a wire: a demand that two far-off places agree. Join two wires, and add up over every letter the middle could hold. Only one lets both ends agree, so the middle drops out, and you have one longer wire. Now our code. Its big table of signs looks tangled, but it is one small tile at each point. Every bit is handled where it stands. So the code is free, however far apart the points are. What does cost something is agreement at a distance. Here are two thick wires, joining opposite corners of a square. They have to cross. Could you fake that with wires along the sides? Slice the square. The crossing sends everything through, whichever way you cut. But give each corner no more strands than the crossing had, and it must share them out, so what one cut gains, the other loses. Add up many fakes and you can repair the damage. But as the wires thicken, the number you need explodes. These proofs grow out of that theorem. So put prices on tables. A price is fair if, whenever a few tables add up to a thing, it charges the thing no more than the dearest of them. And whenever a few won't do, some fair price does charge it more. So some fair price charges more for the crossing than for any of its fakes. On a tree, the diagonals would share the trunk with two of the sides, and cost no more. So the trunk has to open into a sheet, and out comes a price whose distances are those of the flat plane.

**What rests on what.**

- a wire is the identity table, 1 where the two letters agree and 0 elsewhere -> Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Tensor
  (`wire`, `Layout.wire`); Alpöge's version is `w472680` (Ports/AlpogeZeros/AlpogeZeros/P/M64375.lean)
- joining two wires sums over the middle letter and leaves one wire (identity times identity) -> classical
- the code's sign table is the product of one 2 x 2 tile per bit -> Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean:43 `code_eq_tpow`
- each tile sits at its own point, no wire between points ("pure") -> CodeTensor.lean:55 `code_pure`
- a tensor made of such local pieces, entries of size at most 1, costs nothing in the plane price -> Ports/OpenaiErh/OAI/NumberTheory/
  ExtendedRiemannHypothesis/Price/Basic.lean:166 `val_pure_le_zero`, with `val_nonneg` (used together in
  Vendor/Whole/Dec25/PictureJoins/PriceMap.lean `priceVal_onePoint`)
- applying the code never raises a price; at every odd prime it leaves every price as it was -> CodeTensor.lean `price_walsh_le`,
  `price_walsh_eq_of_v_two`
- the crossing is the table with entry 1 where x0 = x2 and x1 = x3, letters of N bits at the four corners -> Ports/AlpogeZeros/AlpogeZeros/
  P/M32970.lean:11 `w747749`; OpenAI's is the same array, Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean:70
- a fake is a table at each corner and wires along the four sides, p bits on one pair of opposite sides and N - p on the other,
  so no corner has more strands than in the crossing (the budget is part of the statement: `width : u + v <= w`, PatchCrossing.lean:43) ->
  M32970.lean:14 `w737099`; PatchCrossing.lean:40 `Term` (u + v <= w)
- both wires of the crossing pass through either cut (rank 2^(2N)), the fake sends at most 2p through one cut and 2(N - p) through the
  other -> classical (rank of a flattening), drawn from p; checked on small cases
- a sum of fakes approximating the crossing needs more than 2^(d N) of them, for some d > 0 and infinitely many N -> `w423685 : w026558`
  (Ports/AlpogeZeros/AlpogeZeros/P/M91195.lean:9) and OpenAI's `NoCrossing` (PatchCrossing.lean:80, proved as `noCrossing` in
  ExtendedRiemannHypothesis/Price/TensorHeight.lean)
- the count of copies on screen, 2^((sqrt 2 - 1) N) rounded up, is a lower bound for EXACT sums over the rationals; it follows from the price
  laws (crossing 2 sqrt 2 N, each fake at most 2N, J copies add at most width times log J with width 2: Alpöge's `w375358`,
  M11015.lean) -> derived here, labelled "exact sums"; the theorem's own d is not named, and also covers approximate sums
- what "fair" says in beat 9 is the law for sums, `IsPrice.sup` with `IsPrice.mono` (Separation.lean:29: a sum of a few things costs at most the dearest); a price
  in the sense of the proof also adds up over tables set side by side (`IsPrice.mul`), which is not said. The three tables on screen really add up to the fourth
  (computed); their bars are schematic
- if thick copies of x are sums of few fakes made from y, no fair price charges x more than y -> `IsPrice.mono` (Transcendence/Tensor/Tropical/
  Separation.lean:29, with `Tx`, Trajectory.lean:146); if they are not, some fair price charges x more -> `Stable.compare` (Trajectory.lean:277), read
  backwards; for one exact fake that would be false (Separation.lean:431 weak_separate gives no strict inequality);
  fair prices as such always exist (the zero price, `isPrice_zero`, Separation.lean:129)
- a fair price that tells the crossing from the sides exists because the crossing cannot be faked: if every price let them pass for each
  other, there would be a cheap fake -> `w404808` and `w026558.w481863 : w026558 -> w219943` (P/M84683.lean:24, 75), `w219943` (P/M64375.lean:168:
  the two diagonals together cost more than either pair of opposite sides); OpenAI's `Square.tx`, `Square.crossingRule`, `nonTree`
  (Transcendence/Tensor/Tropical/Crossing.lean). The other direction is the price laws, `w457423` (P/M37296.lean)
- on a tree the crossing costs no more than the dearer pair of sides (the four-point condition) -> `NonTree`, WireGeometry/Defs.lean; classical;
  on the tree drawn the two lengths are equal, computed
- one price that is not tree-like gives prices whose distances are those of the flat plane -> `MetricResults.plane` (WireGeometry/Defs.lean,
  proved as `MetricResults.assemblyStep`); Alpöge: `w219943.w284285` (P/M16933.lean:14)
- the trunk opening into a rectangle is the tight span of four points; for the unit square its sides are sqrt 2 - 1 -> classical

**Changed from the last cut.** "at the prime two it costs one small notch per bit" was wrong (the price can only DROP there, by at most one bit per point, `price_walsh_two_adic`); that line is gone. The node-and-legs diagram is replaced by a table that turns into a wire; the code is shown as the product of its tiles, and free; the crossing and its cuts are new. Changed 27 December (script edit): what a fair price is, said before it is used, with a picture of its own: a few tables, their sum, and a bar that stops at the dearest. Refined: the sentence about fair prices is split in two steps; beads run along the strands to show what a cut lets through; the count of fakes keeps growing to the end; every timing hangs on a word.

## II.4 What agreement costs (`sec/p2_price.py`)

**The idea.** What agreement costs, and the mirror that proves Riemann. In the flat price a cluster that must agree costs its average reach, the rubber band around it, so a point inside the band is free. The proof's trick is to make such a point expensive. Hold a long list at points above a line, shuffle it, let only points below the line know the shuffle, and show the shuffled list at a point inside the band. For the price that point lies on a second sheet of the plane, glued to the first only where the shuffle is known. The price is at least what it is with the sheets swung fully open, and then the second sheet's upper half is the mirror image of the first: the free point is on the far side, and the band must stretch. Every entry pays that toll, and pays it again for each digit it is read to, so the price per entry has no limit; an excess of primes, which a zero off the line would cause, puts a ceiling on it. The viewer should leave having SEEN why the cost has no limit, and what a counterexample would cap.

**Voice.** So in the flat price, a wire costs its length. A cluster that must agree costs its average reach, on the same scale. Turn a straight edge all the way round it: how far out it stands is the reach, and the edges wrap it like a rubber band. A point inside costs nothing more. Now the trick that proves Riemann. Take a long list of numbers, and hold a copy at each of these points, above a line. Now shuffle it, and tell only the points below the line how. Then ask to see the shuffled list at one more point, here, inside the band. Inside the band, it ought to be free. But the copies above are in the old order, and nothing up there can match them with the new one. So for the price, the new point lies on a second sheet, joined to the first only where the shuffle is known. Swing that sheet as far open as it goes. The true price is at least what you'd pay then. Its upper half lies flat, as a mirror image, and the point that looked free is on the far side. The band has to stretch. That stretch is a toll on every entry of the list. Read each entry to more digits, and every new digit pays the toll again. So the price per entry climbs past any limit. But primes can set a limit. A whole number divisible by more than its size can only be zero. With the right price, tables obey the same rule, with cheap in place of zero. Normally, the primes in a stretch just balance the size of one entry. A zero off the line would, again and again, crowd a few more into a stretch. The beam tips, and the price per entry gets a ceiling. A ceiling from the primes, no limit in the plane. Both can't hold. So there is no such zero. An endless supply of bad abc triples, bad by a fixed margin, breaks the same way. Far enough out, they'd let you hide one marked copy in a pile, as big as you need, for one fixed fee. But three corners must agree on where it sits, and what the plane charges for that grows with the pile. In the end it passes the fee, and the cost of looking. One price, under Riemann, under abc, under questions about e and pi. And a second proof arrives at the same charge.

**What rests on what.** (ERH/ = Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/, Tr/ = .../NumberTheory/Transcendence/, ABC/ = .../NumberTheory/ABC/)

- a cluster sharing one letter costs its width: the mean reach, up to a fixed factor half the length of the band -> `Flat.width`
  (Tr/Tensor/Flat/Defs.lean), `val_shared` (ERH/Price/Sum.lean:113), `width_eq_angular` (ERH/Angular/Width.lean), `width_eq_w844658`
  (Vendor/Whole/Dec25/PictureJoins/PlaneWidth.lean:163), Cauchy's formula (classical). A point inside the band adds nothing -> classical
- the set-up: the list b on the holdings K1, the shuffle on the controls S, the shuffled list shown at (-1, 1) -> `baseView`, `permuted`,
  `MirrorBound` (ERH/Reflection/Mirror/Spec.lean); S lies in the closed lower half-plane and has two points of the axis on either side of
  the holdings -> `MirrorData` (Mirror/Data.lean). The holdings drawn satisfy its conditions (upper half-plane, `zero_cone`)
- the copies above are in the old order and cannot be matched with the new one: `baseView` gives the points of K1 the list alone and the points of S the shuffle
  alone; the order drawn moves every entry, so that no place agrees -> an example (`SHUF`); the framed outlines at the new point are the list asked for, not held
- two copies of the plane glued along S -> `Pages` (Mirror/Pages.lean); the shuffled copy is priced on the second page -> `Twist.double`,
  `Twist.statement` (Mirror/TwistMain.lean), `sites` in Mirror/Bound.lean
- the true price is at least the price of a fitted one in which the two copies of the point (0, 1) are 2 apart, the most the axis allows ->
  `unfold_pages : UnfoldPages` (Mirror/FitUnfoldProof.lean); used in `lower`, Mirror/Bound.lean
- once they are 2 apart the two upper halves form one flat strip, the second reflected in the axis -> `strip_chart` (Mirror/Strip.lean); so the
  new point sits at (-1, -1) -> `reflected`, `mixed_le` (Mirror/Cross.lean)
- the extra cost per entry of the list is at least (the integral of P1 - P0 over the cone 0 < P0 < P1, minus 5/T) times log q ->
  `mirrorBound` (Mirror/Main.lean); the integral is (sqrt 2 - 1)/2 = 0.207 (computed). The band on screen, before and after, is computed:
  4.225 and 4.778 for the holdings drawn. The coloured chips are the list where it is held or shown, the small crossing strands the shuffle
  where it is known; the red wires that break are the picture of `S` being the only place that knows it
- the swinging sheets in three dimensions -> schematic drawing of the end state, which is exact; three half-planes on one axis
- the toll is per entry, for lists long enough (`n` eventually) -> `MirrorBound`, Mirror/Spec.lean:36
- the price that grows is the price per entry (`gain` divides by the number of entries, ERH/Comparison/Gain.lean:62), as each entry is read to
  more digits; a longer list changes nothing. Every digit pays again -> the pulse uses the mirror for each digit (`digits`, ERH/Resonance/Integration/Digits.lean:224), and the gain
  telescopes: `quota` rises by a fixed amount per digit, less shrinking losses (ERH/DigitSum/Invariant.lean:34), `Attainable.step` (DigitSum/Successor.lean)
- no limit -> `gainLowerBound : GainLowerBound` (ERH/Comparison/UnboundedGain.lean, Gain.lean)
- "primes can set a limit": only when there are too many of them, as beat 6 says; without a zero off the line there is no ceiling, so not "the primes set a limit"
- a whole number divisible by prime powers whose product exceeds its size is zero -> `total_drop_le` (Vendor/Whole/Dec12/OpenaiErh/
  OneSitePrice.lean:107), classical; the same with "cheap" for "zero", for the price that `exists_price` provides -> `ColdPrice.height` (ERH/Price/Height/Spec.lean, stated through high
  powers of the tensor), `Menu` (ABC/HeightPrice/Spec.lean), Alpöge's `w039973.liouville` (Ports/AlpogeZeros/AlpogeZeros/P/M82827.lean)
- normally the primes of a stretch balance the size of one entry (`Admissible.height`, ERH/Comparison/Gain.lean, is a bound for each entry): the main terms cancel exactly, and the excess tips them -> `seed_surplus`
  (ERH/Activation/High/Seed.lean:144, field `enough`), read in intake/raw/plans_2026-12-12/openai_erh/reading/ARITHMETIC_BOUND_B_high_excess.md
- a zero off the line gives a class of primes in excess at arbitrarily large scales -> `PrimeTarget` (ERH/Primes/Target.lean)
- with that excess the price has a ceiling (5 per entry of the list) -> `arithmeticBound` (ERH/Activation/Theorem.lean:109)
- ceiling against no limit: contradiction -> `critical_line_of_comparison` (ERH/Comparison/CriticalLine.lean)
- the primes on the beam, their extra ones, and the heights of the price column -> schematic drawing (said on screen)
- abc is about an endless supply of triples bad by a fixed margin: a long enough list of them, far enough out and well spaced, cannot exist ->
  `Forbidden` (ABC/Rational/ListBound.lean:55), `reduction` (ABC/Rational/Reduction.lean); single bad triples do exist, as the one on screen
- the triples that run past are the coprime a + b = c up to 700 with c above the product of their primes, computed; the fixed margin of the proof
  is a stronger condition, on an endless list
- their saving lets one marked copy hide among m copies for a fee that does not depend on m -> `MarkedBound`, `markingCost` (ABC/Cost/
  MarkedSpec.lean), through `Menu`; for every m up to a size (`Scale.mstar`) that is fixed before the triples are chosen: hence "as big as you need", not "however big"; the plane charges for its position, known at three corners A, M, T, their width times log m -> `focus`,
  `Activation` (ABC/Cost/FocusSpec.lean), `Final.mismatch` (FinalNumbers.lean); together `price_jump`, `no_transport` (ABC/Cost/Main.lean). The
  cost of looking (`dist A T * log m` and the test's error, FocusSpec.lean) grows with the pile too, but more slowly than the plane's charge. The heights of the bars are schematic; the triple shown, 2 + 3^10 * 109 = 23^5, is real
- Riemann and abc call on one existence theorem for the price -> `Price.Height.exists_price`, `HeightPrice.exists_price`, both through
  `heightObstruction` (ERH/Price/TensorHeight.lean:47); the flat prices were set up for e and pi -> comment in Tr/Tensor/Flat/Defs.lean. The proofs
  about e and pi are not on disk, only their statements and this shared price
Left out: the fan of angular sectors that splits a value (ERH/Reflection/Fan), the pulse that makes the shuffle out of multiplications
(ERH/Resonance), the cone of directions that is read (ERH/Comparison/Aperture.lean). The proof runs over every number field and a class of primes, not only
over the rationals.

**Changed from the last cut.** "the price balances at every place" is an inequality (`ColdPrice.ProductFormulaAt`), and "Riemann, abc and transcendence are one call" now shows what the call is for: the mirror and the ceiling are new, the list of three laws has moved to the next section. Changed 27 December (script edit; this was the chapter nobody could follow by ear): beats 1 to 5 and 8 in plainer words, and their pictures with them. The entries of the list are seen to change places; who is told and who is not is written beside the line; the old order and the new are held against each other; every digit's toll is carried from its sheet to the price; one marked copy keeps its place while the pile grows round it, and the plane's charge passes first the fee, then the cost of looking. Refined: "reach" is explained while the edge turns; the copies of the list and of the shuffle are seen going to their points; the marked copy's place is said the way it is drawn (three corners must agree on it); every timing hangs on a word.

## II.5 The same charge, found twice (`sec/p2_alpoge.py`)

**The idea.** The same charge from the other side: half the rubber band is the average reach, and shadows show why. Alpöge's proof starts from the same crossing, and what it charges a cluster comes out as half the length of the band around it. The reach one way plus the reach the other way is the cluster's shadow; the band throws the same shadow, and its pieces cover that shadow twice, front and back. Every straight piece throws the same wave of shadow as the light turns, scaled by its length. Slide the waves into step and they stack to the band itself, laid out straight and halved. The viewer should leave knowing WHY the two pictures give one number (Cauchy's formula), what has and has not been joined between the two proofs, and where Alpöge's goes next.

**Voice.** There's another proof, by Levent Alpöge, an anonymous collaborator and Claude, and its engine starts from the same crossing. What it charges for a cluster comes out as half the length of the rubber band. Why should that be the average reach? Think of shadows. The reach one way, plus the reach the other way, is the cluster's shadow. And the band throws exactly the same one. Now take the band apart into its straight pieces. As the light turns, each piece's shadow swells and shrinks in the same rhythm. Only its length and its starting moment are its own. Over a whole turn, the starting moment can't matter. So slide the waves into step. They stack up to the band itself, laid out straight and cut in half. Two pictures, one number. That picture is a classical theorem. What the project has checked by machine is that both proofs charge the same average reach. And any price of OpenAI's flat kind, on tables of fractions, obeys Alpöge's rules. Stretch the plane, and the cost stretches. Let go of a point, and it can only fall. The way back is still unwritten. From there Alpöge's proof goes its own way, to a lattice measured at every prime and at infinity. What it gives up at all the primes together is never more than its ordinary size. The same engine also proved a conjecture of Emil Artin's that had stood for a century. So, two proofs that share a crossing, and charge a cluster the same. The next one, which also goes back to Alpöge, has no price at all. It weighs the lattices themselves.

**What rests on what.**

- another proof, by Levent Alpöge, an anonymous collaborator and Claude (not "the second": the one of the next section came before both) -> ATTRIBUTION.md; the GRH proof of the next section is a rewriting of
  Alpöge's Lean proof -> Ports/GrhCompact/NOTICE
- it starts from the crossing that no small sum of side networks can imitate -> `w423685 : w026558` (Ports/AlpogeZeros/AlpogeZeros/P/
  M91195.lean:9, M32970.lean:28); every one of its target theorems reaches it, 1,733 modules under all 56 -> dag/plans/2026-12-25_big_picture.md section 2 ("One engine under all of it"). What it shares
  with OpenAI's proof is the crossing and the charge, not the rest of the machine: so "its engine starts from the same crossing"
- that engine also proved Emil Artin's conjecture of 1923, that his L-functions have no poles -> Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean:51
  `artinHolomorphy` (every irreducible representation other than the trivial one, every Galois extension of number fields), a target of project-zeros; the year -> classical
- its price of a shared letter is `w844658` times log M -> `w383758` (P/M11015.lean); `w844658` is DEFINED as half the reach added over the angle
  (P/M82827.lean:25). So both proofs charge an average reach, and that the two averages (over a Gaussian, over the angle) are one number is
  machine-checked -> `width_eq_w844658`, Vendor/Whole/Dec25/PictureJoins/PlaneWidth.lean:163, with `w830936_shared_eq_label_cost`
- the added reach is half the length of the band -> Cauchy's formula, classical, not machine-checked here; it is what the picture shows
- shadow = reach one way + reach the other way = half the sum of the pieces' shadows -> classical; checked at every frame by construction
- in beat 4 both arms turn together and each bar is half of the reach added up so far, computed; that the two charges are one number is the checked
  statement `width_eq_w844658` above (label: checked)
- the number on screen, 4.7688, is computed twice: from the lengths of the pieces, and from the reach in closed form over the arc of
  directions in which each point is the outermost (they agree to 15 digits)
- every price of the first kind over the rationals obeys the rules of the second -> `toFlat`, with `toV412880` (Vendor/Whole/Dec25/PictureJoins/
  PriceMap.lean); the converse map is not written, because Alpöge's sum rule is weaker (same file, docstring) -> open
- stretching the plane scales the cost -> `ColdPrice.hom`, `toFlat_homogeneous`; letting go of a point never raises it -> `mono_kernel`,
  `priceVal_mono` (PriceMap.lean); the bars on both sides are half the band, computed
- the proof measures a lattice over the rationals at every prime and at infinity -> `v827334` (P/M17294.lean); what is given up at the primes, weighed
  by their logarithms, is at most the size at infinity -> `w988133.star` (P/M64137.lean:179)
- the gauges and the beam in that beat -> schematic drawing (said on screen)

**Changed from the last cut.** 4.7690 against 4.7688 was integration error, both are 4.7688; the "same number" is now explained by a classical theorem, and not claimed as checked; "two proofs running on the same engine" is replaced by what is proved (same starting crossing, same width, one-way map between the prices). Brought up to date 26 December: "another proof", not a second one; Artin's conjecture, as a line from the year it was asked, the way the opening draws them. Refined: the cluster of the last section turns into the crossing and back; the long beat about what is checked is two beats, each with its own motion.

## II.6 GRH: a volume pinned from both sides (`sec/p2_grh.py`)

**The idea.** The generalised Riemann hypothesis: a surplus of one kind of prime, multiplied by the square root of links and turned into a lattice too small to exist. The viewer should come away with the mechanism: whole numbers hold a volume up and dividing out primes pushes it down; at each link of the proof's chain the numbers grow like a factorial (every prime once) and the primes of one kind divide back out twice over; so the race between the two kinds is what is left, once per link, and a zero off the line would press the volume's ceiling through its floor. The proof, last step first (N = `Ports/GrhCompact/New`): 1. A zero rho right of the line is a pole of the transform of R(e^v), R = the weighted count of the non-split primes in one class less its expected value; so R(x) > x^(beta - 1) for arbitrarily large x, for every beta in (1/2, Re rho) -> N/Endgame/PrimeError.lean `primeError`, `isPolar_primeError`; Lib/Analytic/Landau/PolarLandau.lean `IsPolar.landau`; N/Endgame/OneSidedCriterion.lean `entireL_ne_zero_of_primeError_le`. 2. R enters m times. In each of the m theta lifts of the definite chain the values are jets (Taylor coefficients) of theta functions of order about a: at infinity their square is of size a! (`Data.jetSize`), and at every prime p that does not split it is divisible by p to about 2a/p (N/Curve/LiveSum.lean `localAsk`, `gain`; N/Curve/JetDivisibility.lean); log a! has every prime power once, the depth has the non-split ones twice, and the difference is the main amount less R -> N/Columns/LocalStatement.lean `weylNormSq_Bmu_le`, `exists_indexDvd_Bmu_divisible`; gains add along the chain, N/Columns/ChainValuation.lean `gaugeLe_chain`; `Data.remainder_eq`. 3. Ceiling: divided by those primes, nearly a basis of the rows (forms on an indefinite unitary group) is integral with small index at every prime and of covolume at most exp(n (h - m R + small)) at infinity -> N/Endgame/ShortAndEnough.lean `short_forms`, `enough_forms`, `heightPerRow_le`; N/Endgame/LongForms.lean `exists_family_covolumeSq_le`; the link between the two chains is N/Seesaw/SeesawTheorem.lean `Data.seesaw`. 4. Floor: the volume z(theta) of the other chain is a product of m single-lift volumes; with a twist theta chosen for each prime, 1 is written as (z(theta)/z(1))^2 times (z(1)^2/z(theta)^2), of heights at most 2 (V + 2 delta + small) and 2 D (small - h) -> N/Rows/RowVolume.lean `volume_iota_eq_prod_liftVolume`, N/Rows/LiftVolumeHeight.lean `heightLe_liftVolume_ratio`, N/Heights/OneDeterminant.lean `one_determinant`, N/Endgame/LongForms.lean `integral_forms_long`. 5. The number 1 has height >= 0 (product formula: its sizes at infinity and at all the primes cannot add up to less than nothing), so h <= h - m R + small, that is m R <= small with m >= sqrt(x), against 1 -> N/Heights/Heights.lean `HeightLe.nonneg`, `log_product_formula`; N/Main.lean `star_inequality`, `eventually_primeError_le_rpow`, `New.grh`.

**Voice.** Of these three proofs, this one came first, in November. Take the square grid. Some primes are the squared length of an arrow in it. The others never are. Do the two kinds stay level? That race has zeros of its own. Put a pair off their line, and the primes no arrow reaches run up a surplus, again and again, far beyond the square root. The proof turns that surplus into something impossible. On a grid of whole numbers, two arrows that don't line up always span at least one tile. If a prime divides every entry, divide it out: the patch shrinks, and stays on the grid. So primes push a volume down, and whole numbers hold it up. The proof does this in a vast number of dimensions, and reaches one lattice by two roads: one through round spaces, one through a saddle that unbends, link by link, until it's round. Look at one link of the round road. The numbers in it grow like a factorial, where every prime has its share. What divides back out has none of the gold, and the blue primes' share twice over. If the two kinds are level, that cancels. If blue is ahead, each link comes out a hair too small. There are about as many links as the square root of how far you count, and every one lowers the ceiling on the volume. The saddle road gives the floor. With every zero on its line, there's room between the two. With a stray pair, the ceiling falls through. No lattice fits in there, so there's no stray pair, however you sort the primes by remainder. That's the generalised Riemann hypothesis, and it's proved. So in the race we began with, neither kind ever leads by much more than the square root. From link to link, the lattice moves by at most a single step at any one prime. Keep that step in mind: part three is about it. Next, the same weighing, done with flags.

**What rests on what.** of the picture

- "Of these three proofs, this one came first, in November": the three are this one, OpenAI's and that of Alpöge, an anonymous collaborator and Claude (the two sections
  before). Alpöge's Lean proof of this theorem: 20 November 2026 -> p1_burst; Ports/GrhCompact/NOTICE (the port is a rewriting of it, its five main statements unchanged);
  the other two were out on 7 December (Alpöge and others) and 12 December (OpenAI) -> math.mit.edu/~drew (alpoge-anon-claude, erh)
- In the race neither kind leads by much more than the square root: "much more" is a constant times log squared -> Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean:462
  `psiAP_bound_uniform` (one constant for every modulus), Dec26/NFExplicit/VonKochTests.lean:61 `prime_race_four` (the race on screen, primes counted by their
  logarithm, their powers with them); the factor is written on the corridor.
  The curve drawn, here as in beat 1, is not the bare lead but the smoothed surplus the proof uses, R(x) sqrt(x): each prime power n weighed by 1/n - 1/x, blue less gold
- A prime 4k + 1 is the squared length of an arrow of the square grid, a prime 4k + 3 never is -> classical (Fermat). 2 is left out: it is
  reached and belongs to neither class. The proof's kinds are the primes that split or do not split in Q(sqrt(-d)), d a prime 7 mod 8, within a
  class mod N0; the square grid (d = 4) is the picture's stand-in. Blue = no arrow reaches it = does not split.
- The surplus drawn is R(x) sqrt(x) by the definition of `primeError` with the character mod 4: from the primes up to two million, and from the
  zeros of zeta and L(chi_4) (PARI) beyond and for the what-if; a zero rho enters with size 1/(rho (1 - rho)), as in `isPolar_primeError`.
- Two independent arrows with whole-number entries span at least one tile, since their determinant is a non-zero whole number -> classical; it is
  step 5 in the plane (the size at infinity of a non-zero whole number pays for its depth at the primes).
- The half-sized patch with entries one half, and the red patches, are what cannot be -> the same statement; pictures of an impossibility
- The box that opens one direction after another stands for "a vast number of dimensions" (it stops at eight) -> schematic drawing
- Two roads -> `Data.seesaw`: definite spaces X_0, ..., X_m then restriction to Y_m (`Data.Bmu`), or a Poincare series to the indefinite Y_0 and up
  the chain Y_0, ..., Y_m (`liftChainY`), Y_m definite. The saddle unbends: the negative directions of Y_j are the numbers k + j, k + j + 2, ...
  below k + m, one fewer at every second link, none at Y_m -> N/Exchange/GridParameters.lean:48 `signsY`. Drawn as one direction turning
  over: schematic.
- The two columns: the bricks are log p (1/n - 1/x) for the prime powers n = p^e <= x, once each on the left; on the right those with chi(n) = -1
  twice, powers of 2 once, chi(n) = 1 not at all (`lambdaClass`). The hatched brick is the rest of the expected amount, log x - const, which the
  proof pays with the period and the level prime (`mainAsk`, `chowlaSelbergConst`, `heightPerRow_le`). Right less left is R(x), exactly.
- The number of links lies between sqrt(x) and 2 sqrt(x) -> N/Data/AdmissibleData.lean `m_mem`; drawn sqrt(x), rounded. The ceiling falls by R(x) at each
  link: computed. The height of the room stands for the error terms (a small power of x) and is schematic; said on screen.
- In beat 1 the window slides on to larger numbers (e^5.7 to about e^24), the curve computed from the zeros throughout
- A stray pair makes R too large again and again; the x shown is one where its wave peaks -> computed; step 1.
- No zero of any Dirichlet L-function right of the line -> `New.grh`, `RH.generalized_riemann_hypothesis`.
- From link to link the lattice's lines move by at most one step at each chosen prime -> N/Seesaw/LinesStep.lean `Grading.HasNearLines.step`. That
  step (Kneser's) is a product of this proof's group elements -> `Vendor/Whole/Dec24/PlaneJoins/SplittingSpace.lean:800 spStep_moves`. The
  step drawn: the square grid turned by (3 + 4i)/5 shares with itself the sublattice (2 + i), one point in five, a line of the grid mod 5 -> computed.

**Changed from the last cut.** the chain, the sphere, the saddle and the two red walls were symbols with nothing moving them. Now each wall is what one road does, the ceiling moves by the computed surplus, and the reason one link loses is on screen: a factorial against one kind of prime. Changed 27 December (script edit): room to breathe; "it's proved" ends beat 8, and the bound on the race is beat 9 (the step is now beat 10). Brought up to date 26 December: which proof came first; the bound on the race that opens the section, at the end of beat 8. Refined: the last section's lattice squares up into the grid; one prime too many is tried and springs back; a line runs up the two columns as they cancel; every timing hangs on a word. "The volume of the whole chain is pinned" was loose: what is pinned is the volume of one lattice, reached along two chains.

## II.7 Beal: a plane has only two directions (`sec/p2_beal.py`)

**The idea.** Beal: flags at every prime, and a plane with room for only two of them. The proof in one picture. A difference of two fourth powers a^4 - b^4 = (a - b)(a + b)(a - ib)(a + ib) is a product of four lines of the plane evaluated at one point. If a power p^m divides it, then at p the point (a, b) lies on one of the lines exactly, as seen on the p^m x p^m torus: that is a flag (a line, with a depth). Two of the lines can be chosen at will; every other line is a combination of those two, and adding scrambles primes. The proof's inequality is that budget: the flags at all primes together, repeats only, go no deeper than about two lines' worth. In a counterexample every prime is repeated at least four times, on all four lines, and a little more than half of each still counts: more than two. The viewer should come away with "a plane has only two directions". The proof, last step first (all under Ports/OpenaiErh/OAI/NumberTheory/Beal): 1. Main.lean:31 `conjecture` <- Signatures.lean `conjecture_of_signature_families`: a counterexample makes a^x, b^y, c^z pairwise coprime (`PrimitiveSum`), and each exponent may be cut to 4 or an odd prime (`shrink`). No elliptic curve and no Galois representation enters. 2. Exponents >= 4 (Pair.lean `allFour`): with T = U + V the three powers, T < 2^74 (Cyclic/Rational.lean `c4`), then a verified search. 3. That bound: r^4 = X/Y with X = U, Y = -V, so 1 - r^4 = T/V. K is a Galois number field holding r and i, totally complex (Cyclic/Bridge.lean:35). The vector is y = (1 - r, i(1 + r)) (`Shape.row`); it lies on an integer line exactly when r^4 = 1. 4. At a prime with p^m || T, r is p^m-close to one fourth root of one (LocalNearest, `exists_near_target`), so y is p^m-close to one of the four lines and its p-derivative p^(m-1)-close (`TargetRow.slope`, `JBound`): the flag, of depth c = m, d = m - 1. At a prime of U or V the fourth root would cost 1 - v/4 (`Fiber.Pays`, `inactive`), nothing when v >= 4. All other primes carry the null flag. 5. Each flag may tip the plane's grid by a weight w: w/2 deeper along one coordinate, w/2 shallower along the other (`flagTaps`, Calibration/Move.lean `flagH`), as long as no line gets more than half of all the tipping (`Stable`). SpectralBound/Inequality.lean:21 `inequality` then bounds the sum of the gains by the logarithm of the area spanned by y and its conjugates (`Input.j`), which is twice the logarithm of the length of y: two lines' worth. It is proved with the plane price of the ERH proof (Cone/PriceModel.lean).

**Voice.** Suppose Beal fails. Three powers, all above the square, share no prime, and two of them add up to the third. What breaks? Write it as a difference, and start with plain fourth powers. It splits into factors. Now plot the two numbers as one point. The first factor says how far it is from this line, the second, from that one. Look through a single prime. It sees only remainders, so the plane wraps up into a doughnut. And there, the point lies exactly on the line. That is a flag: this prime, this line, and a depth, one step for every copy of the prime. Another prime can pin the same point to another line. You can choose two of the lines as you like. But in a plane, every other line is a sum of those two. And adding scrambles primes. For other exponents, divide the two smaller powers and take a fourth root, in a number system big enough to hold it. The fourth roots of one play the part of the lines: the axes and the diagonals of a square grid. Now sort the primes. Every prime in the sum pins our root to one of those lines. Primes in the other two would charge a fee for taking a root. But each of them is there at least four times, so the root comes free. Here is the wall the proof builds. Whatever the point, all its flags together, counting only repeats, go no deeper than about two lines' worth. A counterexample brings all four lines. Of each one, the proof can count a little more than half. And four of those are more than two. There's some slack, worth less and less as the numbers grow. So past a certain size none can exist, and below it a computer has checked them all, but for three fourth powers, which Fermat did by hand. Cubes mostly go the same way, on a hexagonal grid, with some classical help. Notice what close meant here: agreeing in more and more digits, written in that prime. The next proof lives on exactly that.

**What rests on what.**

- a flag is a primitive integer line alpha of a 2 x 2 unimodular matrix with a depth c, planted at a finite place -> Spectral.lean `Flag`
- at p and level k, lying on the flag is lying in the lattice {z : p^k | cross z}, i.e. on the line of the torus (Z/p^k)^2
  -> Vendor/Whole/Dec24/SpectralShtuka/SpectralShtuka.lean `mem_flagLattice`, `fits_mem`; the depth is k log p, `flagMod_degChange`
- the toy: 17^4 - 8^4 = 9 * 25 * 353; the point (17, 8) is 17 - 8 = 9 steps along its row from the line a = b ("how far"), 17 + 8 = 25 from a = -b
  -> computed
- "every other line is a sum of those two": (a - b)^2 + (a + b)^2 = 2 (a^2 + b^2), here 9^2 + 25^2 = 2 * 353, 353 prime -> computed
- the fourth roots of one are lines of Z^2: 1, -1 the axes, i, -i the diagonals; six lines for the hexagonal form a^2 + ab + b^2
  -> Cyclic/Directions.lean `short`, `long_square`, `long_hex`; for r = e^(it) the line turns by t/2 -> computed from `Shape.row`
- a prime of the sum pins r to one line; a prime of the other two would cost, and is free at multiplicity >= 4 -> step 4 above; the beads of
  beat 6 (and of beats 0 and 8) are a schematic drawing, since no such triple exists
- the root drawn at first is the real picture of it: -a^x/b^y lies half a turn round, a fourth root of it an eighth of a turn round -> computed for one ratio
- the budget -> SpectralBound/Inequality.lean `inequality`, Cyclic/BridgeBounds.lean `Admissible.bound`, Cyclic/Global.lean `Global`; for fourth
  roots the size is log(sqrt U + sqrt V), about half of log T; one line's worth is a quarter of log T; one line alone: `total_depth`
- what counts of p^m per copy: 0 at m = 1, 0.359, 0.4997, 0.546 at m = 2, 3, 4 -> `counted` below, the formula Cyclic/Local.lean `score` at
  q = 21/8, c = m, d = m - 1, averaged over a short and a long flag; 0.54638 for m >= 4 is Cyclic/FiberNumbers.lean `valid_four`
- "some slack, worth less and less as the numbers grow": the grey block is the constant log(2)/2 + 2.020 of the next line, drawn in units of one line's
  worth, which is a quarter of log T; so it shrinks as the size of the sum moves along the axis -> `expense_four`, computed
- the seesaw: 0.54638 log T <= log(sqrt U + sqrt V) + 2.020, so T < 2^74 -> Cyclic/Rational.lean `c4`, `expense_four`; its tilt is computed
  from this formula, and that each of the four lines brings one line's worth holds up to a constant
- the sums below 2^74 are searched by a verified finite computation -> Pair/Rectangles.lean `rectFour`; the case 4, 4, 4 is Mathlib's Fermat
- signatures with a cube: the hexagonal grid (`c6`, `c3`) and descents (Fifth, TwoCubes, Edwards, Mordell, Klein), then finite checks -> Main.lean:31
- the sample of beat 7: all coprime a > b >= 1, a <= 1000, odd primes only (the constant already pays for the prime two) -> `prepare`
- 17 = 122 and 8 = 022 in base three, 103 = 10211 and 22 = 00211: the last digits agree as far as the power of three in a - b -> computed
Changed 2026-12-27 (script edit): room to breathe after beats 2, 4, 7 and 8.
Refined 2026-12-26: every motion is timed on its word; the flags are planted as flags (prime on the beads, one bead of depth for each copy); the point is
walked out and its steps counted; the slack of the wall is spoken; the seesaw tips and tips back with the size of the sum.

**Changed from the last cut.** "every place of a cleverly chosen number system", "tilts must balance", "one flag tilts too far" -> the flags are lines with a depth; no single flag is at fault, all of them together exceed the budget; the field is Galois and totally complex (the notes said CM); the inequality leaves a finite range (below 2^74 for exponents >= 4) which is searched. The ring of eight parallelograms is replaced.

## II.8 Distance is agreement (`sec/p2_bsd.py`)

**The idea.** The rank proof: distance between points is agreement at the primes, and a balance pins the rank from both sides. The one geometric idea: lay the fraction points out as a lattice with their height as squared length. The square on a step is tiled exactly by the primes at which its two ends agree (one tile of area log p for each shared digit), with a small remainder at infinity. So moving conditions along the lattice has a price, one square for each independent direction, and only agreement at the primes can pay it. What the primes can pay in all is the order of the zero. A second, separate proof goes the other way: the order of the zero is missing room, and the missing room is directions. One real curve throughout, y^2 + y = x^3 + x^2 - 2x (389a1, rank 2, the rank 2 curve of part one). It has good or one-component reduction everywhere, so the height is exactly (sum over primes of shared digits times log p) + (a term at infinity).

**Voice.** Why should counting at primes know how many independent points a curve has? Lay the points out as a lattice, where the squared length of a step is how hard it is to write down. Now take two of them to one prime, five. There, near means sharing last digits: the same circle, then the same smaller circle inside it. Any formula with whole numbers sends points that share a circle to values that share one too. So question both points, and part of the second answer is known already. Each shared digit is paid for once. And here's the law. Add up everything two points share, at every prime, and you've nearly tiled the square on the step between them. What's left over sits at infinity. So sliding the questions along the lattice has a price. Choose perpendicular directions, as many as there are independent points, and each costs one square. The bill is the rank. What can pay it? Each prime has a motion of its own, and there the questions meet their own image. At five, it turns and stretches a flat sheet. Rolled up, that sheet is a twin of the curve at that prime. The points that come home are the ones the clock counted. So more points on the clock means more saved, and over all the primes the savings come to the flatness at the centre. One more independent point, and the bill couldn't be paid. Then a second proof runs the other way. A flat centre leaves less room than there should be, and each order of flatness opens one perpendicular direction to slide in. Each direction pins down a single point. Is it a fraction? Let one prime after another move the candidates. Whatever isn't a fraction gets moved, sooner or later. Only fractions stay. So the independent points are as many as the flatness, and never more. The next proof also nests small inside big, with squares of space.

**What rests on what.** (P = Ports/OpenaiErh/OAI/NumberTheory; paper = intake/raw/plans_2026-12-20/bsd_rank/upstream/main.tex)

- the points form a lattice on which the height is a squared length -> P/RankCircuits/EC/Height.lean:17 `height_quad`, EC/Euclidean.lean;
  in the tree `RH.MordellWeil.canon`. Drawn: the true Gram matrix of 389a1 (Sage)
- near at a prime = in the same small disk, an ultrametric -> P/RankCircuits/EC/Disk.lean; drawn: x = 39 and x = 1/9, true 5-adic digits
- values of a function at two points that agree at a place agree there to the same depth -> P/RankCircuits/EC/Spray.lean:24 `Web.meets`;
  drawn with four polynomials with whole coefficients, values computed
- "questions" are the proof's requests: values, to so many digits, of its functions at the chosen points; two points that agree to depth k give two
  requests that share k digits -> P/RankCircuits/Rectangle/Sale.lean; the marks drawn as ? are schematic
- the shared digits are paid for once, k log p saved -> `RH.BsdRank.mem_quotN_iff_image`, `index_quotN`, `quotMod_localChange`
  (Vendor/Whole/Dec20/BsdRank/QuotientShtuka.lean); in the proof P/RankCircuits/Rectangle/Sale.lean `Sale.Discount` ("a request for m digits
  costs at most the naive cost, less savings"); paper, "Two congruences at one prime"
- all shared digits over all places add up to the height of the difference -> P/RankCircuits/EC/Depth.lean:26 `depth_deg`, :98 `pool_exp`,
  EC/Spray.lean `Web.degree`; it is the product formula (`rat_product_formula`, P/RankCircuits/Place/Product.lean:68)
- the remainder is at infinity, which covers what the primes do not -> P/RankCircuits/EC/Budget.lean ("pay excess at infinity"), `ticket`
- the price of sliding is one square for each of r perpendicular unit directions, r the number of independent points (an orthonormal basis
  for the height; the generators drawn in the lattice meet at about 125 degrees) -> P/RankCircuits/Assembly/Param.lean:39 `L = r θ^2 ...`,
  MW/Breeze/Coupons.lean `card`, `full_L`; paper, "Two estimates for the same change in height" (rows at least 2 rank, columns at most
  rank + the prime sum, so the prime sum is at least the rank); in Lean the finished inequality is `Palette.payoff`, `LayoutBound`,
  `CellLong` ("wide-span tests including rank debit"), P/RankCircuits/Window/Cell/Tests.lean. The single slide drawn is schematic
- at a prime a condition meets its image under Frobenius, a root of x^2 - a_p x + p -> P/RankCircuits/EC/Froben.lean `reduce_froben`,
  `froben_char`; `RH.BsdRank.frobModuli`, `trace_heckeOp_pow` (Vendor/Whole/Dec20/BsdRank/FrobeniusModuli.lean)
- the points Frobenius fixes are the counted ones -> P/RankCircuits/EC/Count.lean `fixed_set`, `start_degree`. Drawn: the "twin", the
  lift of the curve mod 5 with the same Frobenius (classical, Deuring): the plane modulo Z[w], w = (1 + sqrt(-11))/2, Frobenius = multiplication by w - 2,
  whose fixed points are the 9 points mod 5; each fixed point's path is a closed straight loop; matched to the clock by a group isomorphism.
  It is not the curve's own complex torus: 389a1 has no complex multiplication
- the savings over all primes come to the order of vanishing, so the rank is at most the order -> P/RankCircuits/Window/End/Large.lean:92
  `CellTests.radial`, P/RankCircuits/Analytic/HW/Radial.lean `estimate_iff`, `Radial.rankBound`; P/EllipticRank/Main.lean `arithmetic`.
  Drawn: the total of the paper's Corollary 16.1 for this curve, computed for p^j < 10^6 (1.99 at the end; it tends to the rank)
- a zero of order a makes a condition of strength q cost a |q|^2 more, and joint conditions lose a |q|^2 of w1 w2 ->
  P/BSD/RADCOM/C09/Energy/Statement.lean `PacketBound`, C09/Matrix/SpreadVol.lean; paper, "The loss of dimension". Drawn at w1 = w2 = 2
- from it, a directions to slide in, each returning near the origin at one prime -> C11/Stage.lean (`CalBase D a (Fin (4*a))`),
  C13/Stage.lean `exists_mix`, C14/SimultaneousReturns.lean
- a point that is not a fraction is moved by infinitely many primes -> C15/ExcludedPrime.lean `frequently_excluded`. Drawn: the 35 points of
  the oval with x = k/16, each prime flipping those whose y is not in its number system (true quadratic characters)
- the points found are independent, so the order is at most the rank -> P/BSD/RADCOM.lean `independent`, `lower`; together
  `WeierstrassCurve.Affine.Rat.weakBSD`, `RH.DensityFunctional.weakBSD_rat`
Refined 2026-12-26: every motion is timed on its word; "conditions" are called questions and drawn as such; the two shared fives travel from the tree
into the square; the motion of five is shown on the flat sheet first, then the sheet is rolled up; one label fewer in every picture.

**Changed from the last cut.** the old scene showed digits closing on -1/4 (nothing to do with a curve) and called them two families of points; now the digits are those of two real points of the curve, what they add up to is shown, and both inequalities are drawn.

## II.9 Yang–Mills: stepping back (`sec/p2_yangmills.py`)

**The idea.** Yang–Mills: stepping back. The proof runs the refinement backwards: from a grid as fine as you like, one exact rule replaces each block of squares by one big square. Details wash out, one number survives and moves by a nearly even notch per step, so every start can be aimed at the same value at one fixed size. The viewer should leave knowing why a limit exists, and why the same proof says nothing about a mass gap: it ends on a quantity that can only shrink and is bounded below, which must settle but at no stated speed.

**Voice.** A grid can always be made finer. So how do you prove that the answers settle? The new proof starts from a grid as fine as you like, and steps back. Each block of small squares becomes one big square. A new side listens to all the fine paths running beside it, and takes their average, with a little noise. One fine picture can become many big ones, each with its own chance, and the chances add up to one. So whatever you ask of the big grid, the fine one gives the same answer, averaged over every big picture it can become. But details wash out. Here are three different rules for the smallest squares, set to hold equally tight. Merge four into one, then again, and all three give the same curve. One number survives: how tightly the twists are held. In four dimensions every scale looks almost like the next, so each doubling moves that number by nearly the same notch. Start finer, and you must start higher. Pick each start right, and they all land on the same value at one fixed size. The real work is what's left over: small corrections, and rare wild spots. The proof keeps both under an allowance that doesn't care how fine the grid is, or how big the box. So in any box the answers settle. In endless space a theory comes out too, though perhaps not the only one. Now follow a ripple, in the grid's kind of time, which is just one more direction of space. Its size can only shrink, and it can't go below zero. So it has to settle. That argument never says how fast. These two ripples both die. Count in factors of ten, and one falls at a steady rate forever, while the other keeps slowing down. A steady rate means the lightest particle has mass. The proof can't tell which of the two it has built. That's the mass gap, and it's still open. With a rougher way of stepping back, the project always reaches a theory that has the gap, wherever it starts. The bridge back to the true grid is missing. The fluid proof steps down through scales as well. What it claims to find at the bottom is a collapse.

**What rests on what.** (OpenAI = intake/raw/yangmills_ym/submissions/openai-20261028/submission)

- a new side is predicted from the parallel fine paths beside it, each carried into common frames at its two ends, by their average, with a
  small noise -> OpenAI YM/RG/Block.lean: `connector`, `prediction`, `noise`; YM/RG/Patch.lean `bondCost`, `predict` (best mean; block side
  odd, at least 3: `Patch.coarse`, `odd_side`). Drawn with three paths in a plane and flat arrows; the proof's block has all directions
- the chances add up to one -> YM/RG/Block.lean `density_total`, `isKernel`; the total is kept through every level `History.partition_eq`
- one fine picture goes to many big ones, each with a chance, because of the noise -> the kernel of YM/RG/Block.lean (`density_total`: total one)
- for each question on the big grid there is one on the fine grid with the same mean: the big one, averaged over the big pictures the fine one can become
  -> .lake/ym_gap/YMGap/ReferenceLevel.lean:442 `exists_blocked`, :432 `integral_levelLaw_step`; `History.Transfer` (the new weight is the push of the old).
  It is not the same loop asked of the fine grid (in two dimensions, without noise: 0.500 against 0.710)
- three rules for the small squares, tuned to the same first ratio ("equally tight"), give one curve when merged -> computed here in two dimensions, where merging squares is exact (merging
  multiplies the Fourier ratios of the twist: `RH.WeakCoupling.convW`, Dec25/WeakCoupling/BlockFlow.lean:139; `migdal_torus`)
- each step moves the coupling by slope times the log of the block side, up to a bounded drift; block sides differ, so "each doubling" and
  "nearly" -> `History.Transfer` (|beta(m+1) - beta(m) - slope log L| <= drift),
  slope 11 C/(24 pi^2) (YM/Pert/Asymptotics/RawAxis.lean `b0`); "every scale looks like the next" is the one-loop reason, classical
- starts are chosen so that all land on one value, `clock.bar`, at one fixed reference size (not an everyday one: bar > 650000,
  .lake/ym_gap ReferenceCoupling.final_bar_gt, dag/YM_MAP.md 8.4) -> `History.Selected.reaches`
- corrections and rare wild spots stay under an allowance that depends on neither the cutoff nor the box -> YM/RG/Activities.lean
  `Activities.Valid` (E: small field, K: large field), `History.Conv`, `Calendar.allowance`. The bars are a schematic drawing; the ringed
  squares are the largest twists of the simulated slice
- the yellow loop of beat 2 is one such question, asked of each big picture; the answers run back to the fine one, each with its chance (the size of the dot); drawn
- in any box the answers settle -> docs/checks.md (full UV convergence at fixed volume)
- in endless space a theory comes out too, perhaps not the only one -> docs/checks.md (extracted IR convergence, along a subsequence of boxes; "neither a unique
  phase nor a unique thermodynamic limit is inferred"). The two endless sheets are a drawing: the simulated slice laid side by side, at two moments
- a ripple's size only shrinks and is at least zero, so it settles; the time is the grid's own, Euclidean ("imaginary time") -> YM/OS/Core.lean `norm_decrease`, `emerges`: no rate in the statement
- a steady rate is a mass gap; the proof does not have it -> docs/checks.md ("does not assert ... a mass gap"); open
- the rougher way of stepping back is Migdal and Kadanoff's: raise the weight of a square to the fourth power, then glue four into one ->
  Vendor/Whole/Dec25/WeakCoupling/BlockFlow.lean `mkStep`; from Wilson's weight at every coupling some number of steps gives a theory on the grid, in four
  dimensions, with a gap that does not depend on the size of the box -> Dec25/WeakCoupling/BlockGap.lean:83 `mk_infl`, `mk_uniformGapW`; SU(2) only
- the bridge back is missing: the step is exact in two dimensions and an approximation in four, and nothing bounds its error -> `BlockRateAbove` in the same file is
  the comparison, a hypothesis, not proved; the arch on screen is a drawing of it
- the five falling lines -> computed (`rough_flow`): `mkStep` from Wilson's weights at beta 1 to 5; the height is the curvature of the weight's logarithm at no twist
  (beta itself at the start), true to scale down to the last point; the green begins at height 0.1, below which all five have come in, and a line turns green at the first step where 14 (1 - c)/(1 + c) < 1, the condition of `mk_infl`, holds
- the two ripples -> computed: exp(-m t)(1 + t/a)^(-3/2) (energies above a floor) and (1 + t/b)^(-8) (energies down to zero; the power
  with which light's own energy density decorrelates), chosen to look alike at first
Brought up to date 2026-12-26: endless space; the rough steps that always reach a gap, and the missing bridge (beat 9; the fluid is now beat 10).
Refined 2026-12-26: every motion is timed on its word; the blocks are seen to become big squares; the chances are said plainly; the three starts land at
the same moment; the marker of the open question goes back and forth between the two answers.

**Changed from the last cut.** the painted refinement and the tick list are gone; the picture is now the proof's own block step. The gap is shown as "dies at a rate" against "dies" on one graph; the ladders of energies come last, as what the two rates are made of.

## II.10 Follow the collapse (`sec/p2_fluids.py`)

**The idea.** Follow the collapse. How one proves that a flow becomes infinite when no computer can follow it to the end: zoom in exactly as fast as it collapses, and the endless collapse is a short loop; hold on to the loop; average the term with no sign before friction has to absorb it. Two of the ideas are at work in the project's gauge theory: that averaging, and one count that can only change at a crossing.

**Voice.** How could anyone prove that a flow becomes infinite? A computer can follow the claimed collapse for a while. But soon the heart of the whirl is smaller than one square of its grid. So zoom in, exactly as fast as the flow collapses. On that camera nothing runs away. Two sets of waves turn against each other, and after one beat, every arm stands where its neighbour stood. So the claimed collapse becomes one short loop of film. A computer can find a loop, and a proof can hold on to it. The computed loop is only almost right. So they bound every error, and claim that an exact loop lies close by, inside a thin tube. The file behind that step is public now, and still being checked. Then a real flow has to fall in step. Most wobbles die away, a few grow. Start a little high and you drift off above, a little low and you drift off below. So somewhere in between is a start that stays. The danger is that stretching feeds the wobbles. Here it feeds them, there it starves them. So they average it first, over one beat and all the way round. What is left, they claim, is small enough for friction to absorb. That idea has travelled. In the project's gauge theory, the four links of a square tug with no fixed sign. Averaged first, they gave a gap on the lattice over more than three times the range it had before. One counting argument serves both worlds. Stretch a ball of water inside a growing shell, and count the directions that poke out. That count changes only when a direction meets the shell. If the shell grows faster there, the count never rises. Count energy levels instead. A count that stays at one, on every finer grid, is the Yang–Mills gap. Whether the levels always pass that test is open. So fluids join this story by method. The other proofs share more: the way they end.

**What rests on what.**

- On a camera that zooms at the collapse rate the flow repeats: two sets of nineteen waves turn against each other by one arm in each period of
  logarithmic time -> claimed, unreviewed (Alpoege and Buckmaster, version of 31 December 2026, section 1.1 and Appendix C; arXiv:2612.09131, section 11); the symmetry
  W(s + P, y) = R W(s, R^-1 y) is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean:350, and each set of waves is `arms` there, with arms_half_spacing for the turn by half a spacing after half a beat
- "One short loop": seen on all scales together, a path that comes home unturned after its period is one circle -> Vendor/Whole/Jan01/LightVortex/ReturnTorus.lean limits_circle_pure; if the turn never closed it would be a torus, limits_torus
- The arms on screen -> illustration with that symmetry (sec/p1_fluids.py, arms_rgb), not their profile
- An exact loop lies near the computed one, by certified error bounds -> claimed; their repository's README (read 1 January 2027: the certificate is public since 31 December 2026 (1.4 TB, huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate), with the program that verifies it). Their own run
  ended in PASS; "still being checked" is the second program, in Julia, 514 of 866 conditions on 1 January 2027. OpenAI's proof of 28 December does not use this loop (its paper IV, section 1.1)
- Most wobbles die, finitely many directions grow, and the start is adjusted to cancel those -> claimed (arXiv:2612.09131, section 11; .lake/ym_gap/PLAN.md,
  "finitely many bad directions"); the fan of starts is the classical shooting argument in one growing direction, computed for a linear model
- What stretching does to a small wobble about the profile has no sign at a point; averaged over a period and round the axis it is small enough for
  friction to absorb (this is about the wobble, not the profile, whose own stretching wins) -> claimed: their Appendix B.2, stretch_mean_bound, quoted in Vendor/Whole/Dec25/PatchGap/PatchCriterion.lean:17; the map on screen is illustrative
- Averaging the four links of a square first took the project's SU(2) gap from 1/8 to 2/5 -> uniformGap_two_fifths
  (Vendor/Whole/Dec25/PatchGap/SlabSU2.lean:391) against smallBox_two_eighth
  (Vendor/Whole/Dec25/SpectralWeight/SmallBoxTwo.lean:16, the one-box inequality); the idea is credited there to their
  paper, none of their code is used; strong coupling, on the lattice, uniform in the volume; not the continuum gap
- The number of directions stretched past a threshold cannot rise if at the threshold the stretching is below the threshold's growth
  -> Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean:169 not_above_of_stretch; the drop on screen is one linear flow F' = G F, tr G = 0
- The same lemma for levels: a level is the factor by which a state is kept in one step of time, so higher dies away more slowly and the vacuum is on
  top; at most one above the threshold is a gap -> Vendor/Whole/Dec25/IndexFlow/Crossing.lean:194 gap_of_stretch_bound, on
  not_hasNeg_of_crossing (:153); finite-dimensional, so the gap of the continuum needs it on every finer grid; that the Yang-Mills levels meet the condition at the threshold -> open
- the picture of beat 7 is that flow: three lengths, their volume kept, the shell's own growth at the crossing larger than the length's (0.30 against
  0.03 in the logarithm) -> computed
- Neither statement says anything about solutions of Navier-Stokes; the join with the rest is by method, and the proof does not end on the balance
Changed 2026-12-27 (script edit): room to breathe after beats 1, 4, 5 and 7.
Brought up to date 2027-01-01: the certificate is public; beat 3 and two labels have new words.
Refined 2026-12-26: every motion is timed on its word; "claimed" stays on screen from the first picture of the claim to the last; one thing at a time and
half the labels; the counted directions are drawn on the ball; the threshold turns into the four balances the next section opens on.

**Changed from the last cut.** it drew a curve in a tube with no reason why a proof could follow a collapse, and took the profile for a steady one. The profile repeats with a turn. OpenAI's engineered force and its spiralling core belong to another construction and are not used here.

## II.11 How the proofs end (`sec/p2_endings.py`)

**The idea.** How the proofs end: the real pictures of the sections before come back, and their last steps are laid side by side. It is drawn as one motion: the last section's threshold has become four beams; the changes appear on them, are weighed, and level out; the lattices under them slide into one; the other endings pass on either side of it; and the camera goes into that one lattice. The viewer comes away with three groups. Four endings that the project has written as one and the same move: a lattice changed at finitely many primes, weighed at every place, the changes adding up to nothing. Two that end on a balance of the same kind but have not been written that way. And two, the force and the fluid, that end on a threshold instead: something must never cross, or finally does. Then the move itself is isolated: one lattice, one prime, a drop and a rise that cancel; that is the object Part III opens with.

**Voice.** Now put the endings side by side. Zeros, sums, powers, ranks: four proofs, and each of them turns at the same place. Something has been changed at a few primes. The change is weighed at every prime, and at infinity. And the primes can never win more than infinity pays. The project has written those four endings out as one move, on one kind of object: a lattice that changes at a few primes, where whatever is lost at one place is made up at another. For the zeros, so far, only over the whole numbers. Two more proofs, Alpöge's, and the one with the chain of lattices, end on a balance of the same sort. Nobody has written those in this form yet. The force and the fluid don't end on a balance. For the gap, everything hangs on whether something ever crosses a threshold: the count you've just seen. That's still open. So strip the four endings down to what they share. One lattice. One prime. It gets sparser, it gets denser, and the two cancel. What is that object, a lattice changed at a single prime? And why would it have anything to do with physics?

**What rests on what.**

- OpenAI's proofs for zeros (the extended Riemann hypothesis), abc, Beal and the rank: their closing step written in the project as the degree
  balance of a lattice modification -> dag/plans/2026-12-25_big_picture.md §3.3 table: `total_drop_le`, `levelZ_manySite` (Vendor/Whole/Dec12/OpenaiErh),
  `frey_szpiro_legs` (Vendor/Whole/Dec14/AbsoluteShtuka), `flagMod_degChange`, `sum_delta_rat` (Vendor/Whole/Dec24/SpectralShtuka),
  `quotMod_degChange_eq_sum` (Vendor/Whole/Dec20/BsdRank). For the zeros it is written at integers, at one site and at many; not in general.
- Alpöge's proof and the proof of GRH for Dirichlet's functions close on a product-formula inequality; not written as the step in the project ->
  big picture §3.3, "The two left are Alpöge's and grh-compact's. No single theorem has the six as instances."
- the change of size at a prime is the power of the prime in the index, times its logarithm; the total is zero when balanced ->
  Vendor/Whole/Dec14/AbsoluteShtuka: `degChange_eq_sum`, `AbsShtuka.balanced_legs`
- the gap and the count of stretched lines are controlled by one lemma about crossing a threshold -> Vendor/Whole/Dec25/IndexFlow/Crossing.lean
  not_hasNeg_of_crossing, gap_of_stretch_bound; Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean:169 not_above_of_stretch
- the Navier–Stokes blowup -> claimed, unreviewed; its sources in p1_fluids
- the bars on each beam are a drawing of the balance, not measured values; the square lattice and its turn at five are computed -> schematic drawing;
  `Dec14/GaussianShtuka`
Refined 2026-12-26: one motion in place of a grid of tiles; timed on the words; the fluid carries the word claimed; the last frame is the one Part III opens on.

**Changed from the last cut.** six cards with little seesaws are replaced by the sections' own moving pictures, and the count is right: four written as one move, two not yet, two that end on a threshold.


---

# Part III · How they are connected

## III.1 A lattice changed at one prime (`sec/p3_object.py`)

**The idea.** The object: a lattice changed at one prime. The square grid times one of its own points is a sparser copy of itself, one point in five (gold). The mirror-image point gives a mirror-image copy (purple). Turn the grid until its purple points sit on the gold ones: that turn is the change. Nothing is stretched, one point in five is shared, and only the prime five can tell the two grids apart.

**Voice.** So what can change at a single prime, and still balance? Start with the simplest lattice there is: the square grid. Its points are numbers you can multiply. Multiply them all by one point, and the whole grid turns, stretches, and lands on some of its own points: the gold ones. Look inside one gold square: five points of the old grid. So keeping only the gold costs exactly a factor of five. Multiply by that point's mirror image instead, and you get a mirror-image copy, just as sparse, leaning the other way. Now pick up the whole grid, and turn it until its purple points land on the gold ones. Both copies are the same size, so a pure turn does it. So the gold points belong to both grids, and no others do. That's one step at the prime five: down to gold, then up into the new grid, a factor of five each way. The seesaw is level. And only the prime five can tell the two apart. Take any new point, repeat the hop out to it five times, and you're standing on gold. Not every prime can do this. We needed a grid point whose distance, squared, is five. For three, the circle slips between the points, so there's no such turn. With more room, the exceptions go away. In four dimensions, the tightest lattice takes the same step at every prime except two. In eight, its big sister takes it at every prime. Over function fields this object is called a shtuka, and it drives the Langlands program. Over the ordinary numbers there's no agreed definition. This is the project's candidate, and for these three lattices it needs no assumptions. And every step comes with a number. Follow the number, and you end up in physics.

**What rests on what.**

- (2 + i) times the grid is the set of grid points with 5 | b m - a n, one in five -> Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean:
  mem_map_gmul_iff, relIndex_map_gmul
- the turn is multiplication by (2 + i)/(2 - i), of length one: no stretching -> same file: rot_normSq, rot_isometry
- the turn carries the mirror copy (2 - i)L onto the gold copy (2 + i)L -> same file: M_eq_map_rot (this is the whole proof, drawn)
- the turned grid and the old one share the gold points and nothing else -> same file: inf_eq
- down by five, up by five, and the area of a cell is unchanged -> same file: down_eq, up_eq, gauss_leg, gaussInf_covolume
- away from the prime five the two grids agree -> Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean: LegModification.agree_off_legs; drawn
  as: five equal hops along any new point (three of them at once) end on gold, since the new grid over gold has five classes (up_eq)
- at two the only candidate, (1 + i)/(1 - i) = i, is a quarter turn that moves nothing, so two is marked as an exception; the tree's rung at
  two is a step down paid for at infinity, a different object -> computed; Vendor/Whole/Dec17/GaussianLadder/GaussianLadder.lean: gaussInfTwo
- for an odd prime the step exists exactly when the prime is a sum of two squares; none at three -> GaussianShtuka.lean: split_iff,
  no_shtuka_inert. "Distance squared is five" = 2^2 + 1^2
- D4, the tightest lattice in four dimensions (classical), has the step at every prime but two; E8 at every prime. This is about D4, not
  about dimension four: the plain grid Z^4 does step at two (a half-integer reflection, sharing D4 with index two; computed) -> Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean:
  doubling_run, d4ShtukaInf, no_d4Kneser_two; e8ShtukaInf (Dec14/CdBalance/CdShtuka.lean)
- no assumptions for these three lattices -> HurwitzShtuka.lean: doubling_run
- over function fields this is a shtuka, used by Drinfeld and Lafforgue for the Langlands correspondence -> classical
- over the ordinary rationals no definition is published; the tree's is a candidate -> AbsoluteShtuka.lean, module docstring
- the strip of places with a window over each prime is a schematic drawing; the root systems are computed (24 roots of D4 in the Coxeter
  plane of F4, 240 of E8 in its own)
- a step at a prime: from a grid down to a sublattice of index p and up again into another grid -> the pair (inf, turned grid) of GaussianShtuka.lean,
  down_eq, up_eq; drawn as the old points draining away and the new ones coming out of the gold
- the growing circle and its hand: distance squared runs from 0 to 5, then back to 3; the points lit are the grid points on it -> computed

**Changed from the last cut.** (27 December) a breath after the lines that carry the chapter; words and pictures as they were. Refined (2026-12-26): every picture is timed on its word; the section opens on the lattice and the seesaw p2_endings leaves; "a step" is now said and shown (down to the gold points alone, then up into the new grid); why the two grids share points is now said (the turn sets the new grid's purple points on the old grid's gold ones); three new points hop at once; light runs along the strip of places and only the grid over five answers; the lattice is folded into the empty box of the number, which p3_quadratic takes up. Changed from the cut before: "turned by exactly the right angle" now has its reason (mirror copy lands on gold); the claim that the step exists at primes in general is corrected (the square grid: only sums of two squares; D4: not at two; E8: every prime).

## III.2 One quadratic, and its edge (`sec/p3_quadratic.py`)

**The idea.** The step's number and its two roots. The number is what a count misses by. Put in the middle of a quadratic whose last coefficient is the prime, it is the sum of two roots whose product is the prime: half the way round a rectangle of fixed area. The square is the tightest rectangle, so below that much fence the roots leave the real line, and the area that is missing is a square too. Two squares that always add up to the prime are the legs of a right triangle with a fixed long side: a circle. The viewer should leave knowing why there is an edge, why past it there is a circle, and why the circle sits at one half.

**Voice.** Where does a step's number come from? From counting. Take a curve, and look for its points in a tiny world of numbers that wraps around after five. You'd expect about as many points as the prime. The count misses by a little, and that miss is the number. Put it in the middle of a quadratic, with the prime at the end. Whatever the number, the two roots multiply to the prime. So picture a rectangle with that area, whose sides are the roots. The middle number is the two sides added up: the fence for half the way round. Turn it down like a dial, and the rectangle has to get squarer. The square is as tight as it gets. There, the two roots collide. Give it any less fence, and it can't hold the area. But look at what's missing. It's a square too, and its side is how far the roots step off the real line: one up, one down. Turn the picture, and there's a ring we were seeing edge-on. Two squares that always add up to the prime. That's Pythagoras, with a long side that never changes. So the roots are stuck on a circle. Set the dial to our curve's number, and the root lands on a grid point. It's another corner of the gold square, and it makes the same turned lattice. Now do it at every prime, and shrink all the circles to one size. A bigger miss would tear a pair apart, one inside, one outside. For curves that never happens. It's a theorem. Measure lengths as powers of the prime. The two powers always add to one, so swapping the roots is a flip about one half. The circle is that mirror. That edge is Ramanujan's bound. Much of what follows is another way of looking at this one picture, starting with a black hole.

**What rests on what.**

- y^2 = x^3 - x has eight points modulo five (seven and one at infinity), so its number is 5 + 1 - 8 = -2 -> counted by the code (POINTS5);
  Vendor/Whole/Dec25/GaussianFrobenius/FrobeniusSign.lean: trace_zmod (2A with 5 = A^2 + B^2, A odd, 2A = 6 mod 8: A = -1)
- whatever the number, the roots add to it and multiply to the prime -> algebra (x^2 - ax + p); inside the circle also Vendor/Whole/Nov21/GeometricClock/GeometricClock.lean: satA_add_satB, satA_mul_satB
- a rectangle of area p needs at least 2 sqrt p of fence for half its way round, and the square is the only one that does with that ->
  classical (the inequality of the means); the shortfall p - (a/2)^2 is the square of the imaginary part -> satA's definition, same file
- with a^2 <= 4p both roots have length sqrt p -> GeometricClock.lean: ramanujan_on_circle; Theorems/Thm_RH_EsTower_ihara_root_on_circle.lean
- a quarter of the number's square plus the other square is the prime, in whole numbers, for this curve at p = 1 mod 4 ->
  Vendor/Whole/Dec25/GaussianFrobenius/GaussianFrobenius.lean: trace_sq_add_sq, exists_gaussian_frobenius
- at five the root is -1 + 2i, a corner of the gold square of the last section; it generates the same gold grid, being i (2 + i), and gives the same turned
  grid, its turn being minus the old one ((-1 + 2i)/(-1 - 2i) = -(2 + i)/(2 - i), which carries the lower root onto the upper: drawn) -> computed; exists_gaussian_frobenius, frobenius_in_rung_one, two_sq_unique (FrobeniusSign.lean)
- for this curve every root is a grid point (p = 1 mod 4) or sits straight above zero (p = 3 mod 4) -> exists_gaussian_frobenius,
  trace_eq_zero_of_mod_four; the dots are point counts done by the code
- for every elliptic curve at every good prime the roots are on the circle (Hasse) -> Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:
  spin_circle, hasse_bound; the crowd is y^2 = x^3 - x and y^2 + y = x^3 - x, counted by the code
- as powers of the prime the two lengths are s and 1 - s; the circle is s = 1/2 -> Vendor/Whole/Nov16/LightCone.lean:
  re_half_iff_confined, lam_real_eq_cosh; Vendor/Whole/Nov16/TouchStep.lean: fugacity_on_circle_iff
- the far end of the dial, p + 1, has roots p and 1: exponents one and zero -> Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean: vacuum_eq
- the bound is Ramanujan's; it is a theorem for curves, and is not known for every wave -> hasse_bound; open: RamanujanPetersson
  (dag/plans/2026-12-25_big_picture.md 10.12)
- the horizon of a spinning hole obeys the same quadratic -> next section (Theorems/Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan.lean)

**Changed from the last cut.** (27 December) a breath after the lines that carry the chapter; words and pictures as they were. Refined (2026-12-26): every picture is timed on its word; the empty box p3_object leaves is filled by the count (6 - 8 = -2) and moves into the quadratic; the 25 places are tried one by one; the two sides come off the rectangle and lie down as the fence; the picture tips as the roots part; the turned lattice is drawn, not said; the pair a bigger miss would tear apart is shown and taken back. Voice: "always" became "whatever the number", since the number runs while it is said; "Last step" is gone. Changed from the cut before: the dial had no origin and the circle no reason; now the number is counted on a real curve, the edge is the square, and the circle is Pythagoras. "Every change at a prime" sliding onto a point is replaced by all the primes of a real curve.

## III.3 A quadratic that is a black hole (`sec/p3_kerr.py`)

**The idea.** The quadratic is a spinning black hole. The idea: halve the two roots and the same curve is Kerr's horizon function, and there it has a meaning you can watch: at each distance it is the speed of light aimed straight outward. Tilt the picture and the curve comes apart into a straight line (the pull of the mass) and a bowl (room plus spin): two horizons because a line cuts a bowl twice, cooling because the angle of the crossing closes, an edge because a line can graze a bowl. Past the edge the crossings turn a corner: a second curve, at right angles to the first, is the one that meets the floor. With mass one half that second curve stands on the critical line.

**Voice.** Draw the quadratic as a curve, and it crosses the line at its two roots. Cut both in half, and they're two distances from the centre of a spinning black hole. So what is the curve doing there? It tells light which way it can go. Aim a flash outward from any distance. Where the curve is above the line, the flash makes headway. Where it dips below, even outgoing light is carried in. At each crossing it hangs still. That's a horizon. Why two? Tilt the picture. The straight line is the pull of the mass. The bowl resists it: far out with sheer room, near the centre with spin. Take the spin away, and the inner crossing falls into the centre. Swing the crossings round, and there's the hole: outer horizon in gold, inner in blue, and around them a shell where space is dragged too fast for anything to stand still. Now turn the dial: less mass, same spin. The line cuts the bowl at a smaller and smaller angle, and that angle, spread over the horizon's area, is the temperature. When the line only grazes the bowl, the horizons meet, and the hole is perfectly cold. Turn further and the line misses. No horizon: the ring at the centre lies bare. But the crossings aren't lost. They turn a corner, off the real line, as a mirror pair. Try it with a mass of one half. Without spin, the horizons sit at zero and one. Add spin: they meet in the middle, turn the corner, and run apart along the line through one half. The zeros of zeta live on that line. So each zero is one of those lost crossings, for this hole spun far past its limit. The higher the zero, the faster the spin. That much is true of every point on the line. But why just those spins? A new equation has solutions that fade at both ends at exactly those heights. We claim those heights are the hole's own levels, and that's open. What a spinning hole surely has is energy you can take out.

**What rests on what.**

- halving the roots of x^2 - lam x + q gives the zeros of Kerr's r^2 - 2Mr + a^2 with M = lam/4, a = sqrt(q)/2
    -> Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:78 kerrDelta_hole, :85 kerrDelta_hole_eq_zero_iff
- outgoing light has dr/dv = D/(2(r^2 + a^2)), D = r^2 - 2Mr + a^2; it opens, stands still or closes with the sign of D
    -> Vendor/Whole/Dec25/PenroseFocusing/HorizonCollapse.lean ray, ray_null, opening_eq, one_number (the rays of the tree's
       `ray`, principal null directions, which also turn with the hole; v the ingoing time). The moving flashes are that equation, integrated
- D is the bowl r^2 + a^2 less the line 2Mr; with no spin the inner zero is at the centre -> algebra (rp, rm: Nov07/KerrComplexTime.lean:59)
- the surfaces drawn: r = r+, r = r-, and the outer ergosurface r = M + sqrt(M^2 - a^2 cos^2 th), in Kerr-Schild coordinates
  (radius sqrt(r^2 + a^2) sin th, height r cos th), the ring at radius a -> classical; ergosurface: Dec24/PenroseProcess/PenroseProcess.lean
  kerr_dt_ergoregion (between horizon and ergosurface the far observer's time direction is a direction in space)
- the turning of the dust and of the two skins: omega = 2Mra/A, on a horizon the same at every latitude, a/(r^2 + a^2)
    -> Dec24/GravityLaw/KerrTorus.lean:49 drag, :149-177. Speeded up by one common factor
- the temperature is the slope gap of line and bowl at the outer crossing over the horizon's area: kappa = D'(r+)/(2(r+^2 + a^2))
  = 2 pi D'(r+)/A, zero exactly when they touch (at first the area falls as fast as the gap, and kappa hardly moves)
    -> Dec25/HoleComplexTime/Temperature.lean kap, temperature_from_metric; Nov07/KerrComplexTime.lean:63 kp (kappa/2pi as a temperature: Hawking,
       classical). The arc drawn is the angle in the picture's own scales; the thermometer is kappa computed
- below the edge there is no real horizon -> HeckeHoles.lean:91 hole_no_horizon_iff; that nature may not allow it: not claimed here
- past the limit the horizons are M +- i w, real part M -> Nov22/HeckeTouch/HawkingRungs.lean kerr_complex_horizons. The second curve is D on
  r = M + i y, a^2 - M^2 - y^2 (algebra)
- mass 1/2: horizons 0 and 1 without spin, both at 1/2 at the limit, then 1/2 +- i g with a^2 = 1/4 + g^2; so a zero 1/2 + i g of zeta is
  a root of that hole's horizon equation, no real horizon; the excess is in squares, a^2 - M^2 = g^2 -> HawkingRungs.lean:809 zero_rest_hole (an identity for every point of the line)
- the zeros of zeta are on the line -> RH.riemann_hypothesis (README). The trace is Hardy's Z(t), computed (mpmath)
- a new equation whose solutions fade at both ends at exactly those heights: R. S. Laugesen's Dirac equation on a line (arXiv:2612.37040, December 2026). It has the
  solution (u, v), u = sqrt F e^(i l x), v = (i/u) int_{-inf}^x u^2, at every real height l -> Vendor/Whole/Dec25/ZetaDirac/DiracEigen.lean:95 dirac_first, :107
  dirac_second; its square has a finite integral exactly when 1/2 + i l is a zero of zeta -> EigenL2.lean:260 memLp_vD_iff, :226 eigenfunction_memL2 (every other
  solution has v or a multiple of 1/u added, which runs away at both ends). Drawn: v, computed, in units of its size in the middle, times a running phase; the height is tried at
  17.6, then moved through the second, third and fourth zeros. The equation is not derived from the hole
- why those spins and no others: that they are the hole's own levels -> README, claim 4: a claim, open
Refined (2026-12-26): every picture is timed on its word; the section opens on the dark disc and the pair of roots p3_quadratic leaves, and the pair
parts along the line into the two roots; a place runs under the curve while the question is asked; pull and resistance are two bars at one place,
2Mr and r^2 + a^2; the bare ring slides back and is clothed in its horizons again (p3_penrose starts from that hole). Then, the same day, late: the
new equation in the last beat, with its solution drawn at one height after another.
Changed from the cut before: the ergosphere, horizons and ring were ellipses with made-up radii and are now Kerr's; the thermometer had a made-up
scale and is now kappa; "hole of a zero" is now shown as where the over-spun horizons go, with the whole line, and the claim is separated from
the identity.

## III.4 Mining a black hole (`sec/p3_penrose.py`)

**The idea.** Mining the hole. The idea: one right triangle. Its long side is a spinning hole's mass, one leg is locked behind the outer horizon's area, the other is spin; mining swings the mass down onto the locked leg. Dropped onto the mass, the corner cuts it in the ratio of the two horizons, and at the edge the cut is at one half. The same triangle is then a sheet of the gauge lattice (its two levels are the two horizons, and the share that could be mined bounds every loop), and its angle is one plaquette, a page of a book whose other pages are a hole's further planes of spin: two more dimensions each.

**Voice.** A spinning hole is a flywheel. Run light both ways round a ring of mirrors. Far out, the two flashes part. Close in, space is dragged so hard that both go the same way. In there, energy can be negative. Seen from far off, energy counts how a thing moves through far-off time. Inside the shell, that time has tipped out of every possible future, and whatever fights the drag hard enough counts for less than nothing. So let something fall in and split. One piece drops through the horizon owing energy. The other climbs out with more than you sent in, and the hole pays, in mass and in spin. How much can you take? Short of quantum effects, the outer horizon's area can never shrink. So draw the mass as the long side of a right triangle. One leg is locked behind that area. The other is spin. Mine the spin, and the mass swings down onto the leg it can't pass. Drop a line from the right angle, and it cuts the mass in two, in the ratio of the two horizons, the two roots. More spin lifts the corner round its circle. At the top, the cold edge, the cut falls at exactly one half. Now take a sheet of the lattice, for the strong force's simplest cousin. It too has two levels, with flux and without, and they make the same triangle. Its rectangular loops are held below a power of the spin's share, and the power grows with the loop's area. So quarks there stay confined if that share dies away exponentially with the sheet's area. Where the twists are loosely held, which is called strong coupling, that's proved, and confinement holds for any number of colours. Where they're held tight, it's open. This hole turns in one plane. Read its spin as an angle, and it's something we know: the twist round one square of the grid. Add two dimensions, and a hole can turn in a second plane, at its own speed. Add two more: a third. Each plane reads as one more square, glued on along a shared edge. The squared shadows of the turns add up, and what stands above one half is the heat. Cold is one half again, now split among the planes. So the more ways a hole can spin, the more of it you can mine. But why does a horizon hold light at all? Follow a bundle of light as it begins to close.

**What rests on what.**

- in the ergosphere both senses of light round the hole go the hole's way; at its edge one stands still: the rates are the two null
  directions of the metric on a circle, (-g_tf +- sqrt(g_tf^2 - g_tt g_ff))/g_ff -> Vendor/Whole/Dec30/ShannonGravity/MirrorRing.lean
  light_round_iff, bwd_sign; d_t spacelike exactly there:
  Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean kerr_dt_pos_iff, kerr_dt_ergoregion. (Light is led round by mirrors: a circle
  is not a free path.)
- the tipping wedge is those two rates; red: the directions in it with negative energy -(g_tt + g_tf w), which exist exactly where
  d_t has left the wedge -> classical, from the same metric; split_neg_iff
- the split: a body of unit mass and energy at a turning point breaks into two flashes at turning points, energies (1 +- sqrt(2M/r))/2,
  one negative exactly inside the ergosphere -> PenroseProcess.lean split_energies, split_neg_iff, split_roots. Drawn at a = 0.99 M,
  r = 1.25 M: the three equatorial geodesics integrated from Carter's radial equation (Dec24/GravityLaw/KerrGeodesic/Carter.lean
  radial_equation), in Kerr-Schild coordinates; the body starts at rest far away. That no more than 20.7% can be gained this way:
  escape_le (not said)
- the hole then loses mass and spin -> penrose_step (L of the piece that falls in is computed: negative)
- the area does not shrink: Hawking's area theorem, classical physics (a hole that radiates loses area: 'short of quantum effects'); what it says about a step: area_grows_iff, area_fixed_iff
- M^2 = M_irr^2 + J^2/(4 M_irr^2), M_irr^2 = A+/16pi, and the other leg squared is A-/16pi -> christodoulou :104, irrSqInner_eq_rot,
  mass_sq_two_horizons. So the squares on the legs are the two areas (over 16 pi). Mining at fixed area is the limit of best steps
  (area_fixed_iff); then the gold circle, radius sqrt(r+^2 + a^2) = 2 M_irr, does not move
- the foot of the height cuts the long side as the squares of the legs, r+ : r- -> irrShare_eq, irrShare_area (shares of M^2), with
  Euclid's theorem; the height is a/2, so the corner on its half circle is the spin. One half exactly at the edge: irrShare_eq_half_iff.
  On the hole of a prime the share is the larger root over the sum: irrShare_hole
- the lattice here is SU(2), not the strong force's SU(3): the bound needs a centre element z, z^2 = 1, acting as -1 (hzz, hωχ of wilson_le_mined')
- a sheet's two levels (no flux, flux) are a hole's horizons at every coupling, on tori of even side
  -> SheetBound.lean sheet_pair_is_hole; Dec25/ToricCode/SheetHole.lean sheet_levels_flux
- every rectangle R x T (sides the lattice's side over powers of two, T at most half) has |<W>| <= C (mined share)^(RT/n^2)
  -> SheetBound.lean:94 wilson_le_mined'. The bars are share^(RT/n^2), without C
- quarks confined would need the share to fall exponentially in the sheet's area -> SheetBound.lean:21-25 (what is not here). Proved for SU(2) at strong coupling -> Dec25/ToricCode/WilsonArea.lean:82
  pairStiff_sheet_le, :94 wilson_area_strong; at weak coupling -> open (VortexArea; README claim 2)
- at strong coupling confinement holds for any number of colours: every SU(N), N >= 2, one constant for all of them, the rectangles as above, |<W>| <= (N^2 + 1) (1152 eps)^(RT),
  eps = 1 - e^(-2 beta), 576 eps <= 1/2 -> Dec25/ToricCode/CentreArea.lean:78 wilson_area_strong_su, from :63
  wilson_area_strong_centre (any group with a scalar centre element of prime order); the cost of the twist itself, for every power of it: :50 centre_deficit_area. "Confinement" is Wilson's criterion for still quarks: loops fall with
  their area. The ring of colours: the twist is multiplication by a root of one, drawn as the step from each colour to the next -> schematic
- the shares drawn for the growing sheet are those of SU(2) on the two-dimensional torus, sum over odd k of W_k^A over the sum over all k,
  W_k = I_(k+1)(b)/I_1(b), b = 20, where the fall is a theorem -> TorusSheet.lean torus_stiffness_le_tension; labelled on screen
- the angle at the corner: cos = M_irr/M = r/sqrt(r^2 + a^2), the half trace of the SU(2) plaquette (r + i a)/sqrt(r^2 + a^2)
  -> MyersPerryProcess.lean mpIrr_ratio, mpIrr_share_kerr; Dec25/WeakCoupling/GluedHole.lean plane, c0_plane (a reading of each plane at the horizon)
- in 2n + 2 dimensions a hole can spin in n planes at once, each at its own rate -> Myers and Perry 1986, classical; the tree's horizonFn takes
  any spins a_1 .. a_n, and any set of turns is some hole's: GluedHole.lean:140 every_glue_is_a_hole. Drawn first as the hole: Kerr's skins (M = 3/2,
  a = sqrt 5/2) with a belt of dust for each plane; each belt starts still and turns without moving the others. Schematic, said on screen: the
  planes meet in one point only, which three dimensions cannot show; the rates are not to scale, and the skin drawn stays Kerr's outer one, closed
  into the gold ball with turning meridians that p3_ladder draws for the same hole
- each plane of a Myers-Perry hole reads as one plaquette, and one more adds two dimensions; kappa r + 1/2 = sum of cos^2
  -> GluedHole.lean:78 temperature_is_plaquettes, :109 glue_plane, every_glue_is_a_hole. A reading of the horizon, not a claim that a
  lattice state is a hole
- cold exactly when the squares add to one half; with all spins equal (the bars; unequal spins are not covered by mpIrr_extremal): 1/sqrt(2), 1/2, 1/sqrt(6) of the mass is locked in 4, 6, 8 dimensions
  -> MyersPerryProcess.lean planes_share, mpIrr_extremal, cell_numbers

**Changed from the last cut.** (27 December) beat 6 says what strong coupling is, twists loosely held; beat 7 says plaquette in words, the twist round one square. (26 December) confinement at strong coupling for any number of colours, end of beat 6. Before that: the higher-dimensional hole is shown before its pages, spinning in one plane, then two, then three, and each plane lifts off it to become its page; the area meter is gone (nothing said what it was); the squares on the legs of the triangle are the discs of the two horizons, carried over; the sheet grows while the share dies; every picture is timed on its word.

## III.5 Focus, and repeat (`sec/p3_focus.py`)

**The idea.** Focus, and repeat. One runaway law: light that begins to converge must focus; water runs by the same law; a steady source and the quadratic decides whether anything can rest; twist lifts a bundle off the line and saves it. Zoom and twist together make a picture that repeats inside itself; glue one repeat and it is a torus, and a universe's history is a path on one. A lens and a gap then make every move of the half-plane.

**Voice.** Take a bundle of light that has begun to converge. In flat, empty space you can say exactly where it meets. Ordinary matter can only bend the rays further in, so they meet even sooner. It is a loop like the whirl's. The faster the rays close in, the faster the closing grows. A drop of water follows the same law, with pressure in place of matter. But pressure can push either way, and that is part of why water is harder. Near a black hole, light cones tip, until light aimed outward stands still. It stands in two places, the two horizons: the roots of our quadratic. Turn the dial. They meet at the edge, and leave the line. Now no outward light can rest: all of it runs away. What saves a bundle is twist. Let the rays turn a little as they go, and they slide past one another: a narrow waist, and the bundle opens again. Twist is a second direction. An untwisted bundle is a point sliding along a line, straight into the focus. Twist lifts it off the line, and it passes over. The two lost roots left the line the same way. Now let zoom and turn go together. Watch light creep away from the edge of a spinning hole. After every full turn the picture is the same, only larger: a staircase that never ends. The claimed collapse of water has that shape too, smaller at every step, with its arms moved on. Cut out one step, and glue its two rims, since they carry the same picture. You get a torus, and zooming forever is just going round it. When the hole's pull and spin are equal, that torus is a square, rolled up. The history of a flat universe of light and vacuum energy runs round the same square torus. By light's own clock, from the Big Bang to infinite size is half a turn. In Penrose's idea the other half is the next universe. On this torus, two steps bring you back to the start. One last machine: a row of lenses. A gap slides the bundle's point along, a lens swings it round. One standard gap and one standard lens, in every order, carry a single tile over the whole half-plane. That is where the two horizons live, and where we go next.

**What rests on what.** (T = theorem of the tree, C = classical, S = the same shape only)

- Converging light cannot be followed past 2/|theta(0)|, and matter only shortens that -> T Vendor/Whole/Dec25/PenroseFocusing/Focusing.lean:83
  penrose_focusing, with Raychaudhuri's equation and "matter focuses" (R >= 0) as hypotheses; in empty space it is attained -> T :98 sachs_solution
- "The faster the rays close in, the faster the closing grows": rho' = rho^2 -> T :57 focusing. In water the gradient A of the velocity along a
  path has A' = -A^2 - (Hessian of the pressure) + viscosity, so B = -A has B' = B^2 + ... -> C; the pressure term has no sign -> C. The tree proves
  nothing about solutions of Navier-Stokes. The drop on screen: the model with pressure pushing equally all round (restricted
  Euler), where the self-feeding shape is the flattening drop, not the lengthening one -> C, a model
- Light aimed outward stands still at the two horizons and falls inward between them -> T Vendor/Whole/Dec25/PenroseFocusing/HorizonCollapse.lean:144 one_number,
  :136 opening_eq; Focusing.lean:277 trapped_iff. Drawn: M = 3/2, a = sqrt 5/2, the hole of lambda = 6, q = 5, in the time v - r
- What rests under y' = y^2 - lambda y + q is a horizon, r = y/2 -> T RicciFocus.lean:222 horizon_flow; past the edge every solution of this law (light aimed outward, not things in general) runs away in finite time
  -> T RicciFocus.lean:204 forever_iff, :187 life_of_energy. As the dial turns the picture passes from the hole's own speed to this law; same resting places
- Twist: rho0/(1 - rho0 s) is infinite at a real s exactly when rho0 is real -> T Focusing.lean:108 twist_never_focuses. Straight rays on a hyperboloid -> C
- The bundle is a point tau, a length s of space is tau + s, focus = 0, width = |tau| -> T Lens.lean:71 flight_smul, :85 bench_never_focuses
- "Left the line the same way": past the edge the roots are M +- i sqrt(a^2 - M^2), a mirror pair off the real line, as the point tau of a twisted
  bundle is off it -> algebra, with :85. Drawn at the height of the bundle's own point; the same way, not the same point
- Light leaving a spinning hole goes out along rho e^((kappa + i Omega) s), rho its distance from the horizon, and after a full turn it is the same,
  larger by e^(2 pi kappa/Omega) -> T HoleComplexTime/ComplexTime.lean:141 ray_turn; :334 every_step_occurs (a hole with the step 4: a/M = 0.9765). That
  Kerr's outgoing principal light does this just outside the horizon -> C, integrated here from the metric: 4.0000 for one turn, to leading order in rho.
  It is light that does this; someone hovering beside the hole sees a sky of one size. The flashes drawn are a made-up pattern of light
- The staircase that never ends -> T Vendor/Whole/Dec25/PenroseFigures/ImpossibleStaircase.lean:120 hole_staircase, :136 kerr_impossible, :146
  every_staircase_is_a_hole
- The claimed collapse of water repeats smaller and turned -> S, claimed (p1_fluids); not the same equation. What any such path is
  on all scales together, a circle if the turn closes and a torus if it does not -> T Vendor/Whole/Jan01/LightVortex/ReturnTorus.lean limits_circle, limits_torus; theirs is the circle. One return, smaller and turned,
  is the nome of that torus -> T step_is_nome, beside turn_is_nome below. OpenAI's paper V (28 December 2026), Corollary 7.8, says it of the fluid itself -> claimed
- One step with its rims glued is a torus -> C (the punctured plane modulo a scaling); unrolled by the logarithm it is a rectangle, one side the full
  turn, the other the zoom in that turn, in the ratio kappa/Omega, pull over spin;  its nome is one over the step -> T HoleComplexTime/ComplexTime.lean:326
  turn_is_nome; it is square exactly when pull and spin are equal, M^2 = 2a^2 -> T :273 equal_rates_iff (with every_point)
- The flat universe of light and vacuum energy, a'^2 = a^4 + 1 in conformal time, runs round a closed path on y^2 = x^3 - 4x -> T AeonCurve/Epochs.lean:34 constraint_iff_epoch,
  :90 aeonCurve_zero; that this curve is the square torus -> C (j = 1728; T TwoHorizons.lean:410 corner_j at the corner i). The same shape, not a map
  between the two space-times
- Finite conformal time from the bang to infinity -> T AeonCurve/Length.lean:72 aeon_length; HoleComplexTime/GaussMean.lean:294 aeon_life, pi/agm(2, sqrt 2)
- Which circle of the torus carries the path is a choice of origin; the mirror universe (Boyle and Turok) is the opposite circle, not drawn
- The step to the next universe is half a turn, and two bring you home -> T AeonCurve/Crossover.lean:164 epochPoint_crossover, :205 bang_add_bang, :221 two_crossovers;
  that there is a next universe -> Penrose's proposal, not established;
  in it the universes never come back: what closes after two steps is the path on the curve, not the history of the world
- One unit gap and one unit lens make every move of the modular group -> T Lens.lean:144 unit_bench; the tiling -> C
- The two horizons are the points i r+/a, i r-/a -> T HoleComplexTime/TwoHorizons.lean:72 flip_swaps_horizons

**Changed from the last cut.** (27 December) a breath after the lines that carry the chapter; words and pictures as they were. Before that: the bundle is the one the section before ends on; one gauge shows the runaway in place of an unlabelled clock; the dial is on screen when it is turned; the untwisted point falls into the focus first, then the twisted one passes over it, then the roots leave the line; the torus is shown unrolled beside itself; the circles round the root, which nothing explained, are gone.

## III.6 Where the flip lives (`sec/p3_modular.py`)

**The idea.** The home of the flip: a grid of points has one shape and many descriptions; shift and flip are the two ways to change the description; sew up one tile and every point of the bag is a shape. The two horizons of a hole are one point of it. The viewer should come away knowing why a flip on a half-plane is natural (it is a change of the step you call the unit), why the two horizons are "the same" (turn the tall cell a quarter, shrink it, and it lies on the flat one), and why the circle is a fold (there the two steps are equally long).

**Voice.** Where does that flip live? Take a grid of points. Turn it and scale it until one step is a unit long. Then the tip of a second step is a single point, and that point is the grid's shape. But you could pick other steps. Lean the cell over by one: it's the same grid, and its shape has moved one to the right. Or make the second step the unit. Turn, shrink, and it's the same grid again, only now a high shape sits low. That's the flip. Shift and flip forever, and one grid becomes a swarm of points, one in every tile. They all move together, so one tile already holds every shape. Now fold that tile down the middle and sew it up. The straight sides match by the shift, the round bottom by the flip. You get a bag with an endless neck, and each point of it is a shape. Back to the black hole. In units of its spin, the two horizons multiply to one. So mark each distance as a height: one sits high, one low, and the flip lays the tall cell exactly onto the flat one. Two horizons, one shape. For the hole of the prime five, there's more. Five flat cells stack into the tall one, so every fifth row of the inner grid is the outer grid. That's the way down at one prime again. Spin the hole faster. The points meet, then, past the limit, part along a circle. There the two steps are equally long, so trading them only mirrors the grid. The edge is a fold. On the bag, the hole comes down one edge and turns the corner at its limit. And the bag is just two triangles, sewn edge to edge. Keep one, and you have a billiard table.

**What rests on what.**

- a grid with one step scaled to 1 is the tip tau of a second step, a point of the upper half-plane -> classical
- shift tau -> tau + 1 and flip tau -> -1/tau describe the same grid (up to turning and scaling), and they generate all changes of
  description -> Vendor/Whole/Dec25/PenroseFocusing/Lens.lean:144 unit_bench, :135 S_eq_bench (from a unit gap and a unit lens);
  SL2Z_generators in Mathlib
- one tile holds every shape once (off its edges) -> classical (Mathlib ModularGroup.fd); drawn: the orbit of one tau, computed
- the tile folded down its middle line and sewn is the surface; the straight sides match by the shift, the bottom arc by the flip
  (on |tau| = 1, -1/tau is the mirror image) -> classical; a sphere with one cusp and corners at i and rho. The bag is drawn from the
  tile's own coordinates; its neck has the width of 1/height as in the hyperbolic metric, up to a power: schematic scale
- in units of the spin the horizons multiply to one; mark each distance as a height (r/a goes to the point i r/a: our choice, not a
  property of the hole, whose own two periods give another lattice, Dec25/HoleComplexTime/ComplexTime.lean timeLattice), and the flip
  exchanges the two points
  -> Vendor/Whole/Dec25/HoleComplexTime/TwoHorizons.lean:56 points_mul, :72 flip_swaps_horizons
- two horizons, one shape -> TwoHorizons.lean:351 same_curve (the two curves have the same j)
- the hole of the prime 5 (dial 6 = 5 + 1): horizons at i sqrt5 and i/sqrt5; the outer grid is every fifth row of the inner one,
  and has its shape -> TwoHorizons.lean:149 rung_fricke, :130 fricke_fixes_inner_iff (Fricke's flip of level N fixes the inner horizon
  exactly when the areas are as N to 1); this is only the way down of the step. Read on the grids: {1, i sqrt5} = i sqrt5 {1, i/sqrt5}, of index 5 in {1, i/sqrt5}
- the two points meet at the centre i of the flip exactly at the spin limit; past it the hole has no horizon, and the roots are on the circle
  -> TwoHorizons.lean:77 horizons_meet_iff, :482 horizon_wall
- on the circle the two steps are equally long, so the flip only mirrors -> classical (|tau| = 1)
- the bag is two copies of the half tile sewn edge to edge, and the half tile is the billiard's table
  -> Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean:310 isFundamentalDomain_tile
- the opening and the end of beat 2: the point travels from tau to -1/tau by the turn of the half-plane about i, a quarter of which is the flip
  -> algebra (turn_about_i)
- the last picture: the hole's point leaves the bottom edge as a ball, along one half circle of the plane folded into the triangle (computed), and
  stops where p3_billiard's ball starts (START there); which half circle is our choice

Refined (2026-12-26): every picture is timed on its word; the section opens on the last picture of p3_focus and its two horizons trade places; both
horizons fly to the one point of the bag; the rows between drain away on "the way down"; the two equal steps swing onto each other on the circle; at the
end the bag is opened into its two triangles and one stays, where the billiard's table stands. Words unchanged.
Changed from the cut before: the flip was a swirl of an unlabelled grid; now it is a change of unit step, seen on the grid itself. "Two
doughnuts of the same shape" was asserted; now one cell is turned onto the other. Fricke's flip is replaced by what it says for grids (every
fifth row). The surface was a flat outline; now the tile is folded and sewn in space. The genus-three K3 surface is dropped (its index 96,
genus 3 and 4 cusps, computed again here from its
cosets, are right, but they are a computation, not a theorem of the tree, and the old drawing was not that surface).

## III.7 A universe on a billiard table (`sec/p3_billiard.py`)

**The idea.** What bounces on the triangle: a universe near its Big Bang, first as a ball, then as a wave, then as a gas of primes. The viewer should come away knowing that the table is the space of shapes of a universe (the box and the ball are one integration of Einstein's equations), why a note sits on the line one half (a drum with no leak has real frequencies), and why a wave on this table carries one dial setting for each prime (a sum over neighbours that is always the same multiple).

**Voice.** What bounces on that table? A universe. Run one back toward its Big Bang: one direction stretches while two squeeze, until curvature pushes back, and they trade. Follow only the shape, and it's a ball on a table with three walls, one for each direction. If space is empty, closed and the same at every point, Einstein's equations almost always settle onto exactly this. Forget which direction is which, and the table folds down to our triangle. Unfold the mirrors instead, and the zigzag is one perfect arc. Latham Boyle and Neil Turok put a mirror image behind the Bang. Use the rim as a ruler for the universe's size. One edge of the triangle reflects it through the Bang, another trades large for small. Both together are our flip. Make the ball quantum, and it's a wave, held still at the walls like a drum skin. Fold out the mirrors, and one note fills the plane. Nothing leaks through the walls, and the table is too narrow for a slow note, so none can swell or die away. That pins every note to the line at one half. And no note slips away up the neck, however high its pitch. And the whole road, from Einstein's equations to these notes, is now one theorem: quantum gravity near the Bang, at a single point of empty space, once you choose how to make it quantum. And the table knows the primes. Inside a grid sit three grids twice as sparse. Add the wave over those three neighbours, and you always get the same multiple of the wave where you stand: a dial setting. Every prime gives one, always short of the number of neighbours: that's proved. And for this note, at every prime we've computed, the roots land on the circle. Whether they always do, for every note, is Ramanujan's question here. It's open. Sean Hartnoll and Ming Yang read this as a gas, a particle for each prime. Try it on a wave that's flat everywhere, out past the edge. Each extra one adds in the same direction, and at one temperature every prime piles up without end. Inside the edge, each arrives turned, and the sum curls up. So the table's points are shapes of grids, and its notes hear the primes. And the ball just goes on bouncing. What would bring it to rest?

**What rests on what.**

- run toward the Bang, a vacuum universe has one direction that stretches and two that squeeze, and they trade at a bounce
  -> Vendor/Whole/Dec24/GravityLaw/Root/Path.lean:70 RootI (kasner_isVacuum_iff, BianchiTwo.bounce_law, bkl_is_taub_transition)
  Drawn: b'' = wallForce(b), dewitt(b') + wallPot(b) = 0 (BianchiNine/Vacuum.lean:32, :36, :242 bianchiNine_gauge_isVacuum_iff) integrated once;
  the box's sides are exp(2.2 (1/3 - beta_i/sum beta)), beta = -b: a log scale with the overall shrinking taken out; the ball is
  planePt(beta) (BianchiNine/HalfPlane.lean:36)
- the table has three walls, one for each direction; ordering the directions folds it to the half tile
  -> BianchiNine.lean:52 table_of_bianchiNine, :69 configuration_space
- in empty, closed space, the same at every point (vacuum Bianchi IX), the equations almost always settle onto the billiard
  -> BianchiNine.lean:188 approach (every limit of rescalings is a billiard), :243 approach_inside_iff (it is inside the table exactly
  when no two scale factors are equal: that is the "almost always"). In the picture the solution and the ideal ball are compared
  in `prepare`; their largest distance over the unfolded stretch is stored as `gap`
- unfolded, the path is one geodesic, a half circle -> BianchiNine.lean:188 approach (last clause, UnitGeodesic); classical unfolding
- Boyle and Turok's universe has a mirror sheet, a -> -a, and a duality a -> 1/a (equal constants)
  -> Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:33 turokX_inv and its docstring, Dec25/AeonCurve/Crossover.lean:197 epochPoint_sheet
- the two together are a -> -1/a, the flip -> Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean:99 sky_crossM, :144 crossM_mul_sheetM,
  :157 quaternion_relations. The rim is only our ruler for the size. On the rim of the half-plane they are the reflections in the edges x = 0 and |z| = 1: elementary
- the wave vanishes on the walls and fills the plane by reflection -> Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean:154 exists_hecke_wave
  Drawn: the lowest odd wave, R = 9.5337, by Hejhal's method (scripts/explainer/maass.py)
- every note is on the line one half: no leak makes its eigenvalue s(1 - s) real, and a real one below a quarter would still be off the
  line (a slow note, s between 0 and 1); the table is too narrow for that, the eigenvalue is at least 4 pi^2
  -> Dec21/BilliardBound/WaveDoor.lean:90 eigenvalue_ge, :108 wave_on_half_line. Drawn: the bar up to sqrt(4 pi^2 - 1/4) = 6.26; the evolution is unitary, with
  frequency Im s -> Dec24/GravityLaw/Evolution.lean:216 energy_spectrum, Root/Complete.lean:47 evolution_complete
- no note slips away up the neck: for a basis of odd Hecke waves, each of size one, the part above the height Y >= 1 is at most 2^32 Y^(-1/4), the same bound for
  every wave, so for any share there is one height that serves them all -> Dec25/NoEscape/Join.lean:30 cusp_integral_le, :54 noEscape. Drawn: the first seven notes
  (Hejhal's method, `neck_data`) up to y = 3.6, and for each the share that lies above a height, by the table's own area; a higher note does reach farther up. That the notes
  spread evenly in the limit is open (`LimitsAreArea`) and is not said
- from Einstein's equations to these notes in one theorem -> Dec24/GravityLaw/Root/Path.lean:70 RootI, 45 clauses with no hypothesis; with the walls derived from the
  potential and the energy's square plus a quarter as the table's Laplacian: Dec26/GeneratorSquare/Walls.lean:101 RootI_quantised (:88 quantised_table), AnyFamily.lean:60
  generator_sq_all, :108 wheelerDeWitt_all (every state evolves by the quantised constraint). Its scope: one point of space, that is, universes that are empty, closed and the same at every
  point (said in beat 1), near the Bang. "Once you choose how to make it quantum": the wave operator of the DeWitt metric, its ordering, and the sector odd under
  the relabellings are taken, not derived (LIVE_PROOF.md, 1, "What RootI does not say"). It is a conjunction of theorems. All points of space at once: open, `RootII`. The field of points
  under the frame -> schematic
- a grid has p + 1 sublattices of index p; the sum of the wave over them is lambda_p times the wave -> HeckeWave.lean:154 (last clauses),
  Dec24/GravityLaw/CoverJoins.lean:50 coverOp_eq_heckeOp. Drawn: every point of the right-hand plot is computed at that moment's z
- the dial's number is always short of the number of neighbours, for every odd note and every prime, |lambda_p| < p + 1 -> Dec25/ColeyProblems/RamanujanBianchi.lean:321
  lam_lt. Drawn at the prime two: the line there would be if the wave were the same at all three neighbours as here; then the far end p + 1 on the axis of the circle, where
  the edge is 2 sqrt p, at the primes up to 17 (it runs off the page). Ramanujan's bound is the stronger one, |lambda_p| <= 2 sqrt p
- for this wave the roots are on the circle at every prime drawn (2 to 97) -> computed (Hejhal); for every wave and prime: open,
  Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson
- the gas is Hartnoll and Yang's; trying it on the flat (constant) wave is the project's: its dial stands at p + 1, past the edge
  2 sqrt p -> Dec13/ShtukaRungs/ShtukaRungs.lean:52 photon_hecke_poly (the tree's nickname for it is the photon; it is not light).
  At each prime its particles pile up without end exactly at s = 1, the same s for all primes
  -> Dec23/ChemicalPotential/ChargedGas.lean:198 photon_condenses; inside the edge the potential is imaginary, a phase -> :209
  ramanujan_iff_imaginary; the pair of phases converges down to s = 1/2 -> :186 prime_summable_iff (real part 0), :247 pole_re
  Drawn: arrow k of a chain is x^k, x = p^(1-s) for the flat wave, p^(1/2-s) e^(+-i theta_p) for this wave, 1/s the temperature
  (Hartnoll and Yang, The Conformal Primon Gas at the End of Time, 2025)
  The loose balls on the levels before the arrows stand for the particles; where they are along a level means nothing. Arrows are added one at a time
- the last picture is the ball of beats 0 to 2 again, on the table with three walls that the next section opens on: the same solution, moved by one of
  the table's six symmetries (a turn, a mirror or both, the three directions renamed), so that it ends where that section's ball begins

**Changed from the last cut.** the neck, the road and the far end are new (end of beat 5, beat 6, start of beat 8), 26 December. Before that: the pictures are timed on their words; the whole ruler of sizes is carried by each reflection; the last beat folds the half table out to the table with three walls. Before that: three bars on sine curves stood for the universe; now box and ball are one solution. "Swapping the sheets is the very same flip that swaps the horizons" was wrong as stated: the sheet swap is a -> -a, the exchange of the two turning points (and of the horizons) is a -> 1/a, and the flip is the product. "The pole of the zeta function is a condensation, all the light piling into one state" is replaced by what is proved: at s = 1 the quanta of the flat wave condense, at each prime. The dial setting was a picture of one number; now it is measured, as the slope of a line that the moving point draws.

## III.8 The flow that rounds space off (`sec/p3_ricci.py`)

**The idea.** The Ricci flow: the billiard's universe under the other law. One push, read as a change of speed, makes the shape bounce forever; read as a speed, it makes the shape round and ends it in a finite time. The viewer should come away knowing why the flow rounds and ends things (nothing can overshoot, and curvature feeds itself by light's focusing law), what that has to do with the light cone (outside it the flow closes down onto the cone, inside it opens forever), why it answers Poincare's question, and that the notch of the Yang-Mills section is this flow on the group's own three-sphere.

**Voice.** That ball never settles down. Draw its universe as a blob with three widths. Curvature pushes on each. For Einstein, a push changes the speed, so as it all shrinks the widths overshoot and trade, again and again. Now let the very same push be the speed. Nothing overshoots. The longest width gives way first, the blob grows rounder as it shrinks, and in a finite time it's gone. That's the Ricci flow. Why must it end? The tighter space curves, the faster it tightens: the runaway law that focused our light. Among blobs that start with the same overall curvature, the round one lasts longest. Light shows it too. Straight light rays, woven round one point of flat space-time, make a narrow waist, like our twisted bundle. Let it flow. Every ray keeps its slope and slides in, until all of them lie on the light cone. There it ends. Inside the cone is a bowl: Henri Poincaré's half-plane, the home of our billiard table. It curves the other way, so the same flow, at the same pace, opens it forever. A sphere closes instead. Poincaré asked: if a closed space of three dimensions lets every loop be pulled shut, must it be a sphere? On a doughnut, some loops catch. Richard Hamilton's idea was to let the space flow until it's round. A neck may pinch first. Grigori Perelman showed how to cut there and go on. If every loop pulls shut, every piece is gone in a finite time, and each one is a sphere as it goes. So it was a sphere all along. One dimension up, with spheres pulled shut as well as loops, a machine-checked claim says no, for smooth spaces. Back in three dimensions, that sphere is also inside the simplest Yang–Mills theory: it's all the twists one side of the grid can have, and the tighter they're held, the bigger it is. Step back to a coarser grid, and it shrinks, nearly as this flow shrinks a sphere. That was the notch. The existence proof follows it only part of the way down. Whether there's a gap is decided further on, and that's open. The two laws even meet. Turn Einstein's time imaginary, into one more direction of space, and his equations contain the flow: the shrinking blobs nest, and fill a patch of empty world, in four dimensions. Read another way, the blob's whole life is a point sliding down Poincaré's half-plane, one shape of grid after another. So what do all the grids look like together?

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here; HF = Vendor/Whole/Dec25/HalphenFlow, PF = Vendor/Whole/Dec25/PenroseFocusing, VJ = Vendor/Whole/Dec25/VortexJoins)

- one push, two laws: `wallForce` is the acceleration of the logarithms of the three widths in Einstein's vacuum equations and their velocity in
  the Ricci flow -> T HF/ClosedUniverse.lean:124 one_force_two_laws, :101 isRicciFlow_still_iff. Both in the clock of the billiard; in its own
  clock the flow has the same push divided by the square of the volume. The Ricci blob is drawn against its own clock, its arrows scaled to the largest
- the start: widths 1 : 1.35 : 1.73, the worked example of ClosedUniverse.lean's docstring -> N, life 1.8322 (docstring 1.83), bound 2.254
- Einstein's blob: b'' = wallForce(b) with the constraint, toward the Bang, by `sec.p3_billiard.universe` -> N; the constraint holds to 1.3e-3 at worst
  and 1.6e-12 in the median, and an independent integration, run to log s = 2.4 (the first three bounces), gives the same shape to 4e-4. The starting speeds are a choice (the constraint
  leaves a circle of them). Drawn on a log scale without the overall shrinking; at the start that is the true shape
- "again and again": every such solution with three different widths approaches a billiard -> T Dec24/GravityLaw/BianchiNine.lean:188 approach, :243
  approach_inside_iff; that the bounces never stop -> C. Under Einstein's law this universe shrinks away too: what never rests is its shape
- the table's point is a function of -b, the logarithms in a chosen unit of length; both balls use the same unit -> the drawing's choice. On the table
  even a blob that shrank without changing its shape would drift to the middle; so the right-hand beads stand at the differences of the
  logarithms, the shape alone, and it is they that show the rounding. The two laws run on clocks of their own, as the screen says
- nothing overshoots: the unevenness never grows and the order of the widths is kept -> T HF/ClosedUniverse.lean:210 aniso_antitone, :222
  aniso_rate_neg, HF/WholeLife.lean:302 order_kept; ends round -> T HF/EveryUniverse.lean:223 uni_ends_round. "The longest gives way first" -> N
  (at the start the other two widths still grow a little)
- gone in a finite time when the curvature starts positive -> T HF/UniverseLife.lean:22 universe_life (less than 3/(2 R(0)))
- curvature feeds itself by the focusing law rho' = rho^2 -> T PF/RicciFocus.lean:61 einstein_flow_is_ray, for spaces curved alike everywhere; for the
  uneven blob R' = 2 |Ric|^2 -> T HF/ClosedUniverse.lean:231 scal_rate; one proof bounds both lives -> T RicciFocus.lean:130 ricci_life
- of blobs that start with equal scalar curvature ("overall curvature") the round one lasts longest -> the bound with T VJ/RoundThree.lean:141 roundThree_posDef_iff (R = 6, life
  1/4 = 3/12). Drawn: scalar curvature 1 at the start, lives 0.768, 1.219, 1.5; the green outline is the mean width -> N.
  False at equal volume: widths 1 : 1 : 6 last 1.445 times as long as the round blob -> N
- the light cone: in flat space-time with two directions of space, q = x^2 + y^2 - z^2. The surface q = R^2 has Ric = + g/R^2 and flows by
  R^2 -> R^2 - 2t; the bowl q = -L^2 is the half-plane, Ric = - g/L^2, and flows by L^2 -> L^2 + 2t; so q falls at the rate 2 on both sides, and
  Penrose's position -1/(2 lambda) is -q/2 -> C, recomputed here from the metric tensors; NOT in the tree, which has the abstract statements:
  T VJ/RicciHomothety.lean:118 isRicciFlow_of_isEinstein, :203 halfPlane_ricciFlow, :215 tile_area_flow, RicciFocus.lean:68 flow_position, :74
  flow_ends_iff, :84 halfPlane_position. Showing the flow as nested surfaces is the picture's choice: only the inner metric is determined
- the lines on the outer surface are light rays, slope 45 degrees at every size -> C (computed); the same ruled surface as the twisted bundle in p3_focus
- the flow keeps every light cone -> T RicciFocus.lean:163 cone_iff, :173 ricci_on_null, for Einstein metrics only (a change of scale); false in general
- curvature here is that of the metric space-time induces; to the eye both surfaces curve otherwise -> said on screen
- the bowl's tiles are drawn about the centre of the billiard's table; in gold that table, 0 < x < 1, |z - 1/2| > 1/2, with its three walls, as in beat 0
- it is not one flow running through the cone: the outer surface has one direction of time, the bowl none. One rule on each side, one clock
- Poincare's question, about closed spaces of three dimensions; Hamilton's flow (1982); Perelman's surgery and proof (2002 to 2003) -> C, not in the tree
  and not claimed by the project
- when every loop can be pulled shut the flow with surgery is gone in a finite time, and what goes is spheres -> C (Perelman 2003; Colding and
  Minicozzi). A piece that is all neck and cap need not get round first, so the voice says "a sphere as it goes", of its kind, not of its shape
- one dimension up loops are not enough: a sphere times a sphere is closed, four-dimensional, lets every loop be pulled shut, and is no sphere; if every sphere in it can be
  pulled shut as well, it has the shape (the homotopy type) of the four-sphere -> C (Hurewicz, Whitehead). The loop and the sphere that close on screen, and the ball in the dashed
  ring that stands for the space in question -> schematic, said on screen. "A machine-checked claim says no, for smooth spaces": a smooth closed four-dimensional space with the
  homotopy type of the four-sphere that is not smoothly the four-sphere; OpenAI, 4 December 2026, and a second Lean proof by Levent Alpöge, 7 December; both checked by Andrew
  Sutherland (math.mit.edu/~drew/exotic4sphere, 8 December 2026) -> claimed: the written papers have no outside review yet (arXiv:2612.09805); nothing of it is in the tree (moved here from
  p1_burst). As a space without its smoothness it is a sphere (Freedman, 1982): hence "for smooth spaces"
- the dumbbell: the Ricci flow of a three-dimensional space ds^2 + psi^2 (round two-sphere), pinch included -> N (`neck_flow`; on the round sphere it
  gives the exact radius to 2e-4 and the end at 0.2494, exact 0.25). The cut is made by hand, with a round cap: a stand-in for Perelman's
- loops on surfaces stand in for loops in three-dimensional spaces -> schematic, said on screen
- the twists of one side form a three-sphere -> C (SU(2)); its curvature is one number times its metric -> T .lake/ym_gap/YMGap/RicciFlow.lean:94
  ricciForm_eq (Milnor's formula taken as the definition). A step to a coarser grid is the flow of the leading term, exactly -> T :154
  hatBeta_coarse; of the coupling itself up to a bounded drift ("nearly") -> T :179 transfer_ricci. The coupling is the size squared: even notches
- the existence proof follows the flow only down to its reference level, whose size squared is above 650000 -> RicciFlow.lean, "What this is and is not",
  and extinction_gt; the leading term continued would vanish -> T :210 flow_extinction. Past the line on the bars nothing is proved, so bars, grid
  and sphere are ghosts there; how many bars stand before the line is the drawing's choice. A gap: open, and no gap follows from the flow
- "the tighter they're held, the bigger it is": the size squared is the coupling's inverse, so the sphere is drawn growing while the spread keeps its size;
  the yellow blocks are the notch, the same drop at every step -> hatBeta_coarse, schematic in scale
- the spread of the twists has a fixed size when the sphere is measured by the coupling -> C (leading order at weak coupling); drawing schematic
- the two laws meet: the squared widths under the flow solve Einstein's equations with the force times -4, a rate 2i of time -> T HF/ImaginaryTime.lean:97
  flow_mixmasterAt; the converse is false (the flow is some of the solutions), hence "contain"
- the light that runs inward over the rings is the same life again, from the start to the end -> the drawing
- the nested blobs are a patch of four-dimensional vacuum -> T HF/Instanton.lean:280 flow_ricci_flat. Drawn: semi-axes 2 e^(2c), the fourth distance is twice the
  flow's own time (N dt = 2 ds, from :276 instanton) -> N. Laid flat the rings are a map: true
  only for the round blob, whose space is flat -> T HF/Graviton.lean:450 flat_iff_round. The arrow runs from the outer ring to the end, along the
  short axis: 3.645 drawn, 3.664 true. Only a patch: outward from this blob the space goes on for 0.68 and there its curvature is infinite -> N
- the whole life is a point sliding down the middle line of the half-plane -> T HF/WholeLife.lean:284 ricci_flow_whole_life (one Moebius map, the point
  stays on the axis), HF/ModularUniverse.lean:195 uni_shape. It carries the ratio of the differences of the three faces, so it is not the point
  the same blob has on the billiard's table ("read another way"). Down, from 0.845 to 0.508, and it stops at an ordinary point -> N, lambda checked against theta functions to 1e-15, one Moebius map to 4e-9
- the grid of the point iy is the rectangle 1 by y -> C
Not used: the unevenness is the scale squared times E4 (HF/UniverseCurve.lean:66 theta_invariants), which counts E8's points
(Vendor/Nov02/CascadeBridge.lean:848 thetaE8MF_eq_E4_vendored); true, checked, and it needs a picture of its own.

**Changed from the last cut.** (27 December) the claim one dimension up comes here from p1_burst, at the end of beat 6; beat 7 goes back to three dimensions in words. The section was new on 26 December.

## III.9 The outside of a knot (`sec/p3_knot.py`)

**The idea.** The outside of a knot: a lattice in the plane is two complex numbers, and the only pairs that are not lattices are those where a cube equals a square. Two dials locked at two turns against three draw a trefoil on a doughnut, so the space of all lattices is what is left of the three-sphere when a trefoil is taken out. The viewer should come away knowing why a knot appears at all, what going round it and along it do to a lattice (a full shear, half a turn), that the surfaces it bounds are made of the billiard's tables, and that the loops on them, rung by rung, link in the pattern of E8.

**Voice.** Give every grid, every lattice, its own point, and together they fill a space. What does it look like? Give each lattice two arrows, made by adding up one over a power of every one of its points. Shear it, and the arrows move. Almost any pair of arrows belongs to a lattice. The exception is when the cube of one equals the square of the other: there the lattice has collapsed to a single row. That locks the arrows together. Two turns of one for three turns of the other, drawn on a doughnut, is a trefoil knot. So, by a classical theorem, the lattices of one size fill everything outside this knot. Shear one by a full step, and it's the same lattice again; its point has gone once around the knot. Turn it through half a circle, and it's the same lattice again; its point has run the whole length of the knot. The lattices whose cube misses the square in one chosen direction form a surface, and the knot is its edge. Turn every lattice, and the surfaces turn like the pages of a book. One page is twelve of our billiard tables, sewn into a torus with a hole. It has two loops. They link once, so they act like two arrows at an angle, and make the hexagonal lattice. Raise the power: cut the knot, add a third of a twist, glue it back. Every rung adds two loops. The links make D four, then E six, then E eight, the lattice one bit built. Take two copies of the space around that last knot, join them through a page, and you have Poincaré's sphere: a dodecahedron where you leave by one face and come back through the opposite one, a tenth of a turn round. It sank his first guess: every loop in it bounds a surface, and still some can't be pulled shut. Now draw which loop links which. It's known that the same grid sits inside the Grassmannian, where physicists compute how particles scatter, and the project proves the match, at every rung there is. This shape has a corner for every way six particles, kept in order, can branch. Give its corners, edges, faces and inside their weights, and they add up to an average: how far the one state that no step changes stands from all the rest, cubed, if the rest are spread in the usual way. The nearest of them is the gap.

**What rests on what.**

- a lattice is pinned down by g2 = 60 sum w^-4 and g3 = 140 sum w^-6, and every pair with g2^3 != 27 g3^2 comes from exactly one lattice
  -> classical (uniformisation); that a lattice never has g2^3 = 27 g3^2 is the nonvanishing of the discriminant, in Mathlib
  (`ModularForm.discriminant_ne_zero`), with E4^3 - E6^2 = 1728 Delta (`Vendor/Whole/Dec24/LehmerClasses/EisensteinWeights.lean:163 deltaZ_spec`)
- the arrows are the partial sums over the lattice's own points, nearest first; every lattice is rescaled so that |g2|^2 + 27 |g3|^2 = 1
  -> computed here (`chain`); the sum was checked against the q-series used for speed (`point`)
- as the second basis vector goes to infinity the lattice becomes one row of points, and there the cube equals the square -> classical; computed
- turning a lattice by phi turns g2 by -4 phi and g3 by -6 phi, so the one-row lattices, whose two sizes are fixed, trace the curve with two turns
  against three on a torus: the trefoil -> classical (Milnor); computed here from the row itself
- the space of lattices of a fixed size is the three-sphere minus a trefoil -> classical (Quillen, Milnor)
- a shear by one full step gives the same lattice, and the loop it makes links the trefoil once; half a turn gives the same lattice, and that loop runs
  the length of the knot, linking it six times -> classical; both linking numbers computed by Gauss's integral (1 and 6)
- the surfaces arg(g2^3 - 27 g3^2) = const fibre the outside of the knot and the knot is the edge of each (Milnor's fibration); turning every lattice by
  phi carries the page at angle a to the page at a - 12 phi, so a twelfth of a turn is one full round of the pages -> classical; the pages drawn are the
  exact fibres, meshed by u = x^3/(x^3 + y^n) = j/1728 (`page`)
- a page is a torus with one hole and is tiled by twelve half tiles, the billiard's tables: the six-fold cover of the modular curve -> classical; the
  tiles drawn are the sign of Im j on the page
- the two loops on the trefoil's page have linking form [[2, -1], [-1, 2]], the hexagonal lattice -> computed here by Gauss's integral; as the Milnor
  lattice, `GrassmannCluster/Milnor.lean:128 milnor_base`
- (signs: the curve drawn is x^3 + y^n = 0; turning y by a fixed angle, an isometry of the sphere, makes it the x^3 = y^n written on screen)
- x^3 + y^n for n = 2, 3, 4, 5: a trefoil, three linked circles, the torus knots (3,4) and (3,5); one more power is one more third of a twist of three
  strands; gcd(3, n) circles; a page has 2(n - 1) loops -> classical; computed
- those loops' linking forms are A2, D4, E6, E8 -> `Milnor.lean:128 milnor_base` for the Sebastiani-Thom form `milnorBP`; that the loops drawn have
  exactly that form is computed here by Gauss's integral on the pages (n = 2, 3, 4, 5). The eight loops drawn for E8 are closed curves on the page of the
  (3,5) knot whose links are exactly the E8 diagram (found by search, `LOOPS`)
- the double cover of the three-sphere branched along the (3,5) knot is Poincaré's sphere, the dodecahedron with opposite faces glued by a tenth of a turn
  (its first homology vanishes and its fundamental group, of order 120, does not; it is Poincare's own counterexample of 1904 to his first
  statement -> classical; the loop drawn is the axis from a face to the opposite one, closed by the glueing)
  -> classical (Brieskorn; Seifert-Threlfall); its lattice has determinant 1: `Milnor.lean:173 milnor_E8_det`
- the grid of links is the grid of the Grassmannian Gr(3, b + 4)'s first seed -> known: Jensen, King and Su tie Gr(k, n) to the curve x^k = y^(n-k);
  the match is proved, for every rung b with no upper limit and up to the signs (-1)^(i+j) of the loops, in `Milnor.lean:103 milnor_ladder`: two
  tables of whole numbers are equal, entry by entry. One is the loops' (`milnorBP`): Sebastiani and Thom's formula, 1971, taken as the definition,
  not derived from the surfaces (the note on screen says whose rule it is; at four rungs the loops drawn were measured to have it, above). The other
  is the grid's (`allPlus (grid 2 b)`), the first seed's quiver written down; that this grid is the Grassmannian's is Scott's, classical, and the voice says "known".
  Eight particles at the fourth rung; the node labels are the rectangle seed's triples (classical, Scott)
- the associahedron of the hexagon has 14 corners (the planar branchings of six particles), 21 edges, 9 faces -> computed; with weight (q - 1)^dim the
  corners, edges, faces and inside add up to the mean of the cubed distance (q + 1 - 2 sqrt q cos t)^3 over the semicircle law
  -> `Dec25/PositiveGeometry/AssociahedronHecke.lean:417 faces_weight_eq_moment`; shown at q = 5: 14 + 84 + 144 + 64 = 306, and the average is 306
- the average is over the semicircle law (Sato-Tate, the tree's `haar`), not over a list of actual states, and the voice and the screen say so; that
  actual states stay inside the band is Ramanujan's bound, the next section's subject
- the smallest of those distances is (sqrt q - 1)^2, the gap -> `AssociahedronHecke.lean:436 faces_weight_bounds` (`LadderGap.gap_le_rotEnergy`)

**Changed from the last cut.** (27 December) beat 11 in plainer words, the same claim; that it is proved is in the claims above, and the law is named on screen. (26 December) beat 10 says the match is proved, and whose rule for the links it takes. Before that: every picture is timed on its word, the grids stand where the section before leaves them, each point's share is seen flying into the sum, each rung's diagram lights up as it is named, and the eye closes in on the gap at the end. Before that: "turning the lattice once goes round the knot" is now two statements, a full shear goes once around the knot, half a turn goes along its whole length; the pages are lit surfaces with the knot as edge, not point clouds; the knots change by cutting, twisting and gluing, not by a cut in the film; the E8 diagram is read off eight real loops; the Euler-product sentence is gone (it had no picture).

## III.10 How fast does a step forget? (`sec/p3_gap.py`)

**The idea.** How fast does a step forget? One even state that every step leaves alone, and everything else dying at a rate. Shown on a real network (supersingular curves modulo 313, joined by steps at five), explained by the two roots, then read as physics: the same picture is one tick of time of a gauge field, and on a coarse grid the project's proof that the pattern dies is a bill one can add up around a single side.

**Voice.** Every step mixes things up a little. How fast does it forget? Here's a real network. Each ball is a curve, and each line is one step at the prime five. Put a glow on one ball, and let every step share it out. One state never changes: the even one, every ball alike. We'll call that state light. Everything else is a pattern of too much and too little, and it dies. The two roots say why. The even state has roots five and one. Every other pattern's roots are mirror images on the circle, so their sum falls short. That shortfall is the gap. There's a way to say it without roots, and it goes back to Henri Poincaré. Paint the balls however you like. Every line is strained by the difference between its ends. Weigh the strain against the spread, and no pattern falls below one straight line. Its slope is this network's own gap. That's how we use him: strain adds up one link at a time. Take a wave on a line, with one weighted average taken out. Slide a copy along it, and charge for every mismatch, and extra each time it has slid by the logarithm of a prime. If no such wave falls short, however wide, that gives the Riemann hypothesis again. Now read it as physics. Let each ball be a snapshot of a whole field, and each step one tick of time. How fast patterns die is the mass of the lightest particle. On a coarse grid, the project proves they die. Refresh the sides of the squares one at a time, sweeping back through time. If the sides were strangers, one sweep would wipe the pattern out. But every side in a snapshot sits on six squares. Through each one, its sides remember a little for each other. Charge each square at its worst, and the bill runs far over. So use the trick from the fluid proof: average first. Let the other sides swing, most of the pull cancels, and the bill comes to just under one. Just under is enough. Every sweep loses a fixed share, however big the box. But make the grid finer, and the pull grows. With only two dimensions, the force and its closest cousin, a field of arrows free in space, both keep a gap on every grid, however fine. In four, out on the fine grids where the real world lives, a rough way of coarsening always lands where the gap is proved. For the grid itself, what's missing is Poincaré's inequality with a share that holds in every box. The gap is still open. One picture, then, for curves, for fields, and for points of space loosely tied: one state that no step changes, and a gap below it. And those two roots, five and one? One stretched, one squeezed. That's a change of speed.

**What rests on what.**

- the first second is the last picture of p3_knot; that 26 of its dots become the balls is a change of picture, not a claim
- the network: the 26 supersingular curves in characteristic 313, six steps at five from each -> computed in `prepare` (Sage, BrandtModule(313),
  Hecke matrix at 5: symmetric, rows 6; the prime is 1 mod 12, so every curve weighs the same). Positions are a drawing
- the even state is kept, every other pattern shrinks by at most 2 sqrt5/6 = 0.745 a step, at every prime level ->
  Vendor/Whole/Dec25/PictureJoins/WalkRatio.lean:271 brandt_hasRatio_every_level_supplied, from Dec23/FltInputs/EveryLevel.lean:21
  ramanujan_every_level. The bars are the computed pattern; this network's slowest ratio is 0.703
- the even state's roots are 5 and 1, all others lie on the circle of radius sqrt5 -> computed here from the 25 other eigenvalues; the gap is
  2 sqrt5 (cosh eta - cos theta), Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean:158 gap_eq
- strain against spread: for a pattern f with its average taken out, half the sum over the steps of the squared differences is at least
  (1 - r) times the sum of squares, r the slowest ratio; and the bound on the ratio says the same thing (network version of Poincare's
  inequality) -> .lake/ym_gap/YMGap/LatticeClasses.lean `Walk.poincare`, SpectralTriple.lean:170 gap_iff_poincare; at every prime level
  Vendor/Whole/Dec25/ThresholdJoins/BrandtGap.lean. The points are computed patterns of this network, the line has the slope 1 - 4.219/6 = 0.297
  of its slowest pattern, on which the point ends (Ramanujan's bound guarantees 0.255). The cloud leans to slow patterns; those with a strain past the
  top of the picture are not drawn. The gap of the beat before (1.528 = 6 - 2 sqrt5, or 0.255 of six) is the least any such network can have
- the same for a wave on a line -> Vendor/Nov07/MagicMap.lean `widen_core_iff_poincare`, `riemannHypothesis_of_poincare` (if for every
  n >= 2 no even smooth wave of width log(n + 1) with int g e^(-w/2) = 0 falls short, the Riemann hypothesis follows; an implication: the hypothesis
  is proved otherwise, and for all n the tree has the inequality only from it, Vendor/Dec13/TieOut.lean:1231; outright at n = 2). Strain: the
  mismatch of the wave with its copy slid by u, int (g(w) - g(w + u))^2 dw, charged e^(-u/2)/(1 - e^(-2u)) du for every u and log p/sqrt n more at
  u = log n, n = p^k. The wave is even, as wide as log 30 (the case n = 29), with int g e^(-w/2) = 0; its strain is 23.8 (over the spread) against the
  21.28 asked for. The pile, the charges and the line are computed; the grey hill is cut off at the top, where it grows without end. The curve
  under the wave is the running sum of g e^(-w/2): it ends at nought. At "however wide" the wave is widened from log 30 to log 44 and everything
  is computed again at every width; the strain stays above what is asked for (29.2 against 26.4 at log 44); once above 25 the pile's scale follows it
- his inequality for the field: at every coupling, in every finite box, with a share that shrinks as the box grows -> TripleRatio.lean:238 slice_poincare; along the
  family to the continuum (weak coupling) -> open, TripleJoin.lean:832 FamilySlicePoincare. The green line that sinks as the box grows is that share (schematic,
  said on screen), the red one what is missing
- a snapshot per ball, a tick of Euclidean ("imaginary") time per step, rate = mass of the lightest particle -> `transfer`, `HasRatio` (Dec23/TransferOperator/KernelGap.lean:28),
  `UniformGap` (LatticeGap.lean:248); the mass is minus the log of the ratio, per tick, classical
- the project's proof of the gap of the SU(2) lattice theory in four dimensions, 0 <= beta <= 2/5, one ratio for boxes of every side from 3 up
  -> Vendor/Whole/Dec25/PatchGap/SlabSU2.lean:391 uniformGap_two_fifths, and its parts:
  (that a gap exists at strong coupling is classical: Osterwalder and Seiler, 1978; the range, uniform in the box, is the project's)
  . refreshing a side = averaging the pattern over it given the rest; what is lost is `lossMap`; one sweep in order of time carries the pattern
    one slice nearer (PatchDecay.lean `sweep_deep`) and costs a fixed share (PatchCriterion.lean `sweep_contract`, `cov_decay`)
  . sides that share no square cannot help each other (HeatL2.lean `loss_pair_nonneg`)
  . a side within one moment lies on at most two squares in time and four in space (SlabCells.lean `cell_sum`)
  . the pull of two sides of a square: 0.1395 with the other two held, 0.0555 with one averaged, 0.026 with both (QuatPlaq.lean `cor_held`,
    `cor_one`, `cor_two`); the band is drawn to these numbers
  . so a time square takes 0.1395 and a space square 0.18 (SlabSU2.lean `loss_time`, `loss_space`; FourLinks.lean `four_links`), and
    2 x 0.1395 + 4 x 0.18 = 0.999 < 1; charged pair by pair a space square would take 3 x 0.1395 (FourLinks.lean, docstring) and the bill is 1.95
  for any number of colours, on a shorter range: every SU(N), 0 <= beta <= 1/14, uniform in the box -> Vendor/Whole/Dec25/SpectralWeight/SlabRatio.lean:461
  uniformGap_fourteenth (the tick on the ruler)
- with only two dimensions both keep a gap on every grid: the SU(2) field at every coupling, one gap for slices of every length -> Dec24/TwoDTransfer/WilsonSlice.lean:209
  uniformGap2D (the ratio is reached: sliceKer_ratio_attained); arrows of three components or more, at every coupling, with a rate that does not depend on the side
  of the torus -> Dec23/RotorGap/TorusGap.lean:170 rotorGap2D (for arrows of two components, confined to a plane, it is false when beta is large, classical; the label
  says "free in space"). The gap is per step of the grid, and it does shrink as the grid is cut finer. That the arrows are the force's closest cousin is the physicists' usual
  view, classical. Drawn: squares with independent twists of the weight e^(beta cos), beta = 1.6, 6.4, 25.6 for 6, 12, 24 to a side (exact in two dimensions), and their gap
  -log(I2/I1) times the side squared, computed; arrows from a small simulation (heat bath, beta 1.2, 1.4, 1.55); their two levels are schematic, said on screen
- in four dimensions a rough way of coarsening always lands where the gap is proved: from Wilson's SU(2) weight at every coupling, some number of steps of Migdal and Kadanoff's
  coarsening gives a weight for which the four-dimensional theory has a gap uniform in the box -> Dec25/WeakCoupling/BlockGap.lean:83 mk_uniformGapW, :70 mk_infl. The step is
  exact in two dimensions and an approximation on this grid; what it says about the grid itself is `BlockRateAbove`, a hypothesis, not proved (:133 uniformGap_of_blockRate): the
  dashed way back with its question mark. Drawn: the steps from 2.5 computed from the definition (`rough_steps`: nine, ending at 0.01; the first goes up a little), each at the coupling
  where Wilson's own weight has the same first coefficient; the squares carry twists of that coupling
- "what's missing is his inequality with a share that holds in every box": the uniform gap is exactly one such share for all large boxes ->
  Dec25/PictureJoins/PricePerTransfer.lean:453 uniformGap_iff_price
- one picture for curves, for fields, and for points of space loosely tied: one lemma, gap times what is off the even state <= what a step loses ->
  PricePerTransfer.lean:99 price_of_ratio, with its three cases :301 brandt_price_every_level, :430 ym_price (SU(2) to 2/5), :388 heat_price_uniform (a ring of billiard tables,
  gravity's points, weakly coupled: one constant for any number of them, from Dec25/CircleBox/SpaceGap.lean:47 exists_uniform_gap). The lemma carries a gap over, it makes none; the
  three levels drawn are schematic
- "one state that no step changes": the network's and the field's is the same everywhere or nowhere nought; the tables' is not even: every state of theirs vanishes on the walls
  (Dec24/GravityLaw/ManyPoints/WaveProducts.lean, waveF_wall), so each table is drawn with p3_billiard's lowest note, the lowest state of tables that are not tied at all; weakly
  tied it is near that -> schematic for the tie
- the last second: the balls line up as the flat crystal p3_ladder opens on; a change of picture, not a claim
- the averaging idea is from the fluid paper -> PatchCriterion.lean, "Where the idea is from" (none of their code is used)
- past 2/5 the bill of this estimate runs over -> the same formulas (TwoSpin.lean `kapp`, and the algebra of `four_core`) evaluated past the
  range where they are proved; the method stops there. The gap at weak coupling -> open (README "What is open", 1). Computer simulations of
  the continuum run at beta near 2.5 (sec/p1_yangmills.py), the right end of the ruler, which is to scale; OpenAI's family at much larger ones (dag/YM_MAP.md 8.4)
- the first sweep drawn moves the pattern one slice back and leaves it fainter (`sweep_deep`, `sweep_contract`); the second is the case of sides
  that share nothing -> schematic drawing
- how much the glow fades from slice to slice -> schematic drawing (the proved share is tiny: 0.001/576)

**Changed from the last cut.** (27 December) beat 1 names the state that no step changes "light", for the rest of the film; until there and in p3_ladder the word is only used of rays. (26 December) the flat grids, the rough coarsening and the three worlds with one picture are new (beats 10 and 11); the range for any number of colours is on the ruler. Before that: Poincare's inequality (beats 3 and 4) is new. Before that: the ring of dots with an invented rate is replaced by a real network with its computed patterns; the table of four rows ("proved", "open") by the proof itself. The vacuum energy beat is dropped (it belongs to the universe, not to the gap), and the boost and the ranks 18 and 26 are left to p3_ladder.

## III.11 A step is a change of speed (`sec/p3_ladder.py`)

**The idea.** The step is a change of speed: two different lattices, one plane added, are one lattice seen in two states of motion. The idea is shown first where all of it can be seen: the smallest pair of flat crystals joined by a step at two (x^2 + xy + 6y^2 and 2x^2 + xy + 3y^2). With one plane of space and time added both are the same lattice in ordinary spacetime (three directions of space, one of time), and its rays of light, drawn as balls, spell the first crystal from one state of motion and the second from the other; the map between the two views is the slide, boost, slide of the proof, applied to every ray. Then the ladder: 8, 16, 24, and with the plane 10, 18, 26. Then 32, where the corner rule of a plaquette takes over and repeats.

**Voice.** So what is a step, really? Take a flat crystal. Throw out half its points, and bring in new ones, halfway between. You get a different crystal: in the first the beads touch, in the second they never do. No turn will make them match. Now add a plane to both: one direction of space, one of time. It brings a new move, the boost. One light ray doubles, the other halves, and the points slide along hyperbolas. Alone, the boost misses the grid half the time. But let the crystal take its step at the same moment, and every miss cancels. So the two crystals are one lattice in spacetime, seen at two speeds. These balls are its rays of light, and the big gold ones spell the first crystal. Slide, boost, slide: the same balls, the second crystal. That's proved for every prime, so it climbs. In eight dimensions E eight is the only one of its kind. In sixteen there are two. In twenty-four, twenty-four, and only Leech has nothing short. Add the plane, and each floor is one lattice: ten, eighteen, twenty-six. String theory lives in ten dimensions and in twenty-six, and eighteen is the lattice of charges where its two heterotic versions, on a circle, become one. Now count the steps out of a floor, and a black hole turns up. The count is a sum of boosts. One of them stands still, and in eight dimensions three move. And a black hole in eight dimensions can spin in three planes: the pages of our book. Add the plane, and both gain one. Both count the independent turns that space allows. Then thirty-two. Three E eights need a twist to make Leech. With four, the twist drops out, and what's left is a rule for the corners of a square: all four match, up to an even step, and together they add up to something even. That rule builds E eight itself, from four planes. Four boxes of the simplest gauge field obey it where they share a face. And it repeats: four, of four, of four. One step, one change of speed, one rule at the corners. Now put the primes together.

**What rests on what.**

- a step at 2: keep the points that pair evenly with v, add the points halfway along v -> the definition,
  Vendor/Whole/Dec14/AbsoluteShtuka kneserM, kneserL'; here L = x^2 + xy + 6y^2, v = (1, 1), checked in `prepare`
- the two flat crystals are different: nearest points at distance 1 in the first, sqrt 2 in the second -> computed here; classical
  (discriminant -23, the smallest genus of plane lattices with two of them, listed with Sage)
- lattice + plane: the step is slide (shear), boost, slide, for every even lattice and every prime
  -> Vendor/Whole/Dec24/D16Rung/Rank18.lean:392 map_nbrIso (L need not be unimodular), :240 nbrIsoInv (the map drawn)
- the boost stretches one light ray by p and shrinks the other by p, moving points along hyperbolas -> Rank18.lean:127 boostU,
  :171 formU_boostU, :180 boostU_lorentz, :85 formU_lorentz
- the two factors p are the step's two halves, down by p and up by p -> Vendor/Whole/Dec24/PlaneJoins/ShtukaStep.lean kneser_shtuka_plane
- the boost by itself misses half of the grid; with the slides every point lands -> computed here on the points drawn
- the balls: one for each primitive light ray n of the lattice, at x/b, of diameter 1/b; gold when the lattice seen along that ray (n-perp mod
  n) is the first crystal, blue when it is the second -> computed (the ideal class of (x, b) in Q(sqrt -23)); classical picture
- E8 is the only even unimodular lattice of rank 8, there are two of rank 16 and twenty-four of rank 24, and Leech is the only one of
  these with no vector of squared length 2 -> Dec24/WittEight/Genus8.lean:52 isometric_rank8, Dec24/WittSixteen/Witt.lean:71 two_classes,
  Dec24/NiemeierClasses/NiemeierTheorem.lean:59 niemeierR, Dec24/PackingJoins/NiemeierKissing.lean:170; root counts 24h:
  Dec14/Rank24Ladder niemeier, niemeier_roots
- rank 10: E8 + plane (Rank18.lean:660 e8_plane); rank 18: E8 + E8 and D16+ one lattice (:634 e8e8_d16_one_lattice); rank 26: Leech and
  the Golay code's lattice one lattice (PlaneJoins/LeechPlane.lean:233 leech_one_lattice); fourteen more steps, each with its plane
  (NiemeierClasses/Class*.lean, *_plane); that all twenty-four become one -> classical (one even unimodular lattice of signature (25, 1))
- string theory: the superstring lives in 10 spacetime dimensions, the bosonic string in 26; 18 is a rank, not a spacetime dimension: on a circle
  the two heterotic strings are one theory, with the rank 18 lattice of charges, signature (17, 1) (Narain; Ginsparg) -> classical physics; that the 10 and the 26 here are those numbers for a reason -> a reading,
  said on screen
- the steps out of E8 at two are 135 = 16 + 20 + 34 + 65, that is 2^3 times the traces of the boosts by 1, 2, 4, 8; at every even rank 2m + 2 and prime p the
  count is p^m times the traces of the boosts by 1, p, ..., p^m, and all but the first move -> Dec24/PlaneJoins/CascadeSpins.lean:94 photonCount_boosts, :106
  boosts_that_move
- a hole in 2m + 2 spacetime dimensions spins in m planes, m + 1 once the plane is added, and both metrics solve Einstein's vacuum equations
  -> CascadeSpins.lean:137 spin_vertex_planes, :171 spin_vertex_myersPerry (Myers and Perry, 1986)
- "both count the independent turns that space allows": the 2m + 1 directions of space pair up into m planes with one left over -> classical: the count of
  steps is read by the principal SL2 of the rotations of 2m + 1 directions, the hole's own rotation group (cited in Vendor/Dec12/MyersPerry.lean, not proved there)
- three E8 make Leech with a twist, a fifth of a turn does it -> Dec14/Turyn/Turyn.lean:1257 leech_from_three_E8, Dec24/InversionPath/Gluings
  fiveTurn_isTurynTwist (C^6, a turn by 72 degrees in the Coxeter plane)
- with four copies the twist drops out -> Dec24/InversionPath/FourCorners.lean:520 twist_drops_out
- four copies on the corners of a plaquette, two conditions: every difference of corners in M ("all four match") and the corner sum in 2L: rank 32, even, unimodular, nothing
  short -> FourCorners.lean:63 four, :695 four_e8_lattice
- the same rule on four planes is E8: the four arrows have one parity of x + y, and their sum is in 2Z^2 -> FourCorners.lean:369 cA_plane.
  Both are needed: with the sum alone (1,0), (1,0), (0,0), (0,0) would pass, and there would be 48 vectors of squared length 2; with both
  there are none, and 240 of squared length 4 (counted in `prepare`; every vector drawn is one of them)
- SU(2), the simplest gauge group: four fluxes at a face of the 4D lattice cancel unless their sum is even; the three even patterns drawn do not
  cancel (their integrals are 1, 2, 1) -> FourCorners.lean:837 four_flux_even, :881 four_cubes_glue
- it repeats: rank 8 x 4^n, shortest squared length at least 2^(n+1) -> FourCorners.lean:821 e8_tower_min

**Changed from the last cut.** (27 December) the two labels "light" on the plane read "a light ray", since p3_gap has just given the word to a state. Before that: "26: Leech" is wrong and gone. Leech has rank 24; 26 is Leech plus the plane, where it is one lattice with its rooted neighbours. Rank 10 is E8 plus the plane and was missing, and so was rank 32. The corner rule is stated with both of its conditions. The boost picture had three dots on hyperbolas and no lattice.

## III.12 How the primes fit together (`sec/p3_euler.py`)

**The idea.** How the primes combine. Every dial before this section belongs to one prime; here they are put together, by sorting the grids in a grid. The idea: a grid six times as sparse is the overlap of one grid twice as sparse and one three times as sparse, in exactly one way. A walk along a line that is in neither meets every mix of "every second" and "every third" once; and the overlap remembers its pair, since the one grid is the points whose triple lies in it and the other the points whose double does. So a count of all the grids, the sparse ones weighing less, is an area, a box, a product with one side for each prime. Along one side the prime does get in its own way: roads meet, and taking back what is counted too often is the last term of the quadratic of p3_quadratic. So a side blows up at the first of that quadratic's roots, and its formula at both, the horizons: one spinning hole for each prime. The product then stops for one reason only, that there are infinitely many primes, and it stops in layers: every prime once gives out at one; every prime twice is the same sum with the exponent doubled, so it gives out at one half. The viewer should leave knowing why primes multiply, where the prime at the end of the quadratic comes from, and why one half is where the second layer ends.

**Voice.** Every dial so far belonged to one prime. But the primes never end. So how do they fit together? Look for grids inside a grid. Three are twice as sparse, four are three times as sparse. Lay one of each together, and the points they share make a grid again, six times as sparse. Every pair gives another, all twelve there are, once each. Walk along a line that's in neither, and each mix turns up once before they meet. And gold remembers its pair: three blue steps, or two pink, always land on gold. Different primes are strangers. So count every grid, the sparse ones for less. Put the twos along one edge and the threes along another, and the sum is an area. Bring in the fives, and it's a box: one side for each prime, multiplied. That's Euler's product. What's one side made of? One prime, again and again, and there the roads do meet: go down by two, twice, and three of the nine end on the same grid. Take back the extra ones, and the tower adds up to one over our quadratic. So a side blows up at the first of the two roots, and its formula at both. For the prime five, they're the horizons of the very hole we met. Each prime brings one spinning hole, and their towers multiply to the whole. Add up anything that a step only multiplies, and the dials move. Plain counting, or the shells of E eight, each on its own scale: every dial at the far end. A curve: all inside the edge. A note of the billiard: never at the far end, and inside too, as far as we've looked. So where does it break? Take a single row of points, with one grid inside it for each whole number. Add them up: that's Riemann's zeta function. No one prime breaks it: there are just too many. So peel them in layers: every prime once, twice, three times. Now let the sparse ones count for more. At one, the first layer gives out: double the digits, and it climbs almost the same step again, forever. The second counts each prime twice, so half the exponent does the same: it gives out at exactly one half. From the other side, the flip shows the same, and one half is the seam. Right of it, only the first layer could hide a zero. The product can't say: it stopped at one. The flip gets across, but only to say a zero has a twin. What settles it is the balance: a zero off the line would tip it. Every number system has a line like that, and so does every way of sorting by remainder, and every curve. With the lines all settled, the primes are as even as they can be, in every number system, and in every remainder class that has room for them. And the misses on every curve cancel just as well.

**What rests on what.**

- three grids twice as sparse, four three times, twelve six times, in the square grid -> listed by the code from their normal forms (a, 0), (b,
  d), a d = n, 0 <= b < d; Vendor/Whole/Dec24/GravityLaw/CoverL.lean:178 cover_count_all (sigma(n) of index n)
- each of the twelve is the overlap of one pair, once -> checked in `prepare` on the grids drawn; in the tree as a sum over covers of covers, each
  once, for coprime degrees: Dec24/GravityLaw/CoverAll.lean:341 coverAll_coprime
- a walk of six steps along a line that is in neither meets every mix of two and three once, so the overlap is six times as sparse -> the residues
  modulo six; the same step in the tree's proof: CoverAll.lean:68 sum_residues (under coverAll_coprime, through :105 blk_div_coprime)
- the pair is the only one: blue is exactly the points whose triple is gold, pink exactly those whose double is -> elementary (two and three are
  coprime); checked in `prepare` for all twelve pairs. The hops drawn are on the pair's own grid
- a sum over all the grids is the product over the primes of the sums over their towers -> CoverL.lean:164 cover_product, :125 wave_cover_sum;
  plain counting: :188 vacuum_cover_sum. The sparse grids must count for less: unweighted the sum is infinite, and not every function will do,
  only one that a step multiplies. Drawn: plain counting; the bars first count every
  grid once (sigma(n), the tallest always at one height), then a grid of index n weighs n^(-2.2) (the sum needs an exponent above 2); every area and
  the box are to that scale. For zeta itself: classical (Euler, 1737)
- down by two, twice: nine roads, seven grids, the doubled grid reached three times -> counted in `prepare`; CoverSum.lean:166 coverOp_coverSum
  (each grid two floors up comes back p more times: two extra on the second floor, six on the next; the lights run down the roads that count); the counts 1, 3, 7, 15: :57 cover_count
- the tower adds up to 1 / (1 - l x + p x^2) -> CoverEuler.lean:73 cover_euler, :142 cover_count_hasSum (counting: l = p + 1)
- the tower blows up at the first root it meets, the larger, and its formula at both; they are the horizons r = 1/(2x) of the hole of mass l/4 and
  spin root p / 2 -> CoverEuler.lean:158 euler_denominator_horizon, :165 euler_pole_iff_horizon. This is an identity for the denominator of one
  factor. For plain counting at five the quadratic is x^2 - 6x + 5, the very hole of p3_kerr (six grids five times as sparse). The sum itself runs
  only as far in as the outer horizon; from there on the drawn curve is the formula (dashed)
- plain counting has roots p and 1 at every prime -> CoverEuler.lean:178 vacuum_poles; the shells of E8, 240 sigma_3(n) vectors, have p^3 and 1,
  the far end when lengths are measured in powers of p^3 ("each on its own scale"; the scale is on screen) -> Theorems/Thm_RH_DLadder_rE8_eq.lean:33 rE8_eq. The figure is E8's 240
  shortest vectors in its Coxeter plane
- a curve's function is the product of its local factors, its dials inside the edge at every good prime ->
  Dec24/DensityFunctional/EulerLSeries.lean:80 hasProd_localFactor_lSeries; Dec14/FreyStitch/SpinCircle.lean hasse_bound; drawn: y^2 + y = x^3 -
  x, counted by the code, in the opening too. At 37, its one bad prime, there is no pair of roots and the dial is left empty and grey
- the note of the billiard: CoverL.lean:125 wave_cover_sum; its dials are Hejhal's numbers from p3_billiard, inside the edge at every prime up to
  97; for every note and prime: open, Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson. Never at the far end, where the number is p + 1: proved, for
  every odd note and every prime -> Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt
- the grids inside a row of points are one for each whole number, and their weighted sum is zeta, with one root for each prime -> classical
- layer k of the primes, the sum of p^(-k s), converges exactly for k s > 1; the first gives out at one, the second at one half, where it is the
  first layer's sum at one -> Dec24/PrimeLayer/DeepLayers.lean:53 layer_summable_iff, :65 critical_line_is_second_layer
- at one, twice the digits adds almost the same step again: the steps tend to log 2 (0.627, 0.680, 0.692, 0.693) -> classical (Mertens). Drawn:
  the primes with 1, 2, 3-4, 5-8 and 9-16 digits, from exact counts of primes (`prepare`); the steps past sixteen digits are log 2
- seen from the other side the second layer gives out at one half too, and that is the one point where neither holds ->
  Dec24/PrimeLayer/LayerLadder.lean:407 seam (for the layers from the second on)
- right of one half a zero of zeta is a zero of the first layer alone, continued -> DeepLayers.lean:249 firstZeta_zero_iff, :151
  deepSum_differentiable; there is none -> :253 firstZeta_ne_zero (from the Riemann hypothesis, proved)
- the product says nothing about zeros: it holds only right of one -> DeepLayers.lean:224 zeta_layers, :58 first_layer_iff
- the flip carries zeta across the strip, and says of a zero only that its mirror image is one too -> classical (Riemann, 1859);
  LayerLadder.lean:384 zeta_mirror
- a zero off the line would tip the balance: again and again it brings a surplus of primes into a stretch, which the size at infinity would have
  to pay for, and it cannot -> `PrimeTarget`, `seed_surplus`, `arithmeticBound`, `critical_line_of_comparison` (files in p2_price's docstring);
  dag/plans/2026-12-25_big_picture.md 3.3. The last picture is a schematic drawing (said on screen): all the primes on one arm and the ordinary
  size on the other, as in p2_balance; the dots on the line are the first eleven zeros (mpmath); two neighbours meet and leave the line as a pair,
  as in p1_riemann; the tilt and the red beads are drawn, not computed
- every number system has a line like that, and so does every way of sorting by remainder, and every curve: zeta's own line gives none of these bounds. The lines used: Dedekind's zeta
  function of the field (extended hypothesis, `RH.AlpogePortErh.erh`), the functions of the remainder's characters (`RH.AlpogePortTargets.dirichletCriticalLine`), the function of the curve
  (Dec26/CurveExplicit/CurvePrimeSum.lean:48 explicitInput_curve, `curveF_zero_re`) -> proved, all three. Drawn: the zeros up to 55 for the square grid's numbers and for
  sorting by four, which are the same two functions, zeta and one character's; up to 31 for y^2 + y = x^3 - x, whose lowest one stands at the foot: its rank is one (PARI, `prepare`)
- with the lines settled, square-root error for the primes (up to log squared) -> in every number field, Galois or not: Dec26/NFExplicit/RieszVonKoch.lean:931
  psiBoundK_all; in every remainder class prime to the modulus (the others hold one prime at most: "that has room for them"), one constant for all moduli:
  Dec26/PrimesInAP/PrimesInAP.lean:462 psiAP_bound_uniform. "As even as they can be", as in p1_riemann: that the error does reach the size of the
  square root again and again -> classical
- the misses on every elliptic curve over the rationals cancel as well: the sum of a_p log p up to x is at most C x log^2 x, where Hasse's bound alone allows x^(3/2)
  -> Dec26/CurveExplicit/CurvePrimeSum.lean:240 curve_trace_sum_bound. A curve's miss is p3_quadratic's
- drawn (`even_sums`, computed): (psi_K(x) - x)/sqrt x for the square grid's numbers and (psi(x; 4, a) - x/2)/sqrt x for a = 1, 3, x from 20 to a million on a log
  scale, walls at two square roots and at one; for y^2 + y = x^3 - x the sum over p up to 60000 over x, walls at 3, and the same sum with |a_p| (138 at the end). That
  they stay between those walls forever is not claimed; the theorems have log squared more. The curve's sum is drawn with the sign of p1_bsd: up is over, more points than one an hour

**Changed from the last cut.** (27 December) a breath after beats 2, 3 and 8. (26 December) the never-at-the-far-end clause of beat 6 and beat 10 are new; the beam leaves at the end and the line of zeros stays for p3_one.

## III.13 One mechanism? (`sec/p3_one.py`)

**The idea.** One dial: six of the pictures of this part, all computed from the same number, change at the same moment; then one dial for every prime, tied together by the balance; then what is open; then the answer so far, over the six pictures again, and the hand-over: the last of them, the sky, grows into the ball where Part IV begins. It opens on the last picture of p3_euler: the line of the zeros rolls up into the circle of the roots (x = q^s takes the line at one half to the circle of radius root q), and the other five pictures come up beside it. The viewer comes away with the claim made visible: the roots, the horizons, the two points of the modular curve, the flow with a steady source, the sky and the mined share are one quadratic. Nothing in the six panels is drawn separately; turn the dial past the edge and all six change together. The second half, the balance over the primes, is what the big proofs close on. What is a theorem and what is the project's picture is said in words.

**Voice.** So, are these proofs secretly one proof? Here is the best answer the project has. Six pictures, and you've met five of them. The roots of a quadratic. The horizons of a black hole. Its two points in the half-plane of shapes. Light, with a steady source. How much of a hole can be mined. And a new one: the sky you see when you speed up, or turn. All six are wired to one dial. None of them is drawn separately: each is computed from the same number. And at one setting, everything happens at once. The roots collide. The horizons meet. The two points touch. The resting places disappear. The sky stops zooming, and starts to turn. That setting is the edge, and its mirror is one half. That's half of the answer: one object, seen from six sides. The other half you've just seen: one of these for every prime, strangers to each other, and still the steps behind them have to balance. Whatever is lost at one place is made up, there or somewhere else. The proofs about zeros, about sums, about powers and about ranks all close on that balance. Nobody has yet written them as a single theorem, so one mechanism is a picture with many proved parts, and still a claim. And the open questions sit where the picture says to look. Is every note of the billiard inside the edge? Does the gap survive at the strength of the real world? Can gravity be made quantum at every point of space at once? What is the law of the steps beyond eight dimensions? And will the claim about fluids stand? So that's the answer so far. One object, with six faces, and one of them for every prime. And behind every face the same motion: a zoom, and past the edge, a turn. But this is only the outline. We went by black holes, universes and empty space very fast. The next two parts go back, and go inside. First, that turning sky, up close.

**What rests on what.**

- the roots of x^2 - l x + q leave the line for the circle of radius root q exactly when l^2 < 4 q -> classical (Vieta)
- the horizons of the hole of mass l/4 and spin root q / 2 are half the roots -> `HeckeHoles.kerrDelta_hole`
- the horizons as points i r/a of the half-plane: on the axis with two horizons, on the unit circle past full spin, meeting at i ->
  Vendor/Whole/Dec25/HoleComplexTime/TwoHorizons.lean:72 flip_swaps_horizons, :482 horizon_wall, horizons_meet_iff
- y' = y^2 - l y + q has a solution for all time exactly when 4 q <= l^2 -> Vendor/Whole/Dec25/PenroseFocusing/RicciFocus.lean:204 forever_iff
- l / root q is the trace of a boost of the sky outside the edge and of a turn inside it -> Vendor/Whole/Dec25/PenroseSky/Sky.lean:373
  ramanujan_iff_sky_turns, :280 boost_sky
- the share of M^2 that cannot be mined is the larger root over the sum, one half at the edge ->
  Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean:443 irrShare_hole, :479 irrShare_edge
- one dial per prime for a real curve, y^2 = x^3 - x: every dial inside the edge -> classical (Hasse); the point counts are computed here
- what is lost at one place is made up at others: the change of degree of a lattice modification is a sum over its places ->
  Vendor/Whole/Dec14/AbsoluteShtuka: `degChange_eq_sum`, `balanced_iff`; the bars under the beam -> schematic drawing
- the closing step of OpenAI's proofs for zeros (extended Riemann hypothesis), abc, Beal and the rank is written in the project as the
  balance of degrees of a lattice changed at finitely many places; no single theorem has them all as instances -> big picture §3.3;
  `total_drop_le`, `frey_szpiro_legs`, `flagMod_degChange`, `quotMod_degChange_eq_sum`
- "one mechanism" is the project's picture and a claim (README claim 6), not a theorem -> claimed
- open: Ramanujan's bound for the waves of the table (`RamanujanPetersson`); the four-dimensional gap at weak coupling (`UniformGap`); gravity quantised at all
  points of space at once (`RootII`, Vendor/Whole/Dec24/GravityLaw/Root/Theory.lean:78, a statement for the metrics with one direction of dependence, not proved; at one
  point it is a theorem, Root/Path.lean:70 RootI); the law of the steps above rank 8, as one object at every rank (Dec15/GlobalShtuka/GlobalShtuka.lean:540, :644
  RungNodes: the steps themselves and their balance are proved at every rank 8k, `rungInf_balancedInf`; what is asked is the count of steps between all the lattices of a
  rank and its Frobenius equation; dag/STATE.md, "above rank 8"; rank 8 itself has no hypothesis); the claimed blowup of Navier–Stokes, two proofs, neither with an outside review that was found (p1_fluids) -> open
- "behind every face the same motion": the dial's number, over root q, is the trace of a zoom of the sky outside the edge and of a turn inside it -> Sky.lean:373, :280, above; the
  other five pictures are drawn from that number and do not themselves turn (past the edge there is no hole left to mine). "One object, with six faces" is the
  project's picture, as said in beat 5
- the three pictures that run past in beat 8 are a few seconds of p3_kerr, p3_billiard and p3_ricci
- the last picture is p4_join's `sky`, which p4_turn opens on; the flat field of stars of the sixth picture becoming the ball is a change of picture, not a claim
- the five windows: gravity's is a sheet of small billiard tables, one lit (a point of space, proved), the others joined to it by dotted threads -> schematic; the wave and the settings of its dials, prime after prime, are Hejhal's numbers of p3_billiard, on the edge's circle at every
  prime up to 97 (always: open); the turning figure is E8's 240 shortest vectors in its Coxeter plane; the two levels and the swirl -> schematic

**Changed from the last cut.** (27 December) the tree has gone to the film's last chapter, p5_tree; beats 7 to 9 hand over to Parts IV and V instead. (26 December) a fifth open question, gravity at every point; "the law of the steps" for "the object" beyond eight dimensions. Before that: three words around a circle are replaced by the demonstration itself, one dial driving six computed pictures.


---

# Part IV · Deeper: Turok and the turn that changes time

## IV.1 Zoom and turn (`sec/p4_turn.py`)

**The idea.** Zoom and turn: the one motion under everything so far. An observer who speeds up sees the stars gather ahead, one who turns sees them go round; on a flat floor under the sky both are multiplication by one complex number. A quarter turn of that number makes a turn out of a zoom, and a circle of time out of a rocket's hyperbola: the Wick rotation. The step at a prime is the same picture: its even state is a zoom, the others only turn, and the gap is the space between their shadows. The viewer should come away knowing why a ball that rushes past still looks round (a circle's shadow is a circle, and speed only shrinks the floor), what the Wick rotation is as geometry (one surface, two cuts), and why there is a gap at all (a zoom's shadow falls past one, a turn's short of it).

**Voice.** What's the one motion under everything so far? Look up. Here's the whole sky as a ball. You're at the centre, and every star is a direction. Speed up, and the stars crowd toward the point ahead. Turn instead, and they circle round it. Now let a ball rush past. Speed squeezes its length, so it ought to look flattened. But in nineteen fifty-nine, Roger Penrose saw that its outline stays perfectly round. Here's why. Put a lamp at the point behind you, and let every star cast a shadow on a flat floor. The ball's outline is a circle, and it casts a circle. Speeding up only shrinks the floor, and a shrunken circle is still a circle. So on the floor, the motion is a single complex number. Push its real part, and the sky zooms. Push its imaginary part, and it turns. Push both, and every star runs along a spiral. The claimed collapse of water moves like that too: smaller at every beat, and turned. Then a quarter turn of that number makes a turn out of a zoom. What would that do to time? Take a rocket that never stops pushing. Its path through space and time is a hyperbola. Tip its time a quarter turn, into the imaginary direction, and the path closes into a circle. That's the Wick rotation. You can also match them, speed by speed. A straight line from the far side meets the path once, and the circle once. The faster the rocket, the wider the angle, up to a quarter turn, for light. And the angle's shadow is the pace of the rocket's clock: the shorter, the slower. Now back to a step at a prime. Its even state is a zoom, so its shadow falls past one. Every other state inside the edge is a turn, and its shadow falls short. They can never meet, and the space between them is the gap. Read on the sky, the even state zooms, step after step. The others, as long as they stay inside the edge, only turn it, from one hand of the dial to the other. Give time its quarter turn, and time becomes a circle. What is it like to live on a circle of time? Warm.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here; all paths under Vendor/Whole/)

- a change of observer moves the point w of the sky to (aw + b)/(cw + d) -> T Dec25/PenroseSky/Sky.lean:165 sky_moebius; speeding up along the axis by the
  rapidity e and turning about it by f is w -> e^(e + i f) w -> T :287 boost_event, :280 boost_sky. The pole drawn is the point ahead and the picture's
  coordinate is one over the conjugate of the file's, so it goes to e^(-e + i f) times itself: the shadows shrink toward the pole and turn the same way
- (at "its outline" the sky comes round by 0.489 and tips by 0.388, so that the outline's middle faces us and the circle is seen as a circle -> N)
- the outline of a ball in motion is a circle on the sky: every Lorentz map takes circles to circles -> T :207 ball_stays_round (Penrose, 1959; J. Terrell the
  same year, C). That what an eye sees is this map, light travel time included, is Penrose's argument -> C, not in the tree (the file says so). The small ball
  beside the sky is squeezed by 1/cosh of the same rapidity -> C
- the reason given: the shadow from the point behind (stereographic projection) takes circles to circles, and speeding up only multiplies the floor by a number
  -> C for the projection, T boost_sky for the number; `direction` (:172) is this projection. The Lean proof goes by another road: a circle is the light at
  right angles to one Hermitian matrix, and the map carries the matrix along
- rays, circles and spirals on the floor are the paths of the shadows, w' = -conj(z) w, for a real, an imaginary and a complex number z -> C, N (they lie on the stars' own
  streaks); the flow never runs dry because the stars
  that reach the middle are fed in again at the rim -> the drawing's choice
- multiplying the number by i makes a turn out of a zoom -> T boost_event with e = 0, or f = 0
- a rocket with a steady push runs along x^2 - t^2 = 1 and its own clock reads the rapidity -> T Dec24/GravityLaw/Bogoliubov/Rindler.lean:81 rindler_observer
- time in its imaginary direction turns that into x^2 + t^2 = 1, a circle -> C. Both are cuts of the one surface x^2 + y^2 - t^2 = 1, upright and across; the cut
  that tips over runs through two straight lines, which are light rays, half way -> C, N. Only the first and the last cut are the two equations; the ones between belong to
  the surface
- a straight line from the far point of the circle meets the path at the rapidity u and the circle at the angle gd(u): the half-angle's tangent is tanh(u/2) -> T
  Nov17/YmGapNewer/WickAngle.lean tan_half_gd; the angle grows with u and stays under a quarter turn -> T gd_strictMono, gd_mem; its cosine is 1/cosh u -> T
  cos_gd, and that is the rate of the moving clock, sqrt(1 - v^2) -> T Dec13/BoostRotation/BoostRotation.lean:103 sech_rapidity_eq. This real match of speeds with
  angles is not the Wick rotation itself, which leaves the number alone and changes what it multiplies, and it never closes: the voice says "you can also match them",
  and gives the circle of time to the quarter turn
- the step at a prime q: the even state has the number q + 1 = 2 root q cosh(half log q) -> T :84 vacuum_eq, and is root q times the trace of a boost of the sky by
  log q -> T Sky.lean:361 vacuum_sky. A state inside the edge has the number 2 root q cos f -> T :123 angle_of_ramanujan, the trace of a turn by 2 f -> T Sky.lean:373
  ramanujan_iff_sky_turns. The gap is 2 root q (cosh - cos) -> T :158 gap_eq, and never nothing, since cosh > 1 >= cos -> T :119 one_lt_cosh_rapidity, :168 gap_pos
- the marks are the network of p3_gap: the 26 supersingular curves in characteristic 313, steps at five; its eigenvalues are computed in `prepare` -> N: 6 and
  25 others between -3.7185 and 4.219, all inside 2 root 5 = 4.472, as at every prime level -> T Dec23/FltInputs/EveryLevel.lean:21 ramanujan_every_level. The even
  state stands at 6/4.472 = 1.342, the next at 0.943
- on the sky the even state zooms by five at each step; the state shown (number 2.0377, angle 62.9 degrees) turns by twice that angle, which carries the lower hand of the
  dial to the upper one -> T vacuum_sky, ramanujan_iff_sky_turns, N. For the notes of the billiard, that they only turn the sky is Ramanujan-Petersson, open ->
  :397 rp_iff_sky_turns; the voice says "inside the edge"
- time on the circle comes back -> T Dec25/HoleComplexTime/ComplexTime.lean heat_shift_iff. That this is warmth is the next chapter
New in Part IV.
27 December: the spiral is also named as the motion of the claimed collapse of water (Part I, whose picture it is: `p1_fluids.arms_rgb`; a claim, said on screen, drawn from its reported symmetry only).

## IV.2 Heat is time in a circle (`sec/p4_heat.py`)

**The idea.** Heat is time running in a circle. Hovering outside a hole is the rocket's hyperbola; a quarter turn of time closes all the hyperbolas into a disc whose centre is the horizon, and the disc is smooth for one length of the circle only. That length is one over the temperature, and Hawking's calculation shows why: the wrong-way part of a note that left the horizon is the note carried half-way round the circle. Then the circles by themselves: one over each point of a sphere, linked, are a closed universe; let it run by the Ricci flow, lay its moments side by side, and they are the empty world of a hole at rest, in which each of those circles is the circle of imaginary time and closes like the disc. The viewer should come away knowing why a hole must have a temperature (a cone against a smooth disc; a wave that fades instead of swinging), and that the same circle is the fibre of a closed universe under the Ricci flow.

**Voice.** Why should a circle of time be warm? Hover just outside a black hole. To stay put you must keep pushing, so you're that rocket, on a hyperbola. Closer in, you push harder. They all share one corner, on the horizon. Far-off time slides you along, and never brings you back. Now give it the quarter turn. The hyperbolas close into circles, and the horizon is the centre of a disc. How long is once round? Too short, and the disc puckers into a cone, with a spike at the horizon. Too long, and it ruffles. But a horizon is a smooth place: fall through, and nothing marks the spot. Only one length keeps the disc smooth. That length sets the temperature Stephen Hawking found in nineteen seventy-four. Take one clean note, heard far away, and trace it back to the horizon. There it's squeezed, beat upon beat, without end. So someone falling in hears a mixture, and part of it turns the wrong way. How big is that part? It's the same note, carried half-way round the circle. In imaginary time a wave doesn't swing, it fades: the higher the note, the more. If the one who falls in meets empty space, the wrong-way part comes out as particles. Count them, note by note, and the numbers are those of a warm body's glow. A short circle is hot, a long one cold. The project proves it, for a free field at the horizon of a spinning hole, with the circle's length read off the metric. Spin adds a second repeat: the turning, in real time. Light on its way out does both at once. Neither repeat alone brings it back, but a single period does, in complex time. Without spin it points straight up: heat. Spin swings it over, and at full spin it lies flat: the hole is cold. Such a circle can also build a world. Stand one over every point of a sphere, tied so that any two are linked. Together they fill a closed universe, the three-sphere. Start with short circles over a sphere as large as you like, and let it run by the flow that rounds space off. The sphere shrinks fast. The circles curve only through their twist, so they shrink far more slowly, until near the end the two keep step, and it's round as it goes. Lay the moments side by side, and they make one empty world of four dimensions: a hole at rest, with as much twist as mass, in imaginary time. The flow begins far away, and ends at the centre. And each circle is a circle of imaginary time. Far out, the mass sets its length. Toward the centre it closes, smooth as our disc. The space is well known, and so is its tie to the flow, which the project proves. Once round the circle, and some things come back with their sign flipped. So a temperature is also a count of flips.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here; paths under Vendor/Whole/)

- hovering at a fixed distance outside is a steady push, a hyperbola x^2 - t^2 = d^2, with the push 1/d -> T Dec24/GravityLaw/Bogoliubov/Rindler.lean:81 rindler_observer; that the
  neighbourhood of a horizon is this picture: the clock's rate leaves nought like the distance -> T Dec25/HoleComplexTime/Temperature.lean lapse_rate, radial_rate,
  temperature_from_metric (any spins, one rate for all latitudes). The picture is that neighbourhood, one direction of space and time, not the whole hole. The flames get longer as d falls,
  by 0.35 + 1.05/d: not to scale. The horizon of the hole is the light ray up and to the right, not the corner alone, which is where all the hyperbolas would meet
- far-off time is the same shift of the rapidity on every hyperbola -> T Rindler.lean rindlerMap, HoleComplexTime/ComplexTime.lean clock
- a quarter turn of time makes circles of them, all closing after the same far-off time 2 pi/kappa -> T ComplexTime.lean:61 heat_shift_iff, :72 clock_shift_iff
- the curves drawn between are x = d C(u), t = d S(u), C'' = -k C with k from -1 to 1 -> the drawing's choice; the two ends are exact
- the disc closes without a cone for one period only, 4 pi/F'(r) -> T Dec24/GravityLaw/AdsHole/Surface.lean:312 isTemperature_iff (circumference over distance tends to 2 pi),
  :276 tendsto_cone; the metric is regular across the horizon -> T :142 ingoing_mul_inv, Bogoliubov/Kruskal.lean lapse_kruskal, kruskal_rate. Cone and ruffled disc have
  the drawn share of a full turn (0.60 and 1.35 at the extremes) -> N. That fields must be smooth there is what physics puts in (ComplexTime.lean, "What is not here"): the voice gives the
  reason, a horizon is a smooth place
- Hawking's calculation -> T Dec24/GravityLaw/Bogoliubov.lean:111 hawking_radiation, :39 hawking_kerr, :49 hawking_metric (the rate and the turning read off the metric), :58
  hawking_schwarzschild; Stephen Hawking, 1974 -> C. Its steps, as drawn:
  . a clean note e^(-i w u) of the far-off clock is the power (-U)^(i w/kappa) of the coordinate U = -e^(-kappa u) that is regular at the horizon -> T Bogoliubov/Gamma.lean:113
    outMode_kruskal; equal beats crowd up to the horizon in a geometric series -> N. The wave drawn slides from the one scale to the other
  . heard in U it is a mixture of both senses, and the part at -k is e^(-pi w/kappa) times the part at k -> T Gamma.lean:160 modeFT_ratio; checked here by quadrature. That factor is the
    note after half the circle, e^(-w beta/2) with beta = 2 pi/kappa -> T modeFT_ratio_norm (the continued clock, `hawking_continuation`); "the same note carried half-way round" is
    this. The hands: five pitches of the mixture, each lower hand measured against the one above it, the ratio exact (that high pitches are weaker overall is left out); the
    band on the circle has the size e^(-w s) after the imaginary time s; w/kappa goes from 0.22 to 0.62 at "the higher the note" -> N
  . the difference of the two weights is kept, so the wrong-way weight is 1/(e^(2 pi w/kappa) - 1), Planck's number -> T Packets.lean:236 kg_conserved, Planck.lean:149 hawking_limit; it is
    the mean number of particles in the state that is empty for the one who falls -> T Fock.lean:193 mean_number, :223 hawking_number. That state is an input ("if the one who falls in
    meets empty space"). The curve is the mean energy in one note, that number times the pitch, w/(e^(beta w) - 1): it starts at 1/beta, the temperature itself, which is the white dot ("warmth"), and falls lower for a longer circle -> N. It is what leaves the
    horizon; what the hole's own pull lets through to a far observer is another factor, not drawn
  . short circle hot, long circle cold: the temperature is kappa/2 pi = 1/beta (units in which Planck's, Boltzmann's constants and the speed of light are one)
  . scope, said on screen and by the voice: a free field, a fixed background, at the horizon of a hole of the Kerr family; not a quantum theory of the hole. That the counted packets solve the wave equation of
    the hole is proved in the limit at the horizon only (notes/Bogoliubov.verify.md)
- with spin: the turning repeats in real time, the heat in imaginary time -> T ComplexTime.lean:52 spin_shift_iff, :61 heat_shift_iff; light on its way out near the horizon goes along
  e^((kappa + i W)s) and returns after exactly one complex period and its multiples -> T :123 ray_shift_iff; so neither
  repeat alone brings it back: after one turn in real time it is e^(2 pi kappa/W) times as far from the edge -> T :141 ray_turn, 2.45 for the first spin drawn, 0.99 -> N; for Kerr it is 4 pi r (sin f + i cos f), sin f = spin over mass, r the outer
  horizon -> T :170 kerr_complex_period, imaginary without spin -> T period_no_spin, real at full spin -> T period_full_spin; there the surface gravity is nought: cold. The spirals have
  the hole's own pitch at every spin (kappa : W = cos f : sin f, T kerr_ratio), distances from the edge on a stretched scale -> N. Its mass is kept, so the arrow gets shorter: r goes from 2M to M
- the Hopf fibration of the three-sphere, any two circles linked (Heinz Hopf, 1931) -> C; drawn by the usual shadow of the three-sphere in space -> N. (The tree has the discrete one on the roots of
  E8, Nov16/HopfE8; not used here)
- the flow: two equal sides and one, e^(2c) = root V/(4mt), twice, and 2m/root V, V = 1 + 8 m^2 t -> T Dec26/DiracTwistor/TaubNUT.lean:57 nutFlow_flow (it is a Ricci flow), :43
  nut_side0, :50 nut_side2; checked numerically. The two sides are the bars: root V/(4mt), the sphere's half-width, from as large as you like to nothing, and side 2m/root V
  (half-width 4m/root V, from 4m, since once round a circle is 4 pi), from 2m to nothing. The ratio of the sides, 1 + R/2m, tends to one: round as it goes (the circle is then twice as wide as the
  sphere under it) -> N. Drawn are these numbers, the squares of the flow's own lengths, as they stand in the four-dimensional space (said on screen); the circles are drawn smaller by one
  factor, and standing on the sphere they are not linked as they really are (said). Its time t is the Ricci flow's own time run at the speed e^(2 sum c) -> T
  Dec25/HalphenFlow/ClosedUniverse.lean:75 still_speed_iff; seconds on the screen are neither
- the circles curve only through their twist: for a^2(dth^2 + sin^2 dph^2) + b^2(dpsi + k cos th dph)^2 the Ricci curvature along the circle is k^2 b^2/(2 a^4), nought for k = 0 -> C, computed here
  from the metric; in the flow their rate is minus the square of their own side -> T `rate` (TaubNUT.lean, r3)
- the twist as drawn: a mark carried level round a loop comes back shifted by half the solid angle inside it; the loop stays 60 degrees from its middle, so by a quarter of a circle -> C, N. The marks' zero
  is the drawing's choice, the shift is not
- the moments side by side are one space with V(dR^2 + R^2 dO^2) + 4m^2/V (dpsi + cos th dphi)^2, R = 1/(4mt) -> T :130 quad_taubNUT; empty -> T :95 taubNUT_vacuum; "a hole at rest with as
  much twist as mass, in imaginary time" -> the file's reading of the self-dual Taub-NUT space, C
- each circle is the circle of imaginary time; far out its length is 8 pi m, the one of a hole of mass m without spin (T period_no_spin); going in it closes with circumference
  over distance tending to 2 pi -> C for the space, N here (0.9967 of it at R = 0.01 m); the tree's chart leaves the centre out. The surface drawn is one direction out of the hole, with its true lengths:
  profile 4m/root V against the distance -> N
- "well known": Hawking 1977; "and so is its tie to the flow": arXiv 0906.4558 -> C; "which the project proves" -> T nutFlow_flow with quad_taubNUT
- once round, a half-step comes back with its sign turned -> T Nov08/FlipTemperature.lean:38 flip_pow; one flip a period, so the rate of flips is the temperature -> T :46 flipRate_eq_temp
New in Part IV.
27 December: beat 7 says what the circle is for before it builds the three-sphere; "the flow that rounds space off" is the Ricci flow of Part III, called back by what it does.

## IV.3 What a flip costs (`sec/p4_flip.py`)

**The idea.** What a flip costs. A flip trades two things, and its cost is how different they are; for a black hole that difference is the heat. Bring the two together, by cooling a hole in a box or by climbing down the ladder, and the flip is free. One picture carries it: a curve, its line, and two crossings. Shut a hole in a box and the curve is the slope of a landscape: hill and valley are the two holes, and the pocket under the line is the drop between them. On the ladder the crossings are a hole's two horizons: the inner one stands at one half on every rung, the outer one comes down to it, and the rungs shrink to a point. The viewer should come away knowing what a temperature has to do with a sign (one flip for each lap of the ring), why heat is the part of the outer horizon the inner one does not cover, and why the last rung is cold.

**Voice.** Watch one flip. Carry an arrow round the ring, turning half as fast as it travels, the way waves of matter do. After one lap it's back, upside down. After two, it's right again. Make the ring short, and flips come often. Make it long, and they're rare. And a short ring is a hot one: its length is one over the temperature. So the temperature is the rate of flips. There's another flip, one that trades two things. Shut a black hole in a box, at a fixed temperature, and two sizes balance: a small one, on top of a hill, and a large one, down in a valley. The flip trades them, and the climb between is what it costs. The slope of that landscape is our quadratic. It crosses the line under each of the two holes, and the pocket between the crossings is the cost. Cool the box, and the pocket shrinks. At the coldest a hole can be, hill and valley meet, the two holes are one, and the flip is free. But even that hole is warm. For true cold, take the spinning holes of our steps, and stand them on a ladder, one to a rung. On the rung of seven, the outer horizon stands seven times as far out as the inner. And the inside, by the same rule, is seven times as hot: seven flips in there, for each one out here. How hot is a hole, for its mass? That's the space between its horizons. Lay the inner one's area on the outer's. What it covers is the spin's share. The rim it leaves bare is the heat's. Together they always make one. And it keeps books, like any warm thing. Throw something in, and the hole gains mass. Part of that goes into its spin. The rest is heat, and the growing area accounts for all of it. The project proves this for each small step, from the metric alone. Now go down. Five to one. Three. Two. The inner horizon never moves: it stands at one half. The outer one closes in on it, and the bare rim gets thinner. At the bottom, at one to one, there's no rim left. Both horizons stand at one half, and the hole is perfectly cold. Its ring never closes, so nothing comes back flipped. And trading two things that are the same costs nothing. A universe can sit on that cold rung too: one like Einstein's first, that stands still.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here, D = the drawing's choice; all paths under Vendor/Whole)

- once round the ring of imaginary time a half-step comes back negative, twice round it is itself again -> T Nov08/FlipTemperature.lean:38 flip_pow (the phase
  e^(i kappa tau/2) is (-1)^n after n periods), :51 counting_flip_period. The arrow turns by exactly half its angle of travel, so its ribbon is a
  Moebius band -> N. That the waves of matter (spin one half) are the ones that take half-steps -> C
- the rate of flips is the temperature: one flip for each period beta = 2 pi/kappa, so 1/beta = kappa/(2 pi) -> T FlipTemperature.lean:46 flipRate_eq_temp. The wheels are
  the rings rolled along a line, both at one speed; each stamps the arrow once a lap -> N
- a hole in a box: Schwarzschild in anti-de Sitter space, here in four dimensions (d = 3), said on screen (in a box with walls the balance is a cubic); at one temperature its free energy against its size is
  F = r + r^3 - lam r^2/2, a maximum at the small hole and a minimum at the large one -> T Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:85 offShell, :98
  hasDerivAt_offShell, :119 deriv_offShell_eq_zero_iff; that this is the Einstein action of the two holes -> T Dec24/GravityLaw/AdsHole/Action.lean tendsto_action_sub
- another flip, a different map from the sign's: r -> 1/(q r) trades them at the same temperature -> T Dec14/HorizonHecke/HorizonHecke.lean:120 hecke_exchange, :127 exchange_spectral (it is s -> 1 - s)
- "costs": the free energy of the small hole less that of the large one; 0.370 at the start, 0 at the end -> N; the word is the film's
- the slope of the landscape is the quadratic 1 - lam r + q r^2, q = 3, exactly in this dimension; in another, times a power of the size, so with the
  same two crossings -> T hasDerivAt_offShell, HorizonHecke.lean:84 horizon_is_hecke_factor. The pocket's area is the drop -> C (the integral of a slope), N to 1e-15
- the coldest such hole (a colder box holds none -> T HorizonFreeEnergy.lean:199 offShell_monotoneOn), where the two are one, lam = 2 sqrt q -> T HorizonHecke.lean:157 ramanujan_le_hecke, :163 hecke_eq_ramanujan_iff. It is warm: T_min > 0 -> T :182 heat_min;
  the thermometer starts at zero, at the coldest it stands at 79 per cent of the first reading -> N
- the ladder: rung D carries the Kerr hole of mass D/4 and spin sqrt(D-1)/2, the hole of the step whose roots are q = D - 1 and 1; inner horizon 1/2, outer
  (D-1)/2 -> T Nov22/HeckeTouch/HawkingRungs.lean:115 kap_eq_kp, Dec22/HartnollAdelic/HalfColdRung.lean:34 rung_horizons_spinAxis, Dec24/InversionPath/HoleJoin.lean:41 rung_eq_photon_hole.
  Drawn: rungs 8, 6, 4, 3, 2, that is q = 7, 5, 3, 2, 1. The rails are straight because both distances are linear in D -> N
- the holes are drawn by the distance r alone, as spheres (true horizons are flattened) -> D, said on screen; their turning is Kerr's rate -> N
- the inner horizon is q times as hot, so it flips q times as often -> T FlipTemperature.lean:60 rung_temps. That the inner horizon has a temperature in this sense is a formula, kappa/(2 pi);
  Hawking's radiation is derived for the outer one -> T Dec24/GravityLaw/Bogoliubov.lean hawking_kerr
- the share of the outer horizon's area that the inner one's covers is the spin's part (2 M Omega)^2, the rest is the heat's part 4 M kappa, together one -> T
  (4 M kappa = (r+ - r-)/r+, the space between the horizons against the outer one)
  Dec25/HoleComplexTime/HeatAndSpin.lean:47 heat_share, :56 spin_share, :65 heat_add_spin, :185 rung_heat (1 - 1/q and 1/q). Discs of equal area stand for the horizons -> D
- the first law, a statement about one small step (a derivative): a change of mass is the surface gravity over 8 pi times the change of area, plus the rate of turning times the change of spin; every
  quantity read off the metric -> T Dec24/GravityLaw/Horizon.lean:70 first_law_of_metric, :79 smarr_of_metric, Dec25/RootIILimit/ThermoFirstLaw.lean:141 outer_reading_iff,
  :208 hole_gowdy_first_law. Drawn: the hole of rung 8 (mass 2) takes in mass 0.25 and spin 1.2; heat = the integral of kappa/(8 pi) dA, work = the
  integral of Omega dJ along the way, the area integrated from the metric's own area element -> N, they close to 1.3e-8; the inner area grows with it, to 1.770 times, the outer to 1.194.
  At "each small step" the way is cut in eight and each step is shown with its own spin and heat
- at the bottom rung, ratio one to one (D = 2): no heat, the horizons are one, at 1/2 -> T HalfColdRung.lean:40 half_cold_rung_iff, :66 half_is_cold_rung,
  Dec22/HartnollAdelic/ThermoHalf.lean:183 cold_rung_wired (also: the larger root's share is one half). Every rung is a four-dimensional Kerr hole; D is the ladder's label, not said
- the ring's length, against the hole's mass, is 8 pi/(1 - 1/q): it has no end as q -> 1 -> T HawkingRungs.lean:192 kap_cold, N
- a universe on the cold rung -> T ThermoHalf.lean:146 turok_cold_iff: Boyle and Turok's universe has zero surface gravity exactly when it stands still. That one holds light and dark energy; Einstein's of 1917
  held dust -> C, so the voice says "like" and the screen says the difference
Not used: the product of the two entropies is fixed by the spin alone (ThermoFlip.lean two_horizons_product); true, and p4_sheets shows the same fact on its own pair.

**Changed from the last cut.** the section is new. 27 December: beat 5 says what the ladder is (the holes of the steps, one to a rung) before it is climbed; three breaths.

## IV.4 A universe and its mirror (`sec/p4_sheets.py`)

**The idea.** A universe and its mirror. A universe is a bead on a line, its speed the height of a curve over the line; the curve is the hole's quadratic, so there are three fates. Ours never turns; followed back by light's own clock it runs through the Bang onto a second sheet. Its whole history is one circle on a ball and one torus, and gluing the two sheets together is one step at the prime two, which gives back the line it began on. The viewer should come away knowing why the Bang need not be an end (the cliff belongs to the clock, not to the universe), what the two swaps are (half-turns of one ball, half-period slides of one torus), where a temperature hides in empty space (a loop that closes for one clock and not for the other), and why gluing the sheets adds a point in the middle of every cell. One solution is drawn throughout: a'^2 = a^4 - K a^2 + 1, light and dark energy equal by the choice of units, K = 1.2 for ours (exaggerated), 2 for Einstein's, 2.3 for the pair that turns.

**Voice.** Why did Einstein's universe stand still? Along this line runs a universe's size, squared. The height of the curve is how fast it grows, by light's own clock, squared. Where they touch, it doesn't. Add curvature of a ball's kind, and the curve dips. Under the line no speed will do, so there are two universes now. One bursts out, slows, and falls back. The other falls in from far away, and bounces. Their turning points are partners. As one grows, the other shrinks: multiplied, they never change. So let them trade places. Small for large, light for dark energy, and the law reads the same. Take some of that curvature away, and the curve lifts off the line. Nothing can stop this universe. Ours, if dark energy stays as it is, is one of these, as far as anyone can measure. So run it back. By an ordinary clock, it starts at the foot of a cliff. But light keeps its own time, and that ticks faster the smaller the world is. By light's clock the cliff is a straight line, and it runs right through zero. Below zero, the size is negative. Einstein's equations only see its square, so they carry on. Latham Boyle and Neil Turok propose we take this seriously: a second sheet, our mirror image, on the far side of the Bang. Put every size on a ball: nothing at the bottom, infinity on top. The history is one circle: up our side, and down the other. To change sheets is half a turn. To trade small for large is another. And a third brings you home: Penrose's step to the next universe. Now let light's clock run in imaginary time too. The size repeats that way as well. So the whole history lives on a torus: real time round the ring, imaginary time round the tube. And there's heat in it. Circle the point at infinity. Light's clock comes back to where it was. The ordinary clock doesn't: it has moved by an imaginary step, the same on every lap. So its imaginary time is a ring, and even empty, endless space is warm. Unroll the torus. To change sheets is to slide, half way across and half way up. So glue the sheets together. Our grid of Bangs gets a new point in the middle of every cell, where the mirror's Bangs were. That's one step at the prime two. What's left, when a size and its mirror are the same? The size, squared: the line we began on. And our side has no crossings on the line. They have stepped off it, one up, one down. So where are they?

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here, D = the drawing's choice; paths under Vendor/Whole unless they start elsewhere)

- in light's clock (conformal time) Einstein's equations with light, curvature and dark energy are: speed squared = a quadratic in the size squared -> T
  Dec24/GravityLaw/Friedmann.lean:40 einstein_iff_turning, :46 IsUniverse.deriv_sq; the units -> T Dec25/AeonCurve/Epochs.lean:34 constraint_iff_epoch
- a universe turns exactly where the curve meets the line -> T Friedmann.lean:58 IsUniverse.turns_iff; touching: the static universe -> T :82 static_universe_iff,
  Dec18/TurokCmHartnollMp/SheetSwap.lean:151 einstein_static_iff. Einstein's own universe of 1917 held dust; the tree's holds light -> said on screen.
  The speed is by light's clock (a' = da/d eta); by the ordinary clock its square is the same curve over the size squared
- two crossings: one universe recollapses and one bounces -> T Friedmann.lean:167 far_from_flat_universe_iff. Drawn: a = al sn(eta/al, al^4) and its reciprocal -> N
- it is the horizon curve of a hole at twice the distance -> T SheetSwap.lean:131 turning_kerr, Friedmann.lean:210 IsUniverse.turns_iff_horizon; Dec24/InversionPath/HoleJoin.lean:92
  turok_swap_is_inversion (p4_flip ends on that curve; not said again here)
- the two turning sizes multiply to a number without the curvature in it -> T SheetSwap.lean:61 turning_vieta (the product is r/lambda). They trade places under size -> 1/size, light and
  dark energy trade with them, and the law is unchanged -> T SheetSwap.lean:88 duality, Dec24/GravityLaw/Friedmann/Swaps.lean:168 einstein_inversion_iff, :190
  einstein_inversion_same_iff, HoleJoin.lean:92. The rectangle has the two sizes squared for sides; turned on its side it is the same rectangle -> N
- curvature here is that of a ball (K > 0): with a saddle's (K < 0) more of it lifts the curve -> the sign in the constraint; ours is drawn at K = 1.2, so some is left
- no crossing: no universe turns -> T Friedmann.lean:125 close_to_flat_universe_iff. Ours is on this side: measured curvature is under a third of the
  limit -> C (Planck 2018 with sound waves, arXiv 1807.06209: Omega_K = 0.001 +- 0.002, so under 0.005 at two sigma; the limit is 2 sqrt(Omega_r Omega_L) = 0.0159 -> N). Dust is left out; more dust only lifts the curve -> C. If dark energy is not constant this does not follow -> said
- by the ordinary clock (t = the integral of a) the size starts as sqrt(2t), straight up; by light's clock it starts as a straight line of slope one and passes
  smoothly through zero onto its own mirror image -> T (near the Bang) Dec24/GravityLaw/Friedmann/Solutions.lean:107 exists_two_sheeted, N. Light's clock ticks at the rate 1/size -> the definition of conformal time
- the metric depends on the square of the size only -> T Swaps.lean:28 flrw_neg, :40 einstein_neg_iff; the reversal through the Bang takes solutions to solutions -> T :121
  einstein_sheetSwap_iff, Friedmann.lean:220 IsUniverse.sheetSwap. At the Bang itself the metric vanishes: no theorem says what happens at that one moment
- that the other side is real: Boyle, Finn and Turok 2018 (arXiv 1803.08928), Boyle and Turok 2021 (2109.06204): a proposal,
  said as one. Their remark (ii): the Bang may be read as a mirror with conditions on it, or, by the method of images, as having a mirror universe on its other side; hence "take this
  seriously", not "real". Time runs away from the Bang on both sides -> theirs
- the size as a point of a ball (stereographic projection: nothing at the bottom, infinity on top) is Penrose's sky with w = a -> T Dec25/PenroseSky/Sky.lean sky; a = tan(phi/2) with phi =
  am(2 eta), so the history is one great circle, run round by light's clock -> N to 1e-15
- the three swaps a -> -a, 1/a, -1/a are half-turns about three perpendicular axes, and any two make the third -> T Dec26/HalfTurns/HalfTurns.lean:99 sky_crossM, :104 sky_sheetM, :109
  sky_dualM, :117 move_crossM, :133 move_sheetM, :153 move_dualM, :157 quaternion_relations, :224 aeon_swaps_are_half_turns. a -> -1/a is Penrose's crossover to a next aeon,
  a proposal too, said on screen -> T Dec25/AeonCurve/Crossover.lean epochPoint_crossover; p5_aeon goes on from here
- the size is doubly periodic in light's clock, so it lives on a torus -> C (Jacobi's sn; Boyle and Turok eq. 5), N: periods 4.514 and 3.319 i at K = 1.2, checked to 1e-20. On the torus the three swaps are the
  three half-period slides: across -1/a, up 1/a, both -a -> T Crossover.lean:197 epochPoint_sheet, HalfTurns.lean:214 epochPoint_dual, N to 1e-20. Gold: the size has positive real part; purple: negative; brighter: larger
- the heat: the ordinary clock is the integral of the size along a path in light's clock; round the pole at infinite size it changes by 2 pi i over the final rate of
  expansion, for loops in the plane of light's clock, whatever their shape, so it is defined only up to that step: a temperature, H/2 pi -> Boyle and Turok eq. (8), (9); C (Gibbons and Hawking, Phys. Rev. D 15, 2738, 1977); N: the loop integral is 2 pi i to 1e-20.
  Round the torus's own two loops, real time and imaginary time, the shift is half a step, pi i -> N (not said, not drawn)
  It is this step, not the imaginary period of light's clock, that is the temperature. The tree has no theorem on it; its thermal circle is Nov08/FlipTemperature.lean
- a slide by half a period in both directions changes the sheet; gluing by it gives a torus joined to the first by a step at two -> T SheetSwap.lean:101 sheet_quotient_isogenous, :108
  curves_isogenous (the modular polynomial of level two vanishes), Crossover.lean:205 (order two), N: j = 5927.04 and 379.6416. The Bangs of both sheets make the grid with a point in the middle of every cell; the old
  grid is one of the three twice-as-sparse grids inside it -> C
- what is left is the size squared: its curve is Legendre's -> T Vendor/Whole/Dec14/CMCorners/CMCorners.lean:388 legendreCurve, SheetSwap.lean:108 curves_isogenous
- the crossings of ours: K/2 +- i sqrt(1 - K^2/4) = 0.6 +- 0.8 i, a mirror pair off the line -> T SheetSwap.lean:144 close_to_flat_iff, N
- the ordinary clock's height in the picture is its imaginary part alone, one equal step for each lap -> N (the residue); its real part comes back -> C

**Changed from the last cut.** the section is new.

## IV.5 The same universe on the billiard table (`sec/p4_table.py`)

**The idea.** The same universe on the billiard table: a universe whose curve misses the line is one point of the table's plane, its three contents stand in order there like steps, and the walls are where two steps are level. Then the pair of turning points, scaled to add up to one, stands on the line at one half; a quantum universe near its Bang is a blend of notes on that line; and the walls hold it because what changes sign in a mirror is zero on the mirror. The viewer should come away knowing why the triangle has these three walls (it is the space of ordered triples), why "never turns back" is "on the line at one half" (mirror images that add up to one have a half each), and why a wall lets nothing through.

**Voice.** One of them is up here, in the half-plane where our billiard table lives. So a universe whose curve misses the line is a single point. What it's made of puts it there. More radiation against dark energy, and it moves out. More curvature, and it moves to the side. On our table, the three stand in order, like steps. Take the lowest away, and the point is at the left wall. Level the top two: it's on the circle. Level the lower two: the third wall. Go through the circle, and the steps are out of order. The mirror puts them back: radiation and dark energy trade places. That's Turok's swap of large for small. At the Bang, this table ordered something else: how far three directions of space have been squeezed. That point bounces. A universe's contents stay put. The match is in the algebra, and it's exact. Now take the pair, one up, one down: mirror images. The unit of size is free, so choose it to make them add up to one. Then each must stand at exactly one half. Every closed universe that never turns lands on this line. Add curvature, and they come down the line, and touch: Einstein's universe, standing still. Add more, and they part along the real line, still adding up to one. This universe grows, stops, and falls back. A wave on the table carries a pair like that too. Near the Bang, a quantum universe is such a wave. Here's its lowest note, and we'll stay with this one. Its pair is on the line, as every note's is, so it can only turn. How fast it turns is its energy, and every note's energy stands at least a fixed step above zero. That's a gap: in that sense, this wave is massive. Any state is a blend of notes, each only turning, and the chances add up to one at every moment. That much is a theorem: quantum gravity, at one point of space. It's for empty, closed universes near their Bang, the same everywhere, with a choice of how to make them quantum. For all of space at once, it's open. Why does nothing leak? One wall is a cliff that grows without end. The others are mirrors. This one trades two directions of space, and we keep the waves that change sign when they trade. On the mirror itself nothing is traded, so the wave equals minus itself. It's zero. So these notes are pinned, and they hear the primes. What are they the sound of? Sean Hartnoll has an answer: a gas.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here, S = schematic; FB = Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean, HT = HartnollTurok.lean beside it, GL = Vendor/Whole/Dec24/GravityLaw)

- a universe of radiation r, curvature 3k and dark energy l only, whose curve misses the line ((3k)^2 < 4 l r), is a point of the upper half-plane, the root of
  l A^2 - 3k A + r in A = size squared -> T FB:42 pt, :69 turning_pt. The three bars are the three terms of Friedmann's equation at size one.
  Such a universe never turns back; the converse fails: a strongly open one (k < 0, two crossings at negative A) never turns back either, and has no such point
- its distance from the centre is the root of radiation over dark energy; its place to the side is curvature over twice dark energy
  -> T FB:62 pt_normSq, :44 pt_re. Drawn: the point is the crossing of that circle and that upright line
- on the table 0 <= 3k <= l <= r: the three stand in order -> T FB:138 billiard_pt; the walls: no curvature, 3k = l, l = r -> T FB:110 walls_pt
- radiation and dark energy trade places by the reflection in the circle; this is Turok's a -> 1/a -> T FB:151 pt_duality, SheetSwap.lean:88 duality.
  Only this wall is Turok's swap: the straight wall changes the sign of the curvature (:178 pt_flip), the third is 3k -> 2l - 3k, r -> r + l - 3k (:188)
- at the Bang the table orders the three exponents of the directions, b1 : b2 : b3 = 3k : 2l - 3k : 2r - 3k at the same point -> T FB:87 beta_pt. The moving
  bars are Einstein's vacuum solution of p3_billiard (its cached data), its three logarithms of the widths sorted, over their sum -> N
- what matches is the quadratic and its point; no theorem says a universe's contents and the shape near its Bang are one process -> FB docstring; said aloud
- the unit of size moves the point along its ray from the centre (r, k, l -> c r, k, l/c) -> C; scaled so that the pair adds up to one it is s = pt/(2 Re pt), with
  Re s = 1/2 -> T FB:247 wave_pt. "Closed": k > 0; at k = 0 there is no such scaling
- never turning is s = 1/2 + i e, e not 0; turning is s real and off the line; Einstein's static universe is both at one half
  -> T HT:159 turok_eq6_wdw, :187 einstein_static_bottom. The history beside it solves a'^2 = (r - 3k a^2 + l a^4)/3 from the Bang -> N
- a wave on the table has two weights that add to one, and the same relation s(1 - s) = l r/(3k)^2 -> T HT:159; for every note they are on the line
  -> T Dec21/BilliardBound/WaveDoor.lean:108 wave_on_half_line
- the notes are a complete basis, every state is evolved by a unitary group, each note only by a phase, and |state|^2 keeps its total
  -> T GL/Root/Complete.lean:47 evolution_complete, GL/Root/Path.lean:70 RootI; with the walls derived from the potential, Dec26/GeneratorSquare/Walls.lean:101
  RootI_quantised, and the generator's square plus a quarter the table's Laplacian, Square.lean:84 generator_sq
  Drawn: a state made of the first seven odd notes (Hejhal's method, `maass.py`), its height |state|^2, its clock log s run slowly -> N
- "a gap", "massive": every note's energy, and the whole spectrum of the generator, is at least sqrt(4 pi^2 - 1/4) = 6.263 -> T GL/Evolution.lean:216 energy_spectrum; massive in that
  sense only (the lowest energy stands off zero). The lowest note, 9.5337, is computed -> N, C (the first odd Maass form)
- "the chances add up to one at every moment": |state|^2 is a probability measure on the table at every time -> T GL/Evolution.lean:334 born_probability
- one wave is followed: the lowest odd note, always in the colours of p3_billiard.WAVE (blue below zero, gold above), its hand and its dot GOLD; the chances of a blend are cream.
  The four dials at the end are its pairs of roots at 2, 3, 5 and 7, cos = c_p/2 -> N. "Hear the primes": p3_billiard, HeckeWave.lean:154 exists_hecke_wave
- scope: one point of space (homogeneous, the closed vacuum universe, Bianchi IX); taken, not derived: the wave operator as the quantum constraint, and the sector
  that is odd when two directions trade names -> GL/QuantumWalls.lean, docstring. Many points: finite chains are proved (GL/ManyPoints), the whole of space is open
  (Root II) -> LIVE_PROOF.md section 3. The sheet of points is S, and says so
- one wall is a potential that grows without bound toward the Bang, and beyond it the wave tends to zero -> T GL/QuantumWalls.lean:113 quantum_walls. The Dirichlet problem is the limit at the Bang: the words say "near their
  Bang". Drawn: s^2 wallPot
  (GL/BianchiNine/Vacuum.lean:32) along the cut, s growing to 60 -> N; the wave beside it is the limit's, drawn between the walls only, and comes in when the cliff stands above its energy, 91
- the other walls: a function that changes sign under a reflection is zero on its mirror -> T OddDirichlet.lean:34 odd_fixed, HT:263 odd_automorphic_walls. The wall
  drawn is x = 1/2, whose reflection trades two directions -> T Vesica.lean:140 reflect_half. The curve is the lowest note along the height 1.02 -> N

## IV.6 A gas of primes (`sec/p4_gas.py`)

**The idea.** A gas of primes: one wave of the table taken apart into particles, one kind for each prime, and the question what single thing the pieces belong to. The viewer should come away knowing why no single clock can hold a wave's hands at the primes: a clock can be tuned to agree with as many of them as you like, but added up over all the primes at its own pitch the clock's sum runs off, and the wave's own stays put, because the wave's function is an area under the wave and the wave fades at both ends. What the hands belong to is the wave. Our wave is the lowest odd note of the table, R = 9.53369526, the one of p3_billiard, in p3_billiard's colours (gold one sign, blue the other). b(n) are its Hecke-normalised coefficients: b(p) = lambda_p/sqrt p = 2 cos theta_p.

**Voice.** A gas, made of primes. Take our wave, the lowest note of the table: one quantum state of a universe, at one point of space. Sean Hartnoll and Ming Yang found particles in it: a pair for each prime, with opposite charges, and the prime's logarithm for their energy. Take one of each pair, and stack a few. Energies add, so the primes multiply: two, two and three make twelve. Every filling is a whole number, and every whole number is one filling. Let heavy fillings count for less, and add them up: that's Riemann's zeta function. Now count both of each pair, turned opposite ways by the wave's own angle, and you get the wave's own function. Now give a particle a price, and turn it down. At one point, they pile in without end. That's light, the state that no step changes. Turn the price the imaginary way, and it's only an angle. Each one arrives turned, and the pile curls up. Our wave always falls short of light: that's proved, at every prime. That it only ever turns is Ramanujan's bound: true wherever we've looked, and open. So each prime holds one hand of the wave, and its mirror image. What single thing do they all belong to? Hartnoll and Yang asked just that. The first guess is a clock: one thread, wound past the primes at a steady rate. Wind it faster, and it meets the hands at two and three. Faster still, the first four. You can match as many as you like, as closely as you like. So no handful of primes will settle it. Ask them all. Turn along with the clock, and add one arrow for each prime. The two sums set out together. Then the clock's arrows keep leaning one way, and it runs off, slowly, forever. The wave's sum stays home. It can't follow. The wave's function is an area: how steeply the wave leaves its wall, all the way along. It fades up the neck, and the table's mirror swaps the wall's two ends, so it fades at both. A clock's would blow up. So no clock will do: the project proves it, for every odd note. What the hands belong to is the wave. Start with nothing but its pitch. Put in the hand at two. At three. At five, and seven. And on, through all the primes. And the whole pattern grows back. One wave, on one table. And the table is only a slice of a bigger one, with ten directions. It belongs to M-theory.

**What rests on what.**

- these notes are quantum states of a universe at one point of space (closed, empty, the same everywhere; one choice of quantisation)
  -> Vendor/Whole/Dec24/GravityLaw/Root/Complete.lean:47 evolution_complete, Root/Path.lean:70 RootI
- a gas with a pair for each prime, energy log p, opposite charges (particle and antiparticle); Hartnoll and Yang read each note as one: the pair is
  the gold hand and the blue -> Dec23/ChemicalPotential/ChargedGas.lean, module text and :176 gas_prime; The Conformal Primon Gas at the End of Time, arXiv:2502.02661 (2025), after Julia's primon gas; Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean:147 potential_primon
- with one of each pair only: energies add, so primes multiply; every filling is one whole number and every whole number one filling -> classical (unique factorisation)
  Drawn: the filling n is a stack of blocks of heights log p, so its top is at log n
- the weighted sum over the fillings is zeta -> classical (Euler); drawn: bars n^(-s), s between 1.05 and 1.25
- both of each pair, turned by +theta_p and -theta_p: the wave's function -> Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean:339 HeckeWave.euler; drawn: bars b(n) n^(-s), real values
- a real price: the pile has no end exactly when it reaches the energy; for the even state that is at one temperature, the same for every prime
  -> Dec23/ChemicalPotential/ChargedGas.lean:88 pair_summable_iff, :198 photon_condenses. "Light" for the even state is this film's reading, not a theorem
  Drawn: arrow k is z^k with z = 2^(-1/2) e^m at that temperature; m runs along the real line to (log 2)/2, then up the imaginary one to theta_2
- an imaginary price is an angle -> ChargedGas.lean:209 ramanujan_iff_imaginary (an equivalence: |lambda| <= 2 sqrt q iff the price is imaginary)
- the wave falls short of light at every prime: proved -> Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt (|lambda_p| < p + 1, every odd Hecke wave)
- how far off the line it could still be: at most 7/32 of the way to light (Kim and Sarnak's exponent 7/64: classical, not in the Lean); the two circles stray to 0.21
- that it only turns: open, Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson; true for this wave at the 1229 primes below 10^4: computed
- Hartnoll and Yang ask how the local characters combine into a global one (their eq. 117) -> as read in
  intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md; a clock of pitch t has the hand t log p at the prime p -> Dec18/TurokCmHartnollMp/Glue.lean:59 gl1_glue
- a clock can meet as many hands as you like, as closely as you like -> Kronecker's theorem (classical), from Dec13/PhaseIndependence/PrimeTouch.lean:73
  log_primes_linearIndependent. Drawn: pitch 21.226 (off by 0.013 at two and three), pitch 30.126 (off by at most 0.122 at two, three, five, seven);
  a ring counts as met within 0.14 radians (eight degrees)
- the two sums: b(p) p^(-1-it) and 2 cos(t log p) p^(-1-it), t = 30.126, all primes below 10^4 (the clock's on to 10^8) -> computed
- why one stays and the other runs: the wave's function is the integral of its slope along the wall x = 0, entire -> Dec22/HartnollAdelic/WaveLambda.lean:131 HeckeWave.lambda;
  a clock's is zeta(s - it) zeta(s + it), with a pole -> WaveNoGlue.lean:49 eisenstein_euler
  It fades up the neck by its Fourier series; z -> 1/conj z, the table's round mirror, swaps the two ends of the wall -> WaveMellin.lean:113 gx_S
- so no clock, at any pitch, for every odd Hecke wave of the table -> WaveNoGlue.lean:90 no_eisenstein, :251 no_global_character (also with a Dirichlet
  character of any level: WaveNoTwist.lean:345 no_twisted_eisenstein)
- the pitch and the hands at the primes give the whole wave -> WaveEuler.lean:315 wave_hasSum, WaveEuler.lean:33 HeckeRec (the recursion that gives b(n) from the b(p)).
  The hands alone fix the wave: Dec24/GravityLaw/WaveRamanujan/MultOneFull.lean:107 multiplicityOne.
  Drawn: the Fourier series with only the n built from the primes so far (after seven still 11 per cent off, all of it low down); with all primes to 479 it
  agrees with the wave to 10^-6 of its height
- the table is a slice of a bigger one, with ten directions -> Dec24/PlaneJoins/AE3Star.lean:89 ae3_in_star (its three mirrors are mirrors of the ten-dimensional
  one: two of the ten walls and E8's highest root), Dec22/HartnollAdelic/AE3Walls.lean:37 pair_eq_pairD; that the big one is M-theory's: Damour and Henneaux,
  cited in WallLattice.lean. The parallel sheets are a schematic drawing
27 December: "light" is the state no step changes, as it is named in Part III (p3_gap); breaths after the fillings, the handful of primes and the area.

## IV.7 Empty space with energy in it (`sec/p4_vacuum.py`)

**The idea.** Empty space with energy in it: why the energy of a curled-up M-theory vacuum is positive exactly on the mirror at one half, how narrow the room for it is, the minimum the project certifies, and its fluxes in E eight. The viewer should come away having seen one curve do it all: the size of the curled directions is a ball on a curve, the curve is our quadratic, its two crossings meet at one half, leave the line along the mirror and lift the well clear of zero; a little further and the well opens. In the picture x is the tightness (one over the cube of the size, in units of B/C), so the curve is x^6 (q - x + x^2), q = AC/B^2, and its crossings are s and 1 - s with s (1 - s) = q: the vertical line at x = 1/2 IS the mirror. Heights are magnified (x^6 is small); the shape is exact.

**Voice.** Empty space isn't quite empty. Every litre holds the same tiny energy, and as space grows there are only more litres. So everything flies apart, faster and faster. Where could such energy come from? M-theory has seven more directions, curled up too small to see. Their size is a ball on a curve: where it rests is how big they are, and its height is the energy of empty space. Three things push first: a twist in the curled space, a flux threaded through it, and sheets of negative tension. The sheets' share is twist times flux, so what's left is a square, on the gap between the two. And the gap can always close. Energy: exactly zero. The rest is far smaller, and again it comes in three: a field on a wall, one more flux, and between them the trembling of empty space, less two more fluxes. It's our quadratic again, but now the middle one is free. More trembling, and the curve cuts the line twice. The ball rests below zero, and a universe like that falls back in the end. Less, and the crossings meet, at one half. Then they leave the line, up and down the mirror, and lift the well clear. The ball rests above zero: a universe that can stretch forever, as ours seems to. But the window is narrow. A little higher up the mirror, and the well opens. The ball rolls out, and the curled directions unwind. Does anything really sit there? This December, Bruno De Luca, Eva Silverstein and Gonzalo Torroba wrote down a curve with eleven knobs. The project has certified its well. Fence in a point: on every wall, in all eleven directions, the energy is higher than at the centre. So a lowest point is inside. It's above zero, by a number with thirty-four zeros after the point: tiny, and still far more than ours. One caution: that's their reference function. That M-theory really does this rests on their assumptions. Near a Big Bang, the twist and each flux become a wall for a ball in ten directions. They all lie in one lattice we know: E eight, and the added plane of the step. The curled space is folded, and eight fluxes survive. All eight are shortest vectors of that E eight. Write each as a number with one real part and three imaginary ones, and every real part is one half. Turn, and they're the corners of a cube, standing in the mirror. Two kinds, and our flip swaps them. Theirs are all of one. So the mirror at one half is where the energy of nothing turns positive. Turok asks what else could sit behind a mirror.

**What rests on what.**

- dark energy has the same density everywhere and does not thin out, so expansion speeds up -> observation and classical cosmology
- M-theory has seven more directions; the energy of our empty space is the height of the potential at the rest point -> arXiv:2612.30255
- the first three terms: twist (curvature) a^2/4, flux l^2/4, sheets of negative tension -a l/2 (the paper's five-planes, orientifold planes, so not membranes), together ((a - l)/2)^2
  -> Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean:383 tension_completes_square; for every size of the first and third the curve only touches zero
  -> HeckeWell.lean:364 first_balance_extremal. Drawn: x^3 (sqrt A - sqrt B x)^2, and the two amplitudes divided by x^(3/2)
- three terms again: A x^6 - B x^7 + C x^8 -> HeckeWell.lean:50 radial_eq_pot, :56 pot_hecke. What they are: ReferencePotential.lean:46 refEnergy with the paper's scaling
  (X, Y as the 5/2 power of the size, the rest as the first): A = the magnetic field on the E8 wall (and what is left of the square), B = the Casimir energy less
  two fluxes, C = the third flux; recomputed here from the Lean's definitions: q = 0.25073
- a well below zero iff two crossings, at zero iff they meet, above zero iff none -> HeckeWell.lean:258 vacuum_regime; above zero iff s is on the line one half (off its centre)
  -> HartnollTurokVacuum.lean:59 vacuum_selberg
- negative vacuum energy: the universe falls back in the end; positive: it can stretch for ever, faster and faster -> classical cosmology (the inset is schematic)
- the window: 1/4 < q < 1/4 + 1/192 -> HeckeWell.lean:151 exists_well_iff, :301 paper_window, HartnollTurokVacuum.lean:79 window_selberg; drawn: the crossings climb to 0.0722
- G. Bruno De Luca, Eva Silverstein, Gonzalo Torroba, A Frontier de Sitter model in M theory, arXiv:2612.30255, 18 December 2026: checked on arXiv
- their reference potential, in all eleven fields with the whole winding sum, has a local minimum with 6.96e-35 < V < 7.04e-35
  -> ReferenceMinimum.lean:330 exists_deSitter_minimum; the step: higher on the boundary of a compact box than at its centre -> :100 interior, ReferenceGain.lean gain
  Drawn: the potential recomputed on the walls of that box (|y| <= 1/500, |dx|, |dy| <= 1/1000, |b| <= 1/10), on planes through its centre turning through all eleven
  directions; the heights of the rim are on a compressed scale (labelled), all above the centre
- scope: that M-theory realises it rests on the paper's assumptions -> its abstract; ReferenceMinimum.lean, module text. It is far larger than the measured one -> observation
- near a singularity such energies act as walls for a ball in ten directions -> Damour, Henneaux, Nicolai (cited in WallLattice.lean); each term is a wall:
  WallLattice.lean:64 energies_are_walls. The twist and the eight fluxes span five of the ten dimensions and stand behind the table's own ten sides (checked: each
  is a sum of several of the walls of Dec24/PlaneJoins/TriangleStar.lean:1105 starWall), so the five-sided room is schematic and is left open at its corners; the lattice of walls is E8 and one added plane -> :162 split_gram, :172 split_span; the plane of the step: Dec24/PlaneJoins/WallPlane.lean:308 kneser_walls
- the fold keeps eight fluxes -> FluxQuaternion.lean:61 kept_fluxes; all eight are shortest vectors of that E8 -> :538 flux_octavians (checked again in `prepare`)
- as quaternions they are (1 +- i +- j +- k)/2: real part one half -> :130 flux_units
- two kinds, swapped by u -> 1 - u, which for them is the conjugate -> FluxQuantumNumbers.lean:55 swap_sector, :58 quantum_numbers; the paper's own four fluxes
  are all of one kind -> FluxQuaternion.lean:313 reference_fluxes, FluxQuantumNumbers.lean:51 parity_sector
Not said: colour (FluxColour.lean: an assignment, and V.9's subject); that the small table is three of the big one's walls (it is a slice: AE3Star.lean:89).
27 December: "quaternion" is said in plain words, a number with one real part and three imaginary ones; three breaths.

## IV.8 Black mirrors and ghosts (`sec/p4_mirror.py`)

**The idea.** Black mirrors and ghosts: one upright line, the mirror, from the first frame to the last. Whatever stands before it splits into what lies along it (the sum of a thing and its image) and what lies across it (their difference); along counts plus, across can count minus, and a thing that is its own image has nothing across. The viewer should come away knowing how a horizon can be a mirror (the usual ruler, the width, turns back at the throat; the length does not), what a Gram matrix, a Krein index and a ghost are (the table of overlaps, the number of directions of negative squared length, one such direction, which would make a chance negative), and why "every zero on the line" is "no ghosts" (a pair off the line brings one difference, and with it one minus).

**Voice.** Let this line be a black hole's horizon. What's behind it? The usual answer is an inside. Come closer, and a clock at rest runs slower, until at the horizon it stops. The curve goes on, down through the line. But space there is a funnel, and the usual ruler is its width. At the throat, that ruler turns back. Measure along the length instead, and nothing stops: the funnel opens again, into a second outside. On that ruler, the curve only touches the line, and climbs again. No length along the funnel gives the inside. And draw the rate itself without a kink: it changes sign in this mirror, so on the mirror it has to be zero. That's the horizon. Kostas Tzanavaris, Latham Boyle and Turok call it a black mirror. It's a proposal. From outside, it has the same pull and the same heat. Fall in, they suggest, and you'd never get through: every particle would meet its own mirror image there. But an image can count with a minus. Take two arrows, mirror images, and write down every overlap: their Gram matrix. It knows the length of every mixture, and the mixtures of length one make an ellipse. Let the overlap grow, and the ellipse stretches across the mirror. Push it past what real arrows allow, and it opens. Across the mirror, squared lengths have gone negative. Count such directions: that's the Krein index. Here, one. Quantum mechanics turns squared lengths into chances: Max Born's rule. A chance can't be negative, so such a direction is called a ghost. Some theories of gravity have one, a second carrier of their force: a curve crosses its line twice, once down, once up. So the two count with opposite signs. Sam Bateman and Turok found a simpler theory with ghosts, a single field, and a mirror hidden in it. What you can measure there looks the same in the mirror, up to pieces of length zero. Those pieces add nothing, so no chance is negative. That's proved to lowest order. Now put the mirror at one half, and suppose a zero of zeta stood off it. It would have a partner across. Read the pair with any test wave, and you get a point: how the two agree, along the mirror, and how they differ, across it. In Weil's balance each is multiplied by its partner's, so what differs counts as a minus. Index one. A ghost. Slide the pair onto the line. Now they agree, whatever wave you try, and nothing is left across. Every pair off the line would bring one ghost. So the Riemann hypothesis says: no ghosts. It's proved, by another road. Every zero sits on the mirror. So what are they the tones of?

**What rests on what.** (T = theorem of the tree, C = classical, P = the authors' paper, N = computed here, S = schematic; TR = Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean, GH = Vendor/Whole/Nov17/GhostHost.lean)

- the square of the rate of a clock at rest is 1 - 2m/r; it is zero at the horizon r = 2m and negative inside -> C (Schwarzschild). Drawn from the formula
- the funnel is the equator's slice of space, embedded: with r = 2m(1 + (x/4m)^2) the length x along the axis IS the height of the embedded funnel, x^2 = 8m(r - 2m)
  -> C (Flamm), N. The width r has its least value at x = 0 and grows on both sides; no x gives r < 2m -> elementary. Each ring stands for a sphere -> said on screen.
  While the funnel is up, the bars of the two rulers have its scale: the width less the throat's, x^2/8m, and the length x
- in x the square of the rate is (2m/r)(x/4m)^2: it touches zero and rises again, the same on both sides -> T TR:153 mirror_coordinate
- the rate drawn as one smooth curve, x/4m times the root of 2m/r, changes sign with x, so it is zero on the mirror -> TR:153 with T OddDirichlet.lean:34 odd_fixed. It is the smooth function
  that is odd (P, arXiv 2412.09558, appendix D: a(x) odd); a clock's rate is its size, and in the authors' mirror time runs forward on both sides (P, section III and appendix B.3), as the two clocks do
- black mirror: two outsides that meet on the horizon, mirror images, with no inside; the authors call it a proposal; the same outside, and the same temperature, since the
  circle of imaginary time closes with the same period -> P; the period for Kerr T TR:176 mirror_period. What falls in meets its own image at the horizon: their picture ("they suggest"), which they
  call speculative -> P section III. The fall is that of a stone dropped from rest far away, in its own time -> N. Their price, not said: two of the metric's numbers vanish at the seam -> P eq. 6
- the Gram matrix, and the ellipse of the mixtures of squared length one: for the table ((1, c), (c, 1)) the squared length of x a + y b is (1 + c)(x + y)^2/2 + (1 - c)(x - y)^2/2, so an
  ellipse for |c| < 1, open for c > 1; two arrows of length one never have c > 1 -> C (Cauchy and Schwarz), N: the arrows, the table and the curve are one number c
- the number of negative directions is the Krein index of the form -> C (for finitely many). For c > 1 it is one -> N
- Born's rule: a chance is a squared length -> C (Max Born, 1926); that a fixed mirror symmetry makes every squared length honest: T GH:81 krein_kappa_self
- a force with two carriers at the two crossings of a quadratic: 1/((X - A)(X - B)) is the difference of 1/(X - A) and 1/(X - B) over A - B, so they enter with opposite signs, because the
  curve goes down through the line at one and up at the other -> T TR:74 two_pole, :83 ghost_pole; gravity with four derivatives has such a pair, the graviton and a ghost
  -> C (Stelle 1977), P (2609.11750 eq. 58, 64)
- Bateman and Turok's theory (2607.00096), one scalar field with four derivatives, has a hidden symmetry that trades two null fields -> P, T TR:66 ghost_swap; a state that is even under the trade plus a part that is null and
  orthogonal to it has the squared length of the even part, so not negative (the null part does stick out across; it adds nothing) -> T GH:226 weakGhost_nonneg; that all chances are positive they prove at tree level ("lowest order") -> P. The three
  panels are three pairs of such fields; the arrows in them are examples -> S
- zeros: the mirror image of a zero at one half is 1 - conj(rho); a test wave's readings of a pair are A + iB at one and A - iB at the other, A = int g cosh(dt) cos(ct), B = int g sinh(dt) sin(ct),
  d the distance from the line, c the height -> T GH:246 coshPart_reflect, :255 sinhPart_reflect, Nov05/EFBridge.lean:10591. In Weil's balance each reading is
  multiplied by the conjugate of its partner's, so the pair counts A^2 - B^2 (twice, one for each) -> GH:54 krein, T GH:425 payment_eq_qHyp, :197 krein_ghost_self.
  So a pair off the line has the table ((0, 1), (1, 0)), index one; a zero on the line is its own partner, its table is (1), and it has none -> from GH:54 krein
- on the line B = 0 for every test wave -> T GH:431 sinhPart_eq_zero_of_helicity. Drawn: A across the mirror's length, B across it, for 90 test waves, computed from the two integrals for a pair at the
  height 23, as it slides from 0.32 off the line to the line -> N. Such a pair does not exist; the other beads are zeros of zeta -> N
- the Riemann hypothesis says that every zero is its own mirror image: no ghosts -> T GH:413 rh_iff_ghost_free. It is proved, not by this road (LIVE_PROOF.md, 2026-11-17: the ghost symmetry
  of a test wave is its positivity, so it gives no proof) -> T Theorems/Thm_RH_riemann_hypothesis
Not used: the mirror's radial equation is Friedmann's polynomial when the mass is taken out (TR:165 mirror_radial), and the shared recipe with Yang-Mills (Dec25/WeakCoupling/OnePrinciple.lean):
true, and each needs a picture of its own.

## IV.9 Primes are loops (`sec/p4_orbits.py`)

**The idea.** Primes are loops (Alain Connes). Strike a loop and you can hear it two ways: as echoes, one for every lap, or as notes, the waves that fit it. Each prime is such a loop, and Riemann's zeros are the notes: the two lists make one curve. So a table built from a few echoes already knows the notes: its quietest sound is the one that misses them all, and falls silent on Riemann's zeros, always on the line. The viewer should come away knowing why a prime is a loop (a ruler cut into p parts without end is the same ruler after a zoom by p, and not before), why the zeros and the primes say the same thing (echoes and notes of one sound), and why a finite table's silences cannot leave the line (a stray pair would be a second quietest sound).

**Voice.** Of loops, says Alain Connes, one for every prime. To hear why, strike one. The pulse runs round both ways, and comes home: an echo every lap. But the same sound is a stack of pure notes, the waves that fit the loop. One sound, heard two ways. So which loop is a prime? Take a ruler, cut into halves, and halves again, without end. Zoom in, and at exactly twice the size, it's the same ruler. You're home. Cut by threes, and nothing short of three brings it home. In the space that Connes and Caterina Consani study, that's a prime: a closed loop, as long as its logarithm. Set a runner on every loop, all at one speed, and mark each time one gets home. Two. Three. Two again. Five. Every extra lap counts for less. And the notes? In part one, the waves of Riemann's zeros added up to the steps of the primes. Here it is again, as sound. Take a smooth hum, and take out one note for each zero. Ten. A hundred: the same echoes. That's Weil's formula: the hum, less the sum over the zeros, is the sum over the loops. Add up the loops instead, and the sound swells at the zeros. A few give only a blur. So Connes, Consani and Henri Moscovici listen differently. Keep the hum, and only the echoes up to some length. One table of numbers then tells how loud any sound that short will be. Ask for the quietest. Loud means striking the zeros' notes, so the quietest sound tries to fall silent at each. With one echo in the table, its first silence is right to a few parts in a million. With three more, to twenty digits. Its silences all sit on the line. A pair that strayed could be divided out, leaving two sounds whose loudness, above the quietest, adds up to nothing. Neither can be below it, so both are just as quiet. But if the quietest stands alone, as it does here, and sounds the same backwards, that can't be: a theorem, by Connes and Walter van Suijlekom. Whether the match goes on forever is open. An older dream is named after Hilbert and Pólya: one operator, with the zeros for its tones, so evenly balanced that they'd have to lie on the line. Richard Laugesen's new equation has exactly those tones. The balance is what's missing. A loop can say more. Take the golden ratio's rule: a number whose square is itself plus one. Count in elevens, and two numbers obey it. So lay two strands along eleven's loop, and they close up as two. Count in twos, and none does. Round two's loop the strands change places, and only a second lap brings them home. That's how a prime splits, or doesn't. One loop for each prime. And as you go round, something turns.

**What rests on what.** (T = theorem of the tree, C = classical, P = the authors' paper, N = computed here; paths under Vendor/Whole/ unless given)

- a loop of length l struck once: echoes at 0, l, 2l, ... are the sum of the notes 2 pi k / l -> C (Poisson's sum); beat 0 draws 25 notes on a loop of length log 2,
  pulses 0.022 wide. Its first five notes stand on the scale at their true heights
- a prime is a loop: the marks k / p^n are the same set after a stretch by c > 0 exactly when c is a power of p, so the zoom closes up first at p, and the loop is log p
  long -> T Nov08/Orbits.lean:84 stab_zInv_iff, :131 stab_zInv_exp_iff. That these are the closed loops of the space of Connes and Consani -> P (On the Jacobian
  of Spec Z, 6.3; Knots, primes and class field theory; `literature/papers/connes2026*.md`). Tick heights are drawn by spacing on the screen, so the drawing has the symmetry
  of the set. Rings and bars are to scale, lap against lap, and every runner keeps one speed (0.351 in log a second) from first to last
- the k-th lap of the loop of p weighs log p / sqrt(p^k) -> T Nov08/KnotsPrimes.lean:90 orbit_weight; both directions weigh the same -> :102 orbit_two_windings; the primes'
  part of Weil's form is the sum over these laps -> :135 primeComb_eq_orbits, :185 weilForm_eq_places. One loop's laps fall like one over the square root of the stretch
- Weil's formula -> T Theorems/Thm_RH_P2M_ConnesRZ_explicit_formula.lean ConnesRZ.explicit_formula; with every zero on the line (`RH.riemann_hypothesis`) it reads, for a
  bell e = 0.022 wide at u > 0: sum over n = p^k of log p / sqrt n * bell(u - log n) = 2 cosh(u/2) - e^(-u/2) / (1 - e^(-2u)) - 2 * sum of cos(g u) e^(-(e g)^2 / 2)
  over the zeros g > 0: the hum, less the zeros, is the loops. The hum is the pole and infinity's own place (T KnotsPrimes.lean:163 levy_density_hasSum). The minus: Connes reads the
  zeros as missing notes, an absorption spectrum -> P. Both sides are computed: with 100 zeros the bumps are 4.4 to 13.3 high, and the two sides differ by at most 0.009 (at the
  left end; 0.002 beyond u = 0.5) -> N
- "here it is again, as sound": it is part one's formula (sec/p1_riemann.py, beat 2: psi(x) = x - sum of x^rho / rho - log 2 pi - (1/2) log(1 - 1/x^2)), differentiated in u = log x and divided by
  sqrt x -> C. The step of psi at n = p^k, height log p, becomes the echo at log n of weight log p / sqrt n; the wave of a zero becomes the pure note e^(i g u); the ramp becomes e^(u/2), which is the
  hum up to the tail e^(-5u/2) / (1 - e^(-2u)) -> N (checked). So the two pictures lie on each other after two changes, both said on screen: the ruler goes from numbers to their logarithms, and each step is divided by
  the root of its number (and all by one common scale). The staircase and its hundred waves are drawn with part one's own functions, over 1 to 48, 0.55 high for its 0.40, and higher in the frame
- the other way: the loops shorter than U, tapered, heard at the pitch t (with the hum's share), are the sum over the zeros of a peak at each, about 9 / U wide; U runs from 1.05 to 4.1 -> T the
  same formula, N. Scaled to the frame's width
- the hum and the echoes shorter than some length, their table, its lowest state, and that its silences sit on zeta's zeros: A. Connes, C. Consani, H. Moscovici, Zeta Spectral Triples,
  arXiv 2511.22755 (27 November 2025) -> P; every number shown is computed here (`compute/receipts/2026-10-30_ground_state` had found it with another basis)
- the table: entries (b_m - b_n)/(m - n), m, n from -16 to 16, of Weil's form on sounds shorter than log x -> T Definitions/Def_U63_ConnesQuadProp41.lean:324 qWeil,
  Theorems/Thm_RH_ConnesVSQuad_specialQ_qWeil.lean; closed forms here, checked against the definition by quadrature -> N. Colour is the sign and size (compressed)
- loudness is that form, and it is the sum over the zeros of the square of the sound's answer there -> T Nov17/ZeroSidePolar.lean:32 weilForm_eq_zeroSide (smooth even sounds),
  with the Riemann hypothesis; checked with 813 zeros -> N. So the quietest sound is nearly silent at the zeros ("tries to"): the reason, not a theorem about how nearly
- the purple curve along the mirror is the sound's Fourier transform by height, divided by a positive function to even it out: its zeros are not touched
- window log 2.99, one echo (2): loudness 8.0e-8, first silence 14.13479 against 14.13473, 4.6 parts in a million; window log 6.99, echoes 2, 3, 2^2, 5: loudness 4.6e-25, first
  silence right to 22 digits -> N
- all its silences are on the line, if the lowest level is simple and its sound even -> T Vendor/Oct31/ConnesVSFull.lean:387 theorem_5_6_vendored (finite table), Theorems/
  Thm_RH_ConnesVS_theorem_6_1.lean and Thm_RH_ConnesVSQuad_theorem_6_1_weil.lean (whole table: isolated lowest level H2, even trial sounds H3): Connes and W. D. van
  Suijlekom, arXiv 2511.23257 (28 November 2025). For the tables shown the lowest level is simple and even, the next one 988 times louder, and all 32 zeros of the finite sum are real -> N
- the step that does it -> T ConnesVSFull.lean:102 real_roots_of_ker_vendored: divide a stray zero s out, v_j = x_j xi_j / (x_j - s) = a + i c; then Im s * (Q(a) + Q(c)) = 0 for Q the loudness above
  the lowest level, Q is never negative, so both a and c are on the lowest level, and one of them is not a multiple of the sound we had. In beat 8 the lowest level, the levels over it and their spacing (by
  powers of ten) are the table's own; how far the two sounds swing is schematic, that the swings cancel is the theorem
- before that, a "what if": the second and third silences of the same table moved together and then off the line, up to 3 units of pitch, to the scale of the mirror; sound, answers and loudness are computed
  from the table: 4.6e-25 becomes 1.9e-8 where they meet and 1.9e-7 at 3 units off (with one echo: 25 times louder where they meet, 28 at half a unit off, 94 at two) -> N. This moved sound
  is no longer the quietest; the argument is the theorem, not this
- that these silences tend to Riemann's zeros as the window grows is open: `hconv`, with H2 and H3 at every level, in Nov10/WireConnes.lean:272. The Riemann hypothesis is
  proved by another road -> `RH.riemann_hypothesis`. Connes and Consani's Sonin trace identity is only a statement in the tree and is not used
- Hilbert and Polya's dream: a self-adjoint operator with the zeros for its spectrum, which would force them onto the line -> C. The level beam stands for self-adjoint: schematic
- Laugesen's Dirac equation (Richard S. Laugesen, arXiv 2612.37040, 22 December 2026): its spectrum is exactly the zeros, and it is not self-adjoint, nor boundedly similar to it -> P;
  a solution at every real tuning -> T Dec25/ZetaDirac/DiracEigen.lean:95 dirac_first, :107 dirac_second; square integrable exactly at the zeros -> T EigenL2.lean:260 memLp_vD_iff. The curve is the
  second component, freed of its own turning: Re W / sqrt F. On any finite set of simple zeros another inner product balances it -> T KreinGram.lean:384 hpForm_span_pos,
  DiracEigen.lean:178 hpForm_dirac_symm; not for all at once in the usual one -> T MetricNotL2.lean:92. Not said in the voice
- the double cover by the golden field: over p, not 5, it comes back as chi_5(p) = 1 or -1 -> T KnotsPrimes.lean:279 chi5_monodromy, :203 fix_card_units, :497 card_components_mul_orderOf. The loops over
  p are the primes over p: two if x^2 = x + 1 has two roots modulo p, one, twice as long, if it has none, and one for p = 5 -> T Nov08/GoldenResidue.lean:820 maximal_split, :834 P_ne, :752
  maximal_inert, :788 maximal_ram, :802 c_ram. Modulo 11 the roots are 4 and 8, modulo 2 there is none -> N. One full turn of the pair stands for 1 and a half turn for -1: the turning
  itself is the drawing's, and side by side the two loops are not to scale (log 11 is 3.46 times log 2). The words name eleven and two only; five, where the rule has one double root, neither splits nor stays whole
Changed for the script edit, 27 December: beat 4 looks back to the staircase of part one and drops its steps onto the echoes; beat 10 says the rule first, then takes eleven and two one at a time, and only then
side by side; a breath after beats 0, 2 and 7; "forever" in one word.
New in Part IV. It opens and closes on the mirror.

## IV.10 Angles that move (`sec/p4_angles.py`)

**The idea.** Angles that move: what turns, as you go round a prime's loop, is a hand. The mirror at one half is bent into a circle, one wave of the billiard sits on it as a pair of hands, and the chapter follows that wave: at one prime, at every prime, and as a crowd. The idea: a hand can only turn, and everything follows from that. Go round again and it turns again, so the numbers at the powers of a prime are the shadows of a turning spin, while the even state, which has no hand, flies off along the line and always wins. The hands of a curve never fall into step, because each has a weight only on its own prime's scales. And still the crowd of hands has a shape, because a hand with a gap to its mirror image has a whole sphere of ways to stand: the shape is the square of the gap. That gap is the heat of a lost hole. One hand is one turn of the sky.

**Voice.** What turns is a hand. Take our wave, and one prime. Bend the mirror into a circle, and the wave sits on it as a pair of hands, one up, one down. Go once round the prime's loop, and each hand has turned by its angle. Go round again, and each hand can go on, or back. So two trips end in three places, three trips in four. Count each place once, add up their shadows on the middle line, and that's the wave's number for that trip. A spinning particle turns in just this way. The even state has no hand. Its beads fly apart along the line, and with every trip they leave the wave further behind. That no note ever beats the even state is proved, at every prime. That's the gap again. Now set every prime going, like a wall of clocks. A loop is as long as the logarithm of its prime, so every hand keeps a pace of its own. Stop the clocks, and count trips. Could some mixture of turns, at different primes, ever come out even? For a curve, never. Five's two roots multiply to five, and one of them carries all of it. So on the scales of five, only five's own hand weighs anything, and nothing can cancel it. The same goes for seven, and for eleven. Leave out the primes whose hand rests at a simple fraction of a turn, and a curve's angles are strangers. That's proved. For our wave, nobody knows. And yet the crowd has a shape. Drop our wave's hands into bins, nearly ten thousand primes of them. Few pairs come close to meeting. Most stand wide open. Why that shape? Let the gap between the hands point any way in space. It sweeps out a sphere, and a wider gap has more room. So if every prime picked its turn blindly, the crowd would follow that room: the square of the gap. And that's what we see. A curve's hands do the same, and if it has no extra symmetry that's a theorem, by Richard Taylor and others. For our wave, if every hand is on the circle, the project has the average and the spread. The full shape is open. Now read the hands as the two horizons of a lost hole. When they touch, it's cold. The wider they stand, the more heat. The shape of the crowd is that heat, squared. So one prime is one turn of the sky. The even state zooms it. Our wave only turns it, if all its hands are on the circle, and that's still open. One man saw how much that sky can tell us: Roger Penrose.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here; all paths under Vendor/Whole)

- the wave is the lowest odd note of the table, R = 9.533695, the one of p3_billiard, p4_table and p4_gas; its picture is p3_billiard's cache -> N
- the line at one half, wound on a circle by s -> p^(s - 1/2), one for each prime -> C; inside the bound the pair is e^(i theta) and e^(-i theta)
  -> T Dec13/BoostRotation/BoostRotation.lean:123 angle_of_ramanujan. The wave's hand at the prime 7 is at 111.9 degrees -> N
- once round the prime's loop, as long as log p, the hand turns by its angle -> T Dec24/PrimeLayer/WaveClocks.lean:396 matter_orbit; the clocks run at that rate
- the number at the k-th trip is the sum of the shadows cos((k - 2j) theta), j = 0..k, each place once
  -> T Dec24/PrimeLayer/SatoTate.lean:81 hecke_pow_eq_su2Char, :91 wave_coeff_pow (given the bound); BoostRotation.lean:258 su2Char (that sum), :361
  heckePow_rotation. Splitting every place in two and keeping each once is :282 su2Char_succ_succ
- a spinning particle with k + 1 states turns by the same list of angles: su2Char is the character of SU(2) at spin k/2 -> T :336 su2Char_mul_sin (Weyl)
- the even state's beads are at p^((k - 2j)/2), all on the line -> T :375 heckePow_boost, :402 vacuum_eq_boostChar. The picture zooms out by sqrt 7 at every trip,
  so the outermost bead stands still. Our wave is left behind ever further: |hand|/|even| <= (k + 1) p^(-k/2) -> T :408 long_range_decay (a wave on the circle, as
  this one is at 7 -> N)
- "no note ever beats the even state, at every prime": the note's number is strictly below p + 1, with no hypothesis
  -> T Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt; at every later trip it is at most the even state's -> :529 vacuum_every_rung_iff
- the question of beat 4 is about whole-number mixtures of the turns in one trip, not about the clocks' paces, angle over log p: so the clocks are stopped first and
  every hand is set where one trip puts it. Not known for the wave; the theorem below needs whole numbers -> its hypotheses
- strangers, for a curve: for distinct primes with p not dividing the curve's number, the angles and pi are independent over the rationals
  -> T Dec13/PhaseIndependence/AngleValuation.lean:220 heckeAngles_linearIndependent. The step that does it, :128 heckeAngles_mult_indep: at the
  prime p the two roots of p have different p-adic sizes (:62 norm_sq_le_of_norm_eq), at every other prime both are units (:44 norm_eq_one_of_add_mul).
  So on the scales of p only p's own hand weighs, and the others' trips, laid against it, cancel nothing; the blocks are the trips of each hand (2, 3, 1:
  an example). "One of them carries it all": the two roots multiply to
  p, and when p does not divide the curve's number one of them is a unit at p -> :62 with :96 satake_mul. Which one is a choice; drawn: the gold one
- the curve is y^2 + y = x^3 - x, the one of p3_quadratic; its numbers at 5, 7, 11 are -2, -1, -5 -> N (PARI). For p > 3 the condition fails only when the number is
  0, a hand at a quarter turn, as at 17, 19 and 257; at 2 and 3 this curve's hands are at 135 and 150 degrees, simple fractions of a turn as well -> N.
  Those are 0.32 per cent of the primes below 100000 for this curve -> N; for a curve with extra symmetry they are half of all (y^2 = x^3 - x: 50.1 per cent -> N), so
  the voice does not call them rare
- the crowd: the wave's hands at the 9592 primes below 100000, all on the circle (largest |2 cos| 1.9984) -> N, Hejhal's method and one fast sine transform;
  Hecke's relations hold to 2e-8, and the first hundred values agree with p3_billiard's. The curve's: 9591 primes (37, where the curve has a fault, left out)
- the shape sin^2: the gap 2 sin(theta) is a stick that may point any way in space; the turns of a given angle form a sphere of radius sin(theta)
  among all turns -> C; the density (2/pi) sin^2 -> T Dec14/HeckeAngleLaw/HeckeAngleLaw.lean:56 haar, :206 integral_su2Char_haar (Weyl's orthogonality)
- "a theorem, by Richard Taylor and others": Sato-Tate for elliptic curves over Q without complex multiplication -> C (Clozel, Harris,
  Shepherd-Barron, Taylor 2008 to 2010; Barnet-Lamb, Geraghty, Harris, Taylor 2011). Not in the tree for a curve
- "the average and the spread", if every hand is on the circle -> T SatoTate.lean:567 stMoment_one_of_edge with Dec25/WaveEdge/Edge.lean:23 waveEdge
  (its hypothesis, since proved; the two are not yet composed into one statement), and :379 stMoment_two. The means are weighted by p^(-s), s -> 1.
  Drawn: mean of cos 0, mean of cos^2 a quarter, so the arrow runs from 60 to 120 degrees. The third and fourth moments are known outside the tree, from the symmetric
  cube and fourth power (Kim and Shahidi 2002, Kim 2003) -> C, noted at Dec22/HartnollAdelic/SymPowerDoor.lean:14; not in the tree. The law itself, the full shape: open
- the heat of the hole whose horizons have the ratio e^(2 i theta) has the squared size 4 sin^2(theta) -> T Dec25/HoleComplexTime/HeatAndSpin.lean:238
  wave_heat: the square on the gap. For a real hole the same formula is 1 - r-/r+ -> :47 heat_share, cold when they meet. A reading: a hand is not a hole
- one prime is a turn of the sky by twice its angle; the even state zooms it by log p, log 7 = 1.946 as drawn -> T Dec25/PenroseSky/Sky.lean:361 vacuum_sky, :373 ramanujan_iff_sky_turns;
  the notes only turn it exactly when Ramanujan's bound holds -> :397 rp_iff_sky_turns; open
Changed from the brief: the first moment of a note is proved too (waveEdge), not only the second; independence of the angles is proved for whole numbers only,
so for the curve and not for the wave; at the primes 2 and 3 our curve's hands are not strangers to pi, so the picture weighs 5, 7 and 11.
Changed 27 December: beat 4 starts from the curve, gives the reason once, on one large set of scales (seven and eleven follow quickly), and ends on the wave, whose
wall of clocks comes back; a breath after the gap and after the heat.
The last sentence does not say Penrose was the first: that a moving observer's sky takes circles to circles is in Plummer (1910) already -> C.


---

# Part V · Deeper: Penrose and what light sees

## V.1 The next aeon (`sec/p5_aeon.py`)

**The idea.** The other half-turn: Penrose's next aeon. What comes after the end? If only light is left, nothing tells huge from tiny, and the end can be glued to the next Bang; the rule for that, size to minus one over size, is a half-turn of the sky on which the sizes lie. The idea: put every size a world can have on the sky. Then Penrose's rule, Turok's mirror and "large for small" are the half-turns about its three axes, and how fast the world runs round the sky, drawn as a distance, is one outline that carries the rest: it is the same after a half-turn (the next aeon obeys the same law), one grain of dust makes it lopsided, its upper half repeats its lower (size one is half way), and it is the outline of the shell round a spinning hole.

**Voice.** Part five is Penrose. Under that same sky, he asked what comes after the end. Wait long enough, and in his proposal everything with mass is gone. Only light is left. But a clock needs mass, and so does a ruler. Zoom in on a world of light as far as you like, and nothing in it tells you that you did. So he glues two ends together. Squash the endless future of one world, stretch the Big Bang of the next, and light runs straight through. He calls each world an aeon. Do the equations allow it? Take a world of light, curvature and dark energy, and lay every size it can have around that sky: nothing at the foot, endless at the top, and half way up, one, where light and dark energy are equal. Penrose's rule: the next world's size is minus one over this one's. On the sky, that's a half-turn. Endless comes down to nothing, and the climb begins again. The mirror that Boyle and Turok put behind the Bang is a half-turn too, about the upright axis. Do both, and you get the third: one over the size. But a world is more than its size. It's also how fast it grows. Plot the two together, and it runs along a curve. Redraw it a little, and it has the chord rule from part one: the line through two of its points finds a third. The Bang is a point on it. Draw the line from now through the Bang, flip, and you're at the same moment of the next aeon. Add the Bang twice, and you're home. Let the numbers be complex, and the curve is a torus. What we drew is two loops on it. Penrose's half-turn slides along one loop. Turok's crosses to the other, the mirror world. Now draw how fast the world runs round the sky, as a distance from the middle. Turn the outline half way round, and it's the same: the next aeon obeys the same law. Add one grain of dust, and it isn't. So all mass has to fade, and nobody knows that it does. By light's own clock an aeon is finite, and at size one it's half over. How long is it? Gauss knew a way. Average the longest reach and the shortest, two ways, over and over. The outline rounds off, its total time never changes, and soon it's a circle. And that outline measures something else. Turn it on its side, and it's how high the shell round a spinning black hole stands, above midway between its horizons. Add up an aeon by light's clock, or one over that height from pole to pole, and it's the same number. Not the same place. But just inside that shell, Penrose found he could take energy out of a black hole.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here, P = Penrose's proposal; AC = Vendor/Whole/Dec25/AeonCurve, HC = Vendor/Whole/Dec25/HoleComplexTime, HT = Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean)

- everything with mass fades, and each world is followed by another -> P (conformal cyclic cosmology), said as his proposal; not established
- a clock and a ruler need mass; light's laws are the same at every scale, so light alone fixes no scale -> C. Drawn: the light cone is the same at every
  zoom, the ticks of clocks (hyperbolas) are not
- the squash and the stretch are changes of scale: the surfaces have the radius size^s, s from 1 to 0, on light's own clock, so the slope of light never
  changes -> N; that the size of the next world is minus one over this one's -> P (Tod's form, AC/Crossover.lean docstring)
- the world: light, curvature and dark energy only, a'^2 = a^4 - K a^2 + 1 in the units where light and dark energy are equal at size one
  -> T AC/Epochs.lean:34 constraint_iff_epoch. Drawn: K = 1.24, a closed world that never turns back (K < 2), chosen because its hole at the end has the
  spin 0.9 of the picture the next chapter opens on
- sizes on the sky: w = tan(phi/2), phi the angle from the foot; zero at the foot, endless at the top, one half way -> C
- size -> -1/size is the half-turn about the axis to the eye, -size (Boyle and Turok's sheet swap) about the upright one, 1/size about the one from left to
  right; each two make the third -> T HT:99 sky_crossM, :104 sky_sheetM, :109 sky_dualM, :117 move_crossM, :133 move_sheetM, :153 move_dualM,
  :144 crossM_mul_sheetM (as matrices up to sign, :157 quaternion_relations); the same three on the world's own curve: :224 aeon_swaps_are_half_turns
- size and speed plotted together are a curve of degree four, which has no chord rule; redrawn by X = 2(a' + a^2) - K, Y = 2aX it is a cubic, which has one
  -> T AC/Crossover.lean:105 epoch_equation; the Bang is a point of it -> :142
  epochPoint_bang; "through the Bang, then flip" is the chord rule, and lands on (-1/a, a'/a^2) -> T :164 epochPoint_crossover, which is the same moment
  of the next aeon, one aeon later by light's clock -> N
- "the line through two of its points finds a third": two points on the egg and the one they find on the branch, in the look of p1_bsd's chord -> C; the three
  first coordinates add up to the slope squared less 2K -> checked on the curve
- the Bang added twice is nothing -> T :205 bang_add_bang, :221 two_crossovers
- over the complex numbers the curve is a torus -> C; the two pieces drawn are its real points, two loops on it. These two real loops are the world's own (this aeon and the next) and the mirror's (the egg). Penrose's half-turn is half the
  loop; Turok's is half the loop and half the way across -> T :197 epochPoint_sheet, with bang + scri the third point, HT:205 bang_add_scri; places of
  the half periods -> C. The torus drawn has the curve's own shape, long way to short way 1 : 0.726 -> N
- the next aeon obeys the same law -> T AC/Epochs.lean:53 crossover_universe (light and dark energy equal at size one). One grain of dust breaks it -> T :60 dust_iff
- the outline: with a = tan(phi/2) the point goes round the sky at the speed rho, rho^2 = 4 - (2 + K) sin^2 phi, plus mu sin phi (1 + cos phi) for dust mu
  -> algebra from the equation above, checked here; drawn with mu = 0.5, far more than a grain: the screen says enlarged
- an aeon is finite by light's clock, and twice the time from the Bang to size one -> T AC/Length.lean:60 integrableOn_clock, :72 aeon_length
- Gauss: the step (longest, shortest) -> (their mean, the root of their product) keeps the total of one over the outline -> T HC/GaussMean.lean:139 line_step,
  :253 gauss_circle, :294 aeon_life: the aeon lasts pi/agm(2, sqrt(2 - K)) = 2.2805 here -> N. The gauge on screen is that integral, taken from the outline
- the outline is not the shell but its height: at the angle theta from the axis the shell r_E stands sqrt(M^2 - a^2 cos^2 theta) above r = M, midway between the two
  horizons, and that is the outline turned by a quarter; the total of one over it is the aeon's -> T HC/PenroseMean.lean:45 ergo_height, :53 ergo_mean, :262
  aeon_is_hole (mass 2, spin sqrt(2 + K)). Drawn: the heights as white sticks from a point; then the point opens into the dashed line r = M, in Kerr's own
  coordinates seen from the side, and the same heights stand on it, their tips on the shell. Two equal numbers, not a map between the two space-times -> its
  docstring; said aloud. That the match holds angle by angle is the substitution a = tan(phi/2) in those two integrals -> N, to 1e-12
- just inside the shell, outside the outer horizon, energies can be negative, and there Penrose's process works -> T Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean:312
  kerr_dt_ergoregion, :397 split_neg_iff
Not used: rational moments and the L-function (curveL_one_eq_zero_iff_infinite, flat_epochs): true, and a picture of its own.
Changed: the section is new. 27 December: the chord rule is called back to part one, whose chord returns for a moment before the Bang's own; a breath after the
circle and after "the same number", which now stands in a beat of its own.

## V.2 Paying in spin (`sec/p5_process.py`)

**The idea.** Paying in spin: the Penrose process, to the bottom. The idea: two pictures. First a line with a mirror at one half: a body that bursts into two flashes shares its worth between them, half plus and half minus half its speed past a lamp held still. On the shell that speed is the speed of light, so the flash behind is worth nothing; deeper, less than nothing. Then a map, spin across and mass up, with its lines of equal area: a hole may not drop below its line, so the only way to lose mass is a thin wedge; and the wedge is the shell, its two sides a burst at the outer rim and a burst at the horizon. Walks, the primes' holes and waves are moves on that one map. Beyond p3_penrose (the event, the triangle, the sheet): why the flash behind is worth less, and why the whole trade is one wedge.

**Voice.** What is so special about that shell? Hold a lamp still, and let it flash. Near the hole, space is dragged round, and the flash goes with it. On the shell, the lamp sits on the very edge of its own light. Just to stand still takes the speed of light. Now let something fall, and at the bottom of its swing burst into two flashes, one ahead, one behind. Far out, each carries half of its worth. Closer in, it's moving faster, so the one ahead takes more, and the one behind gets less. On the shell, where standing still takes the speed of light, the flash behind is worth nothing. Deeper still, it's worth less than nothing. The hole swallows a debt, and the other flash climbs out with more than fell in: this way, at most about a fifth more. So what did the hole pay? Put every hole on one map: spin across, mass up. Each line joins holes whose horizons have equal area, and each just touches the edge. Past the edge there's too much spin for a horizon. Quantum effects aside, the area can't shrink, so your hole may never drop below its line. To lose mass, it has to leave through this thin wedge, and every way out costs spin. And that wedge is the shell. The move tilts by how fast the swallowed light goes round. At the outer rim it stands still, so the hole slides along the top: it loses spin, and you get nothing. At the horizon it turns with the hole, and the move runs along its line. Nothing is wasted. Start from the fastest hole, take only perfect steps, and it glides down its line until it stops turning. That's all there was to take: a little under a third, and in eight dimensions, spun equally in every plane, nearer three fifths. Be sloppy, and it ends on a higher line, with more locked in for good. The primes' holes are on this map too. Of the mass squared, what stays locked is the larger root's share. The bigger the prime, the slower its hole turns, and the less there is to take. A wave that turns with the hole can do it too. Swallowed, it would move the hole up and to the right, and the slower its pattern turns, the flatter the move. Slower than the hole itself, and the move would fall below the line. That's forbidden. All that's left is the opposite move, out through the wedge, and the wave comes back larger than it went in. What does get out near the edge leaves on a spiral. And Penrose knew that spiral already, as a staircase.

**What rests on what.**

- the opening hole is the shared picture (M = 1, a = 0.9); it is speeded up to a = 0.99 as we swing round to look down its axis
- the flash of a lamp at rest: the null directions of the metric on the equator, each followed at its first speed for a while ("drawn large"): a circle
  dragged round; the lamp is inside it outside the shell, on its rim exactly on the shell, r = 2M -> d_t is null there: Dec24/PenroseProcess/PenroseProcess.lean
  kerr_dt, kerr_dt_pos_iff; the rates: Dec30/ShannonGravity/MirrorRing.lean light_round_iff (p3_penrose null_rates)
- the burst: a body of unit mass and unit energy (at rest far away) at a turning point at r breaks into two flashes at turning points: energies
  E = (1 +- sqrt(2M/r))/2, so sum 1 and product (1 - 2M/r)/4, a quarter of the squared rate of a clock at rest -> PenroseProcess.lean split_energies,
  split_energies_metric, split_roots. sqrt(2M/r) is the body's speed past something at rest there: E = gamma sqrt(-g_tt) = 1 -> classical, two lines. (No
  body can be at rest inside the shell, so the lamp that marks the place goes out there, and the same number is more than one.) So the pair lies evenly about one half: a parabola on its side, against
  1/r; "half each far out" is its tip, r -> infinity
- the flash behind is worth nothing on the shell and less inside -> split_neg_iff; "at most about a fifth more, this way": escape_le, escape_extremal,
  numbers (20.7%). The statement is for this burst; other ways of splitting are not covered by it. The burst drawn at r = 1.25 gains 13%
- the orbits: three bursts at r = 3.2, 2, 1.25, a = 0.99: body and both flashes integrated from Carter's radial equation
  (Dec24/GravityLaw/KerrGeodesic/Carter.lean radial_equation), in Kerr-Schild coordinates. The Lean constructs no orbit
- the map: lines of equal area M^2 = m^2 + J^2/(4 m^2) -> christodoulou; the edge J = M^2 -> angMom_le_mass_sq; each line meets the edge at one point,
  J = 2 m^2, and touches it: (J/2m - m)^2 = 0, algebra; no horizon past it -> classical
- "the area can't shrink": Hawking's area theorem, classical physics, hence "quantum effects aside"; along any change it grows exactly when dM >= Omega dJ
  -> area_grows_iff, area_fixed_iff (Dec24/GravityLaw/Horizon/AreaLaw.lean first_law). To lose mass costs spin -> penrose_step
- the wedge is the shell: the flash behind has E = w L with w = (a - sqrt D)/(r^2 + a^2 - a sqrt D), D = r^2 - 2Mr + a^2 (from Turning, the step in the
  proof of split_energies), and w is the rate at which light aimed backwards is carried round there, the smaller root of g(d_t + w d_phi) = 0: light at a
  turning point has E = w L. So the tilt of the move is that rate: 0 at the rim, r = 2M, Omega = a/(r+^2 + a^2), the slope of the line of equal area, at the
  horizon; it is why the lamp of beat 0 and the wave of beat 8 obey the same rule. MirrorRing.lean flash_rate, wedge, debt_is_paid. The flash is drawn held
  on its circle, at the clock of the marks on the hole
- perfect steps from full spin end at M/sqrt 2: 29.3% taken -> extractable_extremal, numbers; the shell closes with the spin (r+ -> 2M). Eight dimensions, three
  equal spins, at the extremal spin: 59.2% -> MyersPerryProcess.lean cell_irr, cell_numbers (mass parameter). Only for equal spins: with one spin alone, which
  has no greatest value there, the locked part goes to nothing (computed from Myers and Perry's formulas)
- the sloppy walk: every burst a fifth of the way from the horizon to the rim: dM/dJ = w, integrated: ends at 0.880 of the mass, 12% taken -> computed
- the primes' holes: M : a = (q + 1)/4 : sqrt q/2, roots q and 1, drawn at one mass; share of the mass SQUARED that is locked = q/(q + 1), larger root over the sum, the rest is the spin's (irrSqInner_eq_rot);
  the resting masses on the map are the square roots
  -> irrShare_photon, irrShare_hole; a/M = 2 sqrt q/(q + 1) falls with q -> algebra
- a wave (scalar) of frequency w and winding m moves the hole by a multiple of (dJ, dM) = (m, w): slope w/m, the turning of its pattern. Below the line
  exactly when w < m Omega -> superradiant_iff_area; then it comes back larger and the hole's move is a Penrose step -> Dec24/GravityLaw/Greybody/
  ModeStability.lean holeR_gt_one, HoleArea.lean superradiance_is_penrose_step, hole_area_change (the area grows by a square either way)
- the wave drawn: the l = m = 1 solution of the tree's radial equation (Greybody/Potential.lean Qr), ingoing at the horizon, a = 0.95, on the equator in
  Kerr-Schild coordinates; "back" is |R|^2 computed, at most about 0.3% more for this wave. One solution at each speed, mixed between computed speeds
- light near the edge leaves on a spiral -> Dec25/HoleComplexTime/ComplexTime.lean ray, ray_turn; the shared picture grows 1.9 times a turn (a/M = 0.995 in
  distance from the edge). "Knew it already, as a staircase": L. S. and R. Penrose, British Journal of Psychology 49, 1958; the process is Penrose 1969
Not used from the spec: the complex time running up (penrose_process_time) against the Ricci flow (universe_hole_flow): it needs a time the film has not
introduced, and the match of universes to holes there is a definition.

## V.3 The impossible staircase (`sec/p5_stairs.py`)

**The idea.** The impossible staircase: Penrose's tribar, the light of a hole, and Escher's Print Gallery are one thing that fails to close. The idea: an eye cannot tell larger-and-farther from smaller-and-nearer. So a spiral that is the same factor larger after every turn, seen from its tip, is a closed ring, and a staircase on it climbs for ever. For a drawing of joined pieces the same: every piece may be slid along the lines of sight, so a misfit can be moved from joint to joint, but the product once round never changes, and the thing can be built exactly when it is one. For the light of a hole that product is its heat. Escher's picture keeps the misfit and spreads it evenly, by the hole's one complex period.

**Voice.** Here's that spiral. After every turn, the light is further from the edge by the same factor: the same picture, only larger. Now draw it on a cone, and bring your eye to the tip. From there, larger and farther look alike. Every turn lands on the one before, and the spiral closes into a ring. Put steps on it, and you climb forever, and arrive where you began. That's the staircase Roger Penrose published with his father Lionel, in nineteen fifty-eight. So what is wrong with it? Take a simpler one, just three beams. Every corner is fine. It's no trick of the pencil, either. These are three solid beams, cut to fit, seen from the one place where they seem to close. Step aside, and there's the gap. An eye sees directions, never distances. So slide a beam along your line of sight, let it grow as it goes, and the drawing doesn't change. Mend one corner that way, and the gap moves to the next. Mend that one, and it moves on. That was Penrose's own answer. Go once round, and multiply the misfits. If they make one, the thing can be built. If they don't, no choice of distances will ever help. Nothing is wrong at any corner. It's the loop that fails. Now the hole. The misfit is how much its light has grown after one turn. Spin the hole faster, and the misfit shrinks. At full spin it's gone, the ring closes, and the figure can be built. But full spin is where the hole is perfectly cold. So what fails to close is the heat, added up over one turn. Escher put a misfit into a picture. Here's one of ours: a gallery, in its frame a black hole, in the hole E eight, in that a staircase, and in its courtyard the gallery again, two hundred and fifty-six times smaller. Unroll it, with zoom running one way and turn the other, and it's wallpaper. Now tilt the wallpaper, and shrink it by a quarter, until one zoom and one turn together point straight up, and roll it back. Walk round once, and you're one gallery deeper, and nowhere does the picture jump. That's how Bart de Smit and Hendrik Lenstra read Escher's Print Gallery. And the tilt is one we know: the direction of a spinning hole's single complex period, for a hole with three quarters of full spin. The misfit is still there. It's only spread so evenly that no one can point to it. Something that is fine at every joint, and fails only round the loop. Physics has a name for it: flux.

**What rests on what.**

- the light near the edge of a spinning hole is the same picture, larger by e^(2 pi kappa/Omega), after every turn
  -> Vendor/Whole/Dec25/HoleComplexTime/ComplexTime.lean ray_turn; Dec25/PenroseSky/Sky.lean hole_sky_turn. The shared spiral has the factor 1.9
- on a cone, seen from the tip: points (rho, angle) of the spiral on a cone of half angle 38 degrees, drawn by an eye that moves to the tip; there rho drops
  out, so all turns coincide -> computed; that the cone is a way to draw the plane spiral, not the shape of space, is said ("draw it on a cone")
- the staircase: twelve unit steps, flights of 4, 4, 2, 2; the plan does not close, but what is left over points at the eye -> computed; a closed flight
  that rises at every step cannot exist: Dec25/PenroseFigures/ImpossibleStaircase.lean staircase
- L. S. Penrose and R. Penrose, Impossible objects, British Journal of Psychology 49, 1958 -> classical. Oscar Reutersvärd had drawn such a staircase before
  them, in 1937; the film says who published this one, not that they were first
- the tribar: three solid beams at right angles; the end of the third stands 1.363 times as far from the good eye point as the start of the first and is
  cut as much thicker; each beam is cut along the lines of sight where another passes in front in the drawing. Every frame is these solids drawn pixel by
  pixel; from the good point it is closed, from anywhere else not. Sliding a beam to s times its distance (and size) leaves
  the drawing alone: at most 2 edge pixels of 117,466 differ (rounding), and the small picture on screen is drawn afresh from the good point all the while
- mend one corner and the gap moves on; the product of the misfits decides -> possible_iff (the partial products of its proof are the distances chosen one
  after another), same_class_iff (another choice of distances never changes it), tribar. "Penrose's own answer": R. Penrose, On the cohomology of impossible
  figures, 1991 -> the module text
- the hole: one turn cut into steps is impossible exactly when kappa is not 0; at full spin it closes -> hole_staircase, kerr_impossible,
  full_spin_possible; its logarithm is kappa times the time of one turn, 2 pi/Omega: the heat added up over one turn -> spiral_class, log_turn. The bars:
  2 pi kappa/Omega and kappa (M = 1), each over its value at a = 0.99; they are not the same number, they vanish together
- the picture in itself: our own four drawings, each in the middle quarter of the one before, so the whole repeats at 4^4 = 256 -> drawn here; nothing of
  Escher's is copied
- unrolled by the logarithm it has two periods, log 256 (zoom) and 2 pi i (turn); multiplied by 2 pi i/(2 pi i + log 256) their sum becomes 2 pi i, and the
  exponential closes it with no jump (the factor turns by 41.43 degrees and shrinks to 0.7498, a quarter less) -> escher, escher_straightens; de Smit and Lenstra, Notices of the AMS 50, 2003; that Escher's print is so made is their reading
- once round is 256 times deeper: the plain picture beside it is the same point carried back -> computed
- the tilt is the direction of the hole's complex period: 2 pi i/(kappa + i Omega) lies at the angle atan(sqrt(M^2 - a^2)/a) from the axis of time
  -> kerr_complex_period, escher_is_period; for the factor 256 that is a/M = 0.7498 -> print_gallery ("three quarters")

## V.4 Gluing flux (`sec/p5_flux.py`)

**The idea.** Gluing flux: why a flux cannot end, who can notice it, and why that holds two charges together. The idea is one count. A line of flux can be pushed aside for nothing, so only a whole sheet of squares with no gap can notice it; the line could come down over any tile of the floor, so the sheet has a square over every tile, and its shadow covers the floor; each square of the sheet has a price, and at strong coupling the price beats the number of ways to crumple it. So the line passes unnoticed, a loop of two charges is scrambled, and the fading goes by its area. The viewer should leave knowing why the area comes in (the shadow), and why the argument stops when the coupling is weak.

**Voice.** Put a turn on every side of a grid, and go round one square. What doesn't close is the flux. Glue on a second square. The side they share is walked once each way, so it cancels, and only the rim counts. Fold six into a box, and there's no rim left. Whatever flux goes in must come out. So a line of flux can't end. But flip the sign of one side, and the line bends round it, for free: added up over all fields, nothing has changed. So it can wander anywhere. Take two charges, made together, pulled apart, and brought back. With two colours, every line inside their loop flips its sign. Suppose a line costs nothing even to have. Then there are almost as many minuses as pluses, every step apart costs the same again, and the pair never comes free. So does a line cost anything? Only if some square notices it. When the twists are loosely held, few do, and it slips between them. To catch it takes a full sheet, right across the whole grid. One tear, and it's through. The line could come down anywhere, so the sheet needs a square above every tile of the floor. Crumple it as you like: its shadow still covers the floor. No sheet is smaller than the flat one. There are many more crumpled ones. But each extra square allows at most a fixed number of times more choices, and each has its price. When price beats choice, all the sheets together weigh less than a bound that shrinks with every tile of the floor. So the line goes unnoticed, and the charges stay together. On a grid, with the twists held loosely, that's proved, for any number of colours. Hold them tighter, and more squares notice, until nearly all do. The count wins long before that, and this argument goes silent. That case is open. Stay with two colours. Weigh the grid without the line, and with it, and read half the sum and half the difference as a hole's two horizons. What the sheets notice is twice the spin's share, the part Penrose could mine. If the inner horizon closes fast enough as the floor grows, the charges are confined. One more rule for two colours. In four dimensions, four boxes meet at every square, each with a whole number of units. Together they must be even, or the picture counts for nothing. Even at every face. Put a bit on each corner of a cube, ask every face to be even, and see what is left.

**What rests on what.**

- a turn on every side; the flux of a square is what fails to close; two squares glued along a side: the side is run once each way and cancels -> classical
  (Stokes; the holonomies multiply once carried to a common corner); in the tree Vendor/Whole/Dec23/CubeGlue/CubeFlux.lean merge, cap_up. Drawn: turns that add
- six squares closed into a box have no rim, so what goes in comes out -> classical (Bianchi); mod 2: Dec25/ToricCode/FaceDistance.lean wrapAt_cube (a box has no flux)
- turning the sign of one side bends the line round it, and at every coupling the sum over all fields does not change (moving is free; having a line is another matter) -> Dec25/ToricCode/TwistDeletion.lean wordZ_eq_of_sub_eq, integral_openTerm_of_undoesW
  (link signs preserve the measure). Every move drawn is one such flip: the four squares round one side
- if a line cost nothing to have (an assumption, said so): each line through a loop of a two-colour quark flips its sign, and free lines cancel it, by a fixed factor for each square enclosed -> a reading, labelled 'a picture, not the proof'
  (classical picture of 't Hooft and of Mack and Petkova); drawn: independent points, for which the mean sign is exp(-2 density area) exactly. The theorem that carries the step on the lattice:
  the loop is bounded by the share that notices, to the power of its area over the sheet's: Dec24/PenroseProcess/WilsonStiffness.lean:104 wilson_le_stiffness
  (Tomboulis-Yaffe, Nov17/YmGapNewer/KanazawaEndgame.lean:704)
- a square either does not care about the line or, with a share at most 1 - exp(-2 beta), notices it -> TwistDeletion.lean plaqWeight_sub_le, sum_superset_openTerm_le
- the line gets past a set of noticing squares exactly when the set contains no closed sheet that it crosses an odd number of times
  -> Dec25/ToricCode/OddSheets.lean exists_undoesW_iff. Drawn: random squares, the line's way round them found by search; a sheet with a hole; the hole closed
- a sheet has a square over every tile of the floor, because the line's crossings are odd at every place -> FaceDistance.lean wrapAt_eq_wrap, sq_le_weight;
  OddSheets.lean sq_le_card_of_mem_oddSheets; the flat one attains it: plane_mem_oddSheets
- the sheets drawn: closed (even at every side), connected, odd over every tile, checked in `prepare`; made from the flat one by adding and removing boxes
  (every closed sheet of the class is the flat one plus boxes: Dec23/CubeGlue/LatticeCode.lean codeword_decomp)
- at most a fixed factor more sheets for each further square, a fixed price for each square; price below choice: all of them weigh at most
  L^2 (576 eps)^(L^2), once 576 eps is at most a half -> OddSheets.lean card_oddSheetsOf_plane_le, sum_oddSheetsOf_plane_le; TwistArea.lean twist_deficit_area. The chart draws these bounds, at 576 eps = 0.02 and then at 432
- the loop of two charges then fades with its area, on the lattice at strong coupling, for every SU(N), N >= 2 -> Dec25/ToricCode/CentreArea.lean wilson_area_strong_su
  (rectangles in a plane with time whose sides are the box's over powers of two). That this is what holds two charges together is the classical reading of the loop
- weak coupling: eps tends to 1 and the bound says nothing; open -> TwistArea.lean "What is not here"; LIVE_PROOF.md; dag/STATE.md "Now"
- half the sum and half the difference of the two weights (without and with the line) are the horizons of a hole; the share that notices is twice 1 - irrShare, the spin's
  share of the mass squared; the loops are bounded by that share, so its closing fast enough is enough (one direction only: WilsonStiffness.lean wilson_le_mined) -> Dec25/ToricCode/SheetHole.lean word_hole, seam_hole_le; Dec24/PenroseProcess/StiffnessAreaLaw.lean:219
  vortex_deficit_eq_mined. Two colours. Drawn: the bound X^(L^2) on the ratio of the horizons, X = 0.8, L = 2 to 6
- two colours only (SU(3) has three single units that combine, CubeGlue/Colour.lean:366 baryon): four boxes meet at a square, and their fluxes, whole numbers, integrate to zero unless they add up to an even number
  -> CubeFlux.lean four_cubes; Dec24/InversionPath/FourCorners.lean:837 four_flux_even
- the same rule on the six faces of a cube -> FourCorners.lean:274 e8_cube_faces (shown in the next chapter)
The box is drawn in three dimensions; the lattice of the theorems has four, and the line is there a sheet of its own. Said on screen, as is that far more squares
are drawn than notice at the coupling of the chart (a share of 0.085 drawn, 0.02/576 meant); the weak box and the weak chart agree (0.75).
Changed after an independent check: 'free to move' is kept apart from 'free to have'; the hole and the even rule say two colours; bounds are called bounds.
27 December: strong and weak coupling are said as twists held loosely and tightly (Part II's word); the two terms stay on screen.

## V.5 Codes inside E eight (`sec/p5_codes.py`)

**The idea.** How E eight comes out of one bit, and the codes out of E eight. The idea: a code is a remainder. Going up, three bits and one rule (every face of the cube even) make E eight. Coming back, take E eight's points as they are and forget everything but the remainder: by twos the sixteen patterns of Hamming's code appear, by threes the nine words of the tetracode. And the code is the one that the flip between cold and hot cannot see. The viewer should leave knowing why there is a code inside a lattice, and what is special about it.

**Voice.** Sixteen patterns are left. Nothing, everything, the six faces, six slanted slices, and two pyramids. That's Hamming's code, the stencil of part two. Let each corner hold any whole number, odd where the pattern is marked and even everywhere else, and you have E eight, with its two hundred and forty shortest arrows. The cube was three bits. Take them away one at a time, and two hundred and forty drops to twenty-four, to four, to two. Keep one ruler throughout, and only three bits give each point exactly one unit of room. That's what a grid needs, to be its own mirror. Now go the other way. Take E eight as it is. Use eight of its arrows, all at right angles, as a ruler, and keep only whether each reading is odd or even. The two hundred and forty fall into fifteen heaps of sixteen, and each heap carries one of the patterns. The code comes out of E eight: it's the remainder. Take remainders by three, and another code comes out. Look at E eight through four windows. Each shows a flat crystal, with three kinds of place. Call them no colour, gold and blue. A colour here is only a remainder; it says nothing about quarks. One point of E eight is one place in every window. And the four colours aren't free: any two of them decide the rest. That leaves nine words, the tetracode. Sort the two hundred and forty by their word. Twenty-four have no colour: a hexagon in each window. Every other word colours three windows, with three places in each. Three times three times three: twenty-seven. And if one colour is spoiled, nobody has to say which: the other three give it away. Why this code? Warm the crystal. Cold, only the colourless places count. Hot, all three kinds weigh nearly the same. The flip that swaps cold and hot stirs the colours together. Leave colour out, and the flip gives a lopsided answer. Let colours in by the nine words, and it changes nothing. The flip trades every grid for its mirror grid, and E eight is its own. The code is what the flip can't see. Two hundred and forty points, on eight rings of thirty. Turn it by one step, and nothing seems to have happened.

**What rests on what.**

- the corners marked so that every face is even: sixteen patterns: none, all, six faces, six slices through opposite sides, two tetrahedra -> counted in `prepare`;
  Vendor/Whole/Dec24/InversionPath/FourCorners.lean:274 e8_cube_faces; Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean code_rows, ham_steiner. (Hamming's code of length eight, the extended one)
- whole numbers on the corners, odd exactly on a pattern: E8, 240 shortest -> FourCorners.lean e8_cube_faces; CodeDescent.lean:1108 units_tower
- a bit less: 24, 4, 2 shortest arrows -> units_tower (Z, Z^2, D4, E8 as Lam_m); the small figures are those vectors in their planes of symmetry, computed
- with the one form x.y/2 for every number of bits, the room for a point (the root of the determinant) is 1 exactly at three bits -> CodeDescent.lean:834 latDet_eq_one_iff,
  latDet_values (1/2, 1/4, 1/4, 1, 64); a grid that is its own mirror (its own dual) has determinant 1 -> classical; three bits give the tree's even unimodular E8: lam_three
- E8 read along eight of its shortest arrows at right angles, modulo two: the 240 fall into 15 classes of 16, each class a pattern of the code (the sixteenth, all
  odd, has only longer vectors) -> computed and counted in `prepare`; the reading itself is classical (construction A, FourCorners.lean cA)
- four orthogonal hexagonal crystals: E8 is the points whose four charges modulo three are a word of the tetracode -> Vendor/Whole/Dec23/CubeGlue/Tetracode.lean:138 e8_glue;
  Vendor/Whole/Dec25/AbcStacking/ColourHole.lean:49 glue_bijOn. The windows are the projections of the 240 on the four planes of colourRoot, computed
- nine words, any two letters decide the others -> Tetracode.lean card_tetracode, eq_word (the first two); any two: computed in `prepare`
- 24 roots without colour, 27 for each of the eight other words, one for each choice of a place in each of the three coloured crystals -> Vendor/Whole/Dec23/CubeGlue/TetracodeRoots.lean
  card_rootsOf_zero, card_rootsOf, roots_states; Vendor/Whole/Dec25/AbcStacking/ColourStack.lean word_steps
- one spoiled letter is repaired in exactly one way, without being told which -> Vendor/Whole/Dec25/AbcStacking/ColourCode.lean:216 tetracode_perfect
- weights exp(-pi y |v|^2) in one crystal: cold (y large) the colours vanish against no colour, hot (y small) all three are alike -> Vendor/Whole/Dec25/AbcStacking/ColourFlip.lean:393
  cold_confines, :419 hot_frees; the flip y -> 1/y mixes the three shares: flip_zero, flip_one
- the sum over the nine words keeps its form under the flip, y^2 Z(y) is its own mirror image -> ColourFlip.lean:467 tetracode_flip; the sum over the colourless places alone is not
  (flip_zero); both curves are computed; that sum is E8's own theta function: ColourHole.lean:153 crystals_are_E8
- the flip trades a grid for its mirror grid (the places that meet every arrow of the grid in a whole number) -> classical (Poisson summation); for the colourless places it is flip_zero:
  the flip of their share is the sum over all the places, three for each colourless one; E8 is its own mirror grid -> its Gram determinant is 1 and the inverse is whole, checked in
  `prepare`; lam_three, latDet_eq_one_iff. Drawn: the lines ruled by two arrows of the crystal, their crossings, and the page folded over
- the mirror grid of a grid with room r has room 1/r (the small squares of the third beat) -> classical; computed from latDet
- 'colour' is a remainder modulo three in a crystal (the centre of the colour group has the same three classes); no statement about quarks -> ColourFlip.lean, ColourStack.lean "What is not here"
Changed after an independent check: the words sort the 240 shortest, not every point; the reason for the flip (the mirror grid) is shown, not asserted.
- eight rings of thirty, and one step of a thirtieth of a turn takes the 240 to themselves -> .lake/ym_gap/YMGap/PetrieRings.lean:366 eight_rings, :422 root_orbit; checked in `prepare`
27 December: Hamming's code is called back as the stencil of Part II (p2_code).

## V.6 Cutting the circle (`sec/p5_circle.py`)

**The idea.** Cutting the circle. One function of one complex number holds both roads of the film: the chain of a prime's steps, 1 + x + x^2 + ... Out along the real line (a zoom) every arrow points the same way, so it only grows: the even state, light. Round the circle (a turn) the same chain curls, and it closes exactly at the points of a cut of the circle: every other state inside the edge, matter. The viewer should leave having SEEN why: the height of the landscape is how far the chain gets, and a chain of equal turns closes when the turns add up to whole circles. Cut into thirty, the same function holds E eight's eight angles, and its fifth powers' shadows are the golden ratio and its mirror: that split is the fold of the next chapter.

**Voice.** But watch one point. It has moved one place along its ring, and thirty steps bring it home. They all do that, on all eight rings. And this is only one flat shadow. Eight dimensions have room for four. The same step turns the first by one notch in thirty, and the others by seven, by eleven, by thirteen. Why those? Go round a circle of thirty in strides of seven, and you touch every point before you're home. In strides of five, you miss most of them. The strides that miss nothing are these four, forwards and backwards. That's eight. And the step is made of whole numbers, so if it has one of them, it has them all. Eight directions, and they're full. Sort the points of a cut circle by how many steps each one needs to come home. The halfway point needs two. The triangle's other corners need three, the pentagon's five. And eight need all thirty. These families are called cyclotomic, from the Greek for cutting a circle, and every cut is made of them. Now go back to a prime, and stack up its steps: every lattice five steps down, all at once. What a state picks up is a chain of arrows, each one the last, multiplied by the same number. Let that number be positive and real, a zoom, and the arrows line up. The chain can only grow. Put it on the circle, a turn, and the chain curls. Six arrows, each a sixth of a turn: it closes on itself, and the sum is nothing. So try every number in the plane, and let the height be how far the chain gets. It's one landscape, and two roads cross on it. Take the straight one, out along the real line to the right. Every arrow points the same way, so it climbs, and it never touches the ground. The primes stand along this road. It's the state that every step leaves alone: light. Go back to the crossing, and turn. The ring road falls. It touches the ground wherever the chain closes, at every point of the cut but home, and nowhere else. Every other state, as long as it stays inside the edge, lives here. Call that matter. And that corner, from one road to the other, is the Wick rotation, inside one function. With thirty arrows, there are twenty-nine wells. The eight that need all thirty are E eight's angles. Now take six of its steps at once, and one notch becomes a fifth of a turn. Add its shadow to its mirror's, and you get one over the golden ratio. Four of the eight land there. The other four land on two fifths, and give minus the golden ratio. Eight angles, in two fours: one golden, and one its mirror. So E eight has a crease. Fold it.

**What rests on what.**

- one step takes each of the 240 points to the next on its ring, thirty steps bring every one home, eight rings of thirty, no shorter way home
  -> .lake/ym_gap/YMGap/PetrieRings.lean: ring_step, cox_pow_thirty, eight_rings, ring_period, root_orbit (the element there is an isometry of E8 with characteristic
  polynomial Phi_30; the drawing uses the product of eight simple reflections, whose polynomial is Phi_30 by Vendor/Nov01/E8Arithmetic.lean: coxE8_charpoly_vendored)
- the picture of the rings in the plane -> computed here from the 240 roots (p4_join.e8_roots); PetrieRings.lean, "What this settles and what it does not": the picture itself is not
  proved, only the rings
- four flat planes, turned by 1, 7, 11 and 13 notches of thirty (and each backwards: eight angles) -> E8Arithmetic.lean: coxE8_eigenvalue_iff_vendored, e8Exponents_eq_units_vendored;
  the planes drawn are the real and imaginary parts of the eigenvectors, computed
- strides that visit all thirty points are those prime to thirty -> classical (a unit mod 30); the same eight: e8Exponents_eq_units_vendored
- the step is a matrix of whole numbers, so with one of the eight angles it has all eight, and eight directions are then full -> coxE8_charpoly_vendored (the thirtieth cyclotomic polynomial
  is irreducible over the fractions, of degree eight)
- every cut of the circle is the union of the families, one for each divisor -> Mathlib Polynomial.prod_cyclotomic_eq_X_pow_sub_one; used through BoostCyclotomic.lean: prod_eval
- "stack up its steps": Hecke's operator at the prime's k-th power, all lattices of index p^k at once, not the step repeated k times (BoostRotation.lean: heckePow); drawn at the prime two for k = 5,
  1, 3, 7, 15, 31, 63 lattices, computed. What a state picks up is, up to one overall factor (none for the even
  state, one of size sqrt(q)^k for a state on the circle), a chain of k + 1 terms, each the last times one number ->
  Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean: heckePow_vacuum, heckePow_rotation;
  Vendor/Whole/Dec25/BoostCyclotomic/BoostCyclotomic.lean: cChar_geom (the number is x = e^(2z), the ratio of the two roots: the prime itself for the even state)
- positive real number (the road to the right of the crossing, x > 1 in the Lean): the chain only grows, and is never zero -> boostChar_rapidity_cyclotomic, boost_factor_pos, boostChar_ne_zero
  (at x = -1 six arrows do cancel: that well lies on the grey real line, on the left)
- on the circle: zero exactly when the turn is a cut of the circle whose number divides the number of arrows, home left out -> su2Char_cyclotomic, su2Char_eq_zero_iff
- one function, a product of the cyclotomic pieces -> cChar_cyclotomic
- every other state is on the circle only as long as it is inside the edge (a theorem for curves, open for the notes of the billiard) -> angle_of_ramanujan
- "light" and "matter" are the project's names for the even state and for the others inside the edge -> BoostRotation.lean module text (vacuum_eq, angle_of_ramanujan), README "One rapidity"
- a stack of thirty has 29 zeros; the eight that need all thirty are the eight angles of E8 -> cChar_cyclotomic at k = 29 with coxE8_charpoly_vendored
- six steps are a fifth of a turn; a fifth's shadow and its mirror's add to 1/phi, two fifths' to -phi -> PetrieRings.lean: two_cos_fifth, exponent_split, gold_golden;
  E8Arithmetic.lean: golden_of_cyclotomic_five_vendored
- the eight angles fall into two fours, 1, 11, 19, 29 and 7, 13, 17, 23 -> exponent_split, exponent_classes, eigen_split
- height is log(1 + |sum|), so that the climb fits on the page -> drawing choice, said on screen
Changed 27 December (script edit): a breath after "they're full" and after the Wick rotation.

## V.7 Folding E eight into gold (`sec/p5_fold.py`)

**The idea.** Folding E eight into gold: why the golden ratio lives in E eight, and what that is good for. A pentagon of lattice points adds up to itself, smaller by the golden ratio; a lattice cannot shrink for ever, so in the four directions that were folded away the same sum must grow. Two shadows, one lattice: that is the recipe for order with no period. The viewer should come away knowing why gold must have a mirror image, how a line through a plain grid makes a pattern that no slide carries onto itself and that is alike at every scale, and that Penrose's tiles are this, with a pentagon deciding which points are kept.

**Voice.** Along the crease, four directions are golden, and four are their mirror image. Fold the mirror four underneath, and keep only the gold. Not one of the two hundred and forty points is lost, and no two fall together. They land on the hundred and twenty corners of a solid in four dimensions, twice: once large, and once smaller by the golden ratio. Why golden? Take one pentagon of the rose. In a lattice, the sum of two points is a point. So add the two neighbours of this corner. The sum lies on the corner's own ray, shorter by the golden ratio. It's a corner of the smaller solid. Do it again, and again. The points would crowd in on the centre, and no lattice allows that. So in the four directions we folded away, something must be growing. It is. Over there, the same five points make a star, and the same sum comes out longer, and backwards. For each of the two hundred and forty, square its two shadows, and they add up to the same. Between the two shadows, nothing is lost. That is a recipe for order without a period. In small: a plain grid, and a line at the golden slope. Keep the points beside it, and let them drop onto it. Long steps and short ones, and you can never slide the pattern onto itself: that would take a point of the grid on the line, and after the first there is none. Now stretch the grid along the line, and squeeze it across. At one moment, it's the same grid again. And every long step has become two long and a short, every short step one of each. Roll the grid up, and the line winds round a doughnut forever. Einstein's equations have a black hole in six dimensions whose horizon turns just so, at two rates in golden proportion: never the same twice, and alike at every golden scale of time. One dimension up, the same rule makes Penrose's tiles. Every thick one splits into two thick and a thin, every thin one into one of each. A patch that, slid over and over, made the whole pattern, would need whole numbers of both in golden proportion, and there are none. Walk along the edges, and you only ever take the five steps of a pentagon, forward or back: five of our points. So every corner here is the golden shadow of a point of E eight. And the mirror shadows, thousands of them? They fill four pentagons, and never leave. And the tiles themselves are made of pieces of a pentagon.

**What rests on what.**

- E8's eight directions split in two fours, one golden and one its mirror image -> the chapter before; `Vendor/Nov01/E8Fold.lean golden_split`
- the fold is Moxness's 8 x 8 matrix -> `Vendor/Whole/Nov18/H4Fold/H4Fold.lean foldMat` (`fold_matrix` here, entry by entry); its first four rows at the golden ratio are the
  golden four, at the mirror image (-1/golden ratio) the mirror four -> `fold_real_conj`; the two are at right angles -> computed
- the picture opens in the plane where E8's turn of order thirty goes round by one step; that plane lies in the golden four, so the rose IS the fold seen from one side
  -> computed (the 240 places agree with p4_join's rose to 1e-15); opening the crease is an actual turn of eight-dimensional space toward the mirror four
- no point lost, none on top of another -> `fold_injOn`, `Dec24/PlaneJoins/CascadeCounts.lean fold_keeps_roots`; they land on two copies of 120 points, sizes in the golden
  ratio -> `fold_image`; the 720 edges drawn on each join nearest neighbours; the turn is a rigid turn of four-dimensional space -> computed
- a pentagon of the rose: E8's turn taken six steps at a time, 48 of them -> `E8Fold.lean c6_roots_orbits`; the two neighbours of a corner add up to the corner divided by
  the golden ratio in the golden shadow, and to minus the golden ratio times it in the mirror -> `goldE8_eq`, `goldE8_golden`; the sums of beat 3 are lattice points, not roots
- a lattice has no points as close together as you like -> classical (its shortest vectors have norm 2 here)
- the same five points, in the same order, are a pentagon in one shadow and a star in the other -> computed (Gram matrices)
- the first sum is itself a root, a corner of the smaller solid -> `fold_image` with the sizes; computed for the root drawn
- the squares of the two shadows' lengths add up to the same, 2, for every root -> `H4Fold.lean norm_eq_twisted_trace`; the lengths in the bar are those in four dimensions, and
  the screen says so; "nothing is lost" is said of the two shadows together
- cut and project: grid points in a strip about a line of golden slope, dropped on the line, make long and short steps -> classical; computed (`grid`; the strip has one of its
  two edges, so that every step is a column or a row)
- no slide carries the pattern onto itself, because it would be a grid point on the line (every finite stretch of the pattern does come back) -> the irrationality is `Dec25/PenroseTiles/PenroseTiles.lean five_sq`, the line that never closes is
  `Dec25/HoleQuasicrystal/HoleQuasicrystal.lean never_closes`; the ringed near misses are Fibonacci's (`golden_almost_period`)
- the stretch by the golden ratio squared along the line, with the inverse squeeze across, carries the grid to itself, by the matrix (2 1; 1 1) -> `inflate_eq_sq`,
  `golden_inflation`; in E8 the same step is a boost of the two shadows -> `CascadeCounts.lean fold_step_boost`; a long step becomes two long and a short, a short one of each
  -> computed on every step in sight
- rolled up, the line winds round a doughnut and never closes, coming near every point -> `never_closes`, `fills`; there is a Myers-Perry black hole in six dimensions whose
  horizon turns at two rates in the golden ratio, the same at every golden scale -> `golden_hole`, `golden_every_scale`: a solution of Einstein's equations, and the voice says so;
  the hole with its two rings is schematic, and marked so
- Penrose's tiles: a thick one becomes two thick and a thin, a thin one one of each -> `PenroseTiles.lean inflate` (the counts); the tiles drawn are inflated by the actual rule
  on half tiles -> classical (Penrose, Robinson); whole numbers kept in proportion are both nought -> `no_periodic`, which is about the counts in one period; that a tiling made by
  sliding one patch would need such numbers is classical (every finite patch does come back, without a period); the counts on screen are counted from the tiles drawn
- every corner is a whole-number sum of five steps z^j; the five steps are five roots of E8, a pentagon -> computed: walking along the 5206 edges closes, and the sums taken with
  the five roots are points of E8; the five roots add up to nothing and make one root lattice A4 inside E8, so all 2,665 corners come from that one A4 -> classical; Gram
  determinant 5, computed
- the mirror shadows of the corners fill four pentagons and never leave them -> de Bruijn 1981, classical; computed for the 2665 corners of the patch (the largest reach is
  0.997 of the pentagon); which pentagon is the sum of the five numbers, de Bruijn's index (`Dec26/TwinNode/Shadows.lean`)
- the tiles are made of pieces of a pentagon: two diagonals cut it in three, half a thick tile at each side and half a thin one, larger by the golden ratio, in the middle
  -> classical; the angles are those of the triangles drawn
- the four-dimensional quasicrystal cut from E8 the same way is Elser and Sloane's (1987) -> classical, not said

## V.8 The icosians (`sec/p5_icosian.py`)

**The idea.** The icosians. The hundred and twenty points the fold landed on are turns of one solid, and turns can be multiplied. One that is home in five on one side, one that is home in three on the other, and a change of sign are, on the rose, a fifth, a third and a half of a turn: once round and one thirtieth over. That thirtieth is E eight's step; it is also what bends twelve pentagons into a ball, and the ball's three special families of points are tied by Klein's equation, whose sharp point smooths into eight bubbles in E eight's pattern. The viewer should leave having SEEN 1/2 + 1/3 + 1/5 = 1 + 1/30 do three jobs.

**Voice.** Twelve of those pentagons, three at every corner, close up into a solid. It tells us what the hundred and twenty points were. Which turns leave it looking the same? About a face, by fifths. About a corner, by thirds. About an edge, by halves. Count doing nothing, and that's sixty. Plant a point for each, out along its axis, farther the bigger the turn. A spin can tell the short way round from the long way back, so they count twice: a hundred and twenty icosians. Turns multiply, and never leave the list. A fifth about a face, then a third about its corner, the same way round, is a half about an edge. Now multiply the rose by a well-chosen icosian that's home in five on one side, by one that's home in three on the other, and change its sign. In this shadow, that's a fifth of a turn, a third, and a half: once round, and a thirtieth over. One notch: the rose was a multiplication all along. That thirtieth also closes the solid. Cut the ball along its mirrors. Each little triangle has corners of a half, a third and a fifth of a half-turn. On a flat page they'd make exactly one. These run a thirtieth over, and that bends the faces round. Put a point on the ball, with a copy for each of the sixty turns, and slide it. At the middle of an edge they meet in twos, at the corners in threes, at the middle of a face in fives. All the way it's one equation with one number changing, so the three are tied. Klein found how: a square, a cube and a fifth power that cancel. That's the equation of a sharp point: what's left of four dimensions when places that agree up to the icosians count as one. Take every place at one small distance from the point, and you have Poincaré's sphere, the room with twelve walls. Smooth the point, and out come eight bubbles, touching in E eight's pattern. The icosians are written in the golden ratio, and that comes from a circle cut in five. Cut each piece in five again, and again, and you climb a tower, with more numbers on every floor. Higher up, a prime can split. Seven does: make an angle seven times bigger, again and again, and it's home too soon. The prime two never does. Doubling its angle, it meets every new point before it comes home. That's proved, for every floor. So take a network of curves from part three, and step at two. A pattern fades there, because its hand is on a circle. Carry that hand up. Two never splits, so it's one hand to a floor, and on every floor it stays on its circle. What falls short of light down here falls short all the way up. Back to the ground. One face, five corners. How many ways are there to cut it into triangles?

**What rests on what.**

- twelve pentagons, three at a corner, close into a solid -> computed here (the net is folded about its edges by the solid's own angle)
- its turns: by fifths about 6 axes, thirds about 10, halves about 15, with none sixty -> classical; as unit icosians up to sign: Vendor/Whole/Dec18/TurokCmHartnollMp/IcosianCorners.lean: census
  (orders 1, 2, 3, 5 modulo +-1 on 2, 30, 40, 48 of the 120), orders_235
- the 120 as points: distance from the centre = the angle of the turn, up to one full turn -> a map of the round three-dimensional sphere (schematic only in that distances across are stretched);
  the full turn itself is the whole outer shell, drawn as the dotted rim. Layers 1, 12, 20, 12, 30, 12, 20, 12, 1 -> Vendor/Whole/Nov18/H4Fold/H4Fold.lean: units_re_count
- the two ways of making a turn are told apart by a spin -> classical (the double cover); q and -q are two of the 120: Vendor/Oct31/IcosianGroup.lean
- they are the points the fold landed on -> H4Fold.lean: fold_image, fold_injOn
- any two multiply to a third on the list -> IcosianGroup.lean: Uset_mul_closed_vendored; a fifth, then a third in the same sense, is a half -> computed here from the matrices
- multiply by an icosian of order five on the left, one of order three on the right, change the sign: that is E8's step -> .lake/ym_gap/YMGap/PetrieRings.lean: fold_cox, aU_order, bU_order;
  (as quaternions a^5 = 1 and b^3 = 1: the solid itself is turned by two fifths and by two thirds, as drawn); the left factor alone is six steps, the right one ten, the sign fifteen: fold_cox_six, fold_cox_ten, cox_pow_fifteen; 6 + 10 + 15 = 31 = 30 + 1: cox_pow_thirty.
  "Well chosen": the icosian of order five with 2 Re a = 1/phi gives one notch here, its square would give seven (computed). The turns of the rose are
  measured on the drawn points (checked in `step_powers`)
- 1/2 + 1/3 + 1/5 is one and a thirtieth -> Theorems/Thm_RH_TriangleFamily_icosahedral_euler.lean: icosahedral_euler; corners of the little triangles: 90, 60, 36 degrees; the excess bends the ball -> classical
- the sixty copies of a point meet in twos on 30 points (the middles of the edges, not all along them), threes on 20, fives on 12; each family is one equation with one number changing -> classical (Klein); computed here from Klein's polynomials
- a square, a cube and a fifth power that cancel -> Vendor/Whole/Dec26/GrassmannCluster/Milnor.lean: klein_relation (T^2 + H^3 = 1728 f^5, proved); that f, H, T are unchanged by all the turns is Klein's
  theorem, only the order-five case is in the tree: klein_order_five
- that is the equation of the sharp point left when four dimensions are folded up by the icosians; round it is Poincare's sphere -> classical (Klein, Du Val, Brieskorn), Milnor.lean says so
- smooth it: eight bubbles in E8's pattern -> the pattern (Milnor lattice, by Sebastiani and Thom's formula) is E8 and is the icosians' own lattice: milnor_E8, milnor_icosian; that the smoothing is
  that bouquet of spheres is classical (Milnor, Brieskorn). The drawing of the bubbles is schematic, and says so
- a tower with more numbers on every floor: floor n is the real part of the cut into 5^(n+1) -> Vendor/Whole/Nov21/IcosianTower/IcosianTower.lean: layer; that it has 2 * 5^n
  dimensions (2, 10, 50: the new shadows drawn on each floor) is classical, not in the file. The icosians stay positive on every floor: icosian_definite
- "higher up, a prime can split; seven does": seven is whole on the ground (7, taken again and again, meets all four new points of 5) and falls into five on the next floor (it is home after four of
  the twenty new points of 25: five loops, all drawn) -> computed in `sevens`, and by Sage's factorisation; that loops are pieces is cyclotomic reciprocity, classical
- two, doubling its angle, meets every new point of the floor before it is home, for every floor -> IcosianTower.lean: two_order, two_inert (this walk is what is proved); "never splits" is its classical
  reading by the same reciprocity, as the file says. The floors drawn above the third have no points: they stand for "every"
- the network: the 26 supersingular curves in characteristic 313 at the places p3_gap gave them, now with the steps at two -> computed in `prepare` (Sage, BrandtModule(313)). The pattern is a true one, its
  number the golden ratio (an eigenvalue of that matrix, computed); each step multiplies it by phi / 3
- a pattern fades because its hand is on a circle: off the even state the step at two is at most 2 sqrt 2 < 3, at every odd prime -> Vendor/Whole/Dec23/FltInputs/EveryLevel.lean: ramanujan_every_level
- carried up, the hand is on its circle on every floor -> Vendor/Whole/Dec25/IcosianEveryLevel/IcosianEveryLevel.lean: tower_every_level; the angle is taken 2, 10, 50 times: IcosianTower.lean: dk_cos,
  towerRung_zero, towerRung_succ. The hands are drawn at exactly these angles. "One hand to a floor" because there is one piece of two there: classical, as above. There are NO networks on the upper floors in
  the file ("What is not here"), and neither the voice nor the picture has any: what goes up is the pattern's number, not the pattern
- it falls short of light on every floor: light's number carried up the same way is N + 1 with N = 2^(2 * 5^n), the pattern's is at most 2 sqrt N (tower_every_level), and N + 1 - 2 sqrt N = (sqrt N - 1)^2 > 0.
  Light's larger root is drawn on each floor's own scale, 2, 32 and 2^25 circles out: only the first fits on the page
Changed after the check of 26 December: the places where the copies meet, the bead's place on the line, the scope of the tower. Changed 27 December (script edit): beats 8 and 9, the tower, are new; pauses after beats
4, 7, 8 and 9; "a flat page" for "a flat floor", since a floor is now a storey of the tower.

## V.9 Building up through the amplituhedron (`sec/p5_amplitude.py`)

**The idea.** Building up through the amplituhedron: how to add all the ways particles can scatter without adding them. A sum over the cuts of a shape does not depend on the cut, because every inner wall is counted twice with opposite signs. The viewer should come away having seen it happen: the light of a triangle runs to plus infinity on one side of a wall, its neighbour's to minus infinity at the same rate, and when they are added the wall goes out; only the outline still burns. Before that, a smaller case of the same thing (Penrose's lenses at the corners turn every ray upside down whichever way the pentagon is cut); after it, what the shape becomes for more particles, and what one of its walls is in space and time.

**Voice.** Five. And physics wants every one of them. Send a particle in through each side: every triangle is a place where three lines meet, so every cut is a way for the five to scatter, and in the simplest theory, the rule is to add them all. So look for something that doesn't care how we cut. Penrose compared gravity with lenses. Put one at each corner. One triangle there, and it gathers light; two, it does nothing; three, it spreads it. Once round, every ray comes back upside down. Cut it another way: it still does. Five equal lenses can do it too: let their focal length be the golden ratio squared, the number Penrose's tiles multiply by. Now two rays at once. Their heights at the corners make five arrows, each further round than the last. That's what positive means here. And the five cuts are the whole-number points of that space, the positive Grassmannian, with neighbours spanning one square. Something else doesn't care. Give a triangle a glow of its own. At each side it burns without limit, and just beyond, it's negative. Put the next triangle beside it. At the wall between them, one runs to plus infinity and the other to minus infinity, at the same rate. Add them, and the wall goes out. Add the third, and only the outside burns. Now cut it any way you like: the glow stays the same. The inner walls were never part of the answer. Only the shape is. That is the idea of the amplituhedron, by Nima Arkani-Hamed and Jaroslav Trnka: one shape, its outer walls, and no diagrams to add. That its glow is how gluons scatter is their proposal. Proved here: the polygon, and that inside the shape, for any number of particles, no wall changes sign. And it builds up. The five cuts, one flip apart, close into a ring. Give each arrow three numbers instead of two, and the cuts become charts. Six arrows: fifty, in the pattern D four. Seven: eight hundred and thirty-three, E six. Eight: twenty-five thousand and eighty, E eight. At nine, it never closes. And what is a wall, out in space and time? Two neighbouring corners make an event, and each event is joined to the next by light. Take two that aren't neighbours. Inside the shape, no light ray joins them. On the wall, one does. So the answer blows up exactly where one ray of light joins two events. Penrose had wanted to start from that all along: rays first, points after.

**What rests on what.**

- a pentagon has five cuts into triangles; each is a branching of five particles, kept in order (the screen says so), one through each side, with three lines meeting in each
  triangle; in the simplest theory (Tr phi^3, tree level) the rule is to add the five -> classical; `Vendor/Whole/Dec25/PositiveGeometry/Amplituhedron.lean:583 Tri` (the
  triangulations), `PenroseLenses.lean` docstring; listed here (`fan`)
- Penrose compared gravity with lenses -> Penrose 1966, read in `Dec25/PenroseFocusing/Lens.lean` (docstring), whose `flight` and `lens` are the bench drawn
- a lens of power two less the number of triangles at each corner, one unit apart: every ray comes back upside down after one round, for every cut -> `PenroseLenses.lean
  tri_bench` (Conway and Coxeter's friezes, read as optics); the rays drawn are computed from the two matrices, for whole cuts; between two cuts the powers slide and the
  rays do not come back
- five equal lenses can do it: at the power 2 - golden ratio, whose focal length is the golden ratio squared, in units of the gap -> `golden_bench`, `golden_power`; Penrose's
  tiles multiply by that number at each inflation -> `inflate_focal`. One other power does it too, the golden ratio squared itself (focal length its inverse): the mirror image
  of the first under sqrt 5 -> -sqrt 5; computed, not said
- the heights of two rays at the corners are five arrows in order, every ordered pair spanning a positive area; neighbours span one unit -> `tri_minor_pos`, `Tri.dt_succ`;
  every whole-number point of the positive Grassmannian Gr(2, n) with unit neighbours is one cut -> `exists_unique_tri`; between two cuts the arrows drawn stay in order
  (checked: the smallest area on the way is 1)
- the light of a triangle is <abc>^2 / (<Yab><Ybc><Yca>) -> `Amplituhedron.lean triForm`; positive inside, without limit at the three sides, negative just beyond them
  -> computed on the whole picture
- on the wall between two triangles the two lights run to opposite infinities and their sum stays finite: the pole on the diagonal cancels -> `form_flip`; the curves are the
  two functions along the road drawn; "at the same rate": the residues are opposite, which is what `form_flip` cancels
- the sum over a cut is the same for every cut -> `Tri.form_eq`; what is drawn while the walls flip is summed over the cut that is drawn (the five sums agree to 1e-11)
- the amplituhedron, one shape with its walls and no diagrams to add, is Arkani-Hamed and Trnka's (arXiv:1312.2007); that its form is the scattering of gluons (planar N = 4
  Yang-Mills) is their proposal and is not in the project -> said so; `Amplituhedron.lean`, "Not here". That the pieces of the sum tile the m = 4 tree shape has since been
  proved by Even-Zohar, Lakrec and Tessler (arXiv 2112.02703), and by them with Parisi, Sherman-Bennett and Williams (arXiv 2310.17727): known, not in the project, not said
- proved: the polygon -> `Tri.form_eq`; inside the tree shape (without loops: the screen says so), for any number of particles and every k, m = 4, no wall bracket is negative,
  and in the interior each is positive ->
  `bracket_four_nonneg`, `bracket_four_cyclic_nonneg`, `bracket_four_pos`; also that every point of it is a plane of the right dimension (`finrank_of_mem`), not said
- the solid drawn is the case of six particles and k = 1: the hull of six points of the closed moment curve in four dimensions (positive data: its six ordered minors are 9),
  whose nine facets are exactly the nine pairs of neighbours (i i+1)(j j+1) -> classical (Gale), computed; the nine bars are the brackets of the point drawn
- the five cuts of the pentagon, joined by flips, form a ring -> computed; the charts are the clusters of the Grassmannian's coordinate ring, and for pairs they are the cuts ->
  `Dec26/GrassmannCluster/Friezes.lean fan_diagonals_one` (the first chart is a fan), Scott 2006
- three numbers an arrow: this is Gr(3, n), n arrows; the gluons of the beat before live on Gr(4, n), and the voice no longer calls the arrows particles (there six give 14
  charts, seven 833, and eight already never close: `gr48_elliptic_E7` with Scott's theorem; the first two counted by the same flipping)
- 50 charts for six arrows, 833 for seven, 25,080 for eight -> counted here by flipping until nothing new comes (`flips`), as Fomin and Zelevinsky's counts for D4,
  E6, E8; the patterns -> `Triality.lean gr36_star` (D4), `GrassmannE8.lean gr47_typeE6` (Gr(4, 7), the same as Gr(3, 7)), `gr38_typeE8`; at nine the flips never end ->
  `gr39_elliptic_E8` with Scott's theorem that Gr(3, 9) is of infinite type (classical); drawn: the first 30,000
- the clouds are the graphs of charts and flips, placed by the slowest modes of spreading along the flips -> computed (`settle`)
- two neighbouring corners (twistors) make an event, and neighbouring events share a ray of light -> Penrose, Hodges; `PenroseLightCone.lean tw`; the bracket of two pairs is
  the interval between the two events -> `bracket_eq_interval`; it vanishes exactly when one light ray joins them -> `bracket_eq_zero_iff`; for positive data it never does ->
  `positive_never_light` (real twistors, signature (2, 2): two times). The point inside the solid decides the picture: seen from it the six corners are six twistors, and its
  bracket with the wall is the bracket of four of them, so the interval between the two events drawn, d^2 - h^2, is that bracket times one constant, and is nought when the
  point is on the wall -> computed (`wall_value`; the projection checked to 1e-6). The six events themselves are an exact ring of light rays, but with one time and two
  directions of space: schematic, and the screen says so
- the answer blows up on these walls: that the poles of the planar tree amplitude lie on them is known (Hodges, arXiv 0905.1473; Arkani-Hamed and Trnka) and not in the
  project; proved here is only that such a wall is a light ray -> `bracket_eq_zero_iff`
- "Penrose had wanted to start from that": rays first, points after -> twistor theory, 1967, the next chapter
27 December: the triangle's "light" is called its glow, because light here is a ray.

## V.10 Light first (`sec/p5_twistor.py`)

**The idea.** Light first: Penrose's twistors, one function on the rays of light, and everything a spinning hole does read off it. The idea: a point of space is a sphere of rays, so a function on rays is, at every place, a function on a sphere. Where it is zero it picks rays; how steeply it leaves zero there is the complex distance from the hole; and one over it, summed along a loop that keeps the two picked rays apart, is one over that slope. The sum solves Dirac's equation because each ray's share belongs to the ray. The viewer should come away having seen the sum stay put while the loop bends, the slope go flat where the two rays meet (the ring), and the sum turn into electricity and gravity when the function is squared and cubed.

**Voice.** Rays first, then. Forget the two points, and keep the ray. What's a point now? The place where rays meet. One comes through from every direction, so a point is a whole sphere of rays. And two points are two spheres. They touch, in one ray, exactly when light can join the points. That's Roger Penrose's twistor space: light is there first, and space is read off it. Now put one function on it: a number for every ray. Keep only the rays where it's zero. A simple one picks one ray through every place. They wind round each other and never meet, and a round bundle of them stays round. The next simplest picks two. And for this one, they're two special families of light round a spinning black hole: one going in, one leaving. Stand somewhere, and look at your own sphere. Two marks: one in, one out. Without spin, they'd be opposite. Spin leans them together. And how steeply the function leaves zero at a mark gives your distance from the hole, as a complex number. At the ring, the marks meet. Now take one over the function. It shoots up at both marks. Walk a loop between them, and add it up. Bend the loop however you like: the sum stays put. It's one over that distance. Do that everywhere, and space fills with a field. A ray's share belongs to the ray, not to the place you see it from. Add that up round the loop, and it's Dirac's equation, for a particle with no mass. Square it before you add, and out comes the electric field of a spinning hole with a charge. Cube it: the hole's tide, the way its gravity stretches things. One function, and all of them are in it. And the spin? Turn time imaginary again, and the ring comes apart into two, one for each hand of the curvature, each closing on a centre of its own. The spin is how far each one has moved. A real electron has mass. Its equation still comes apart, into distance and angle, because that complex distance is one plus the other. But how strongly light holds an electron, none of this says. Up to a limit, any strength will do. So light came first, and places, particles and gravity were read off it. All the rays through one point make a cone: one direction of time, and the rest is space. In eight dimensions, the rest is seven.

**What rests on what.** (T = theorem of the tree; DT = Vendor/Whole/Dec26/DiracTwistor, PT = Vendor/Whole/Dec25/PenroseTwistor/KerrTwistor.lean)

- a point is the sphere of the rays through it; two points have a ray in common exactly when their interval is zero
  -> T Vendor/Whole/Dec25/PositiveGeometry/PenroseLightCone.lean share_ray_iff, bracket_eq_interval. Drawn: the gap between the two spheres is the
  interval of the two events beside them; that the space of rays is drawn as a plane with round spheres in it -> schematic drawing, said on screen
- a function of the ray, set to zero, gives rays that are straight and do not shear -> T PT:55 kerr_theorem (the easy half of Kerr's theorem; that the two
  derivatives are "straight" and "no shear" is Newman and Penrose's reading)
- a simple (linear) function picks one ray through every place: Robinson's congruence, its rays through one flat disc at one moment -> C (computed:
  Y = (i - z)/(x - i y)). Two of its rays never meet, since every event is on one only; a small round bundle stays round -> T PT:55 kerr_theorem, with the
  reading above; the yellow ring is computed from the rays themselves, seen across its middle ray (out of round by the ring's finite size only)
- the next simplest (this quadratic) picks two: the two special families of light of a spinning hole, one going in, one leaving -> T PT kerr_shear_free, quadric_roots;
  DT/RotorSpinor.lean kerr_rotor_rel (the outgoing one is the null vector of the tree's vacuum metric). Drawn with the mass switched off:
  straight lines on the hyperboloids of the spheroidal angle, all through the ring's disc
- without spin the two are opposite, with spin they lean together -> T DT/RotorSpinor.lean kerr_two_rotors, kerr_opposite_iff
- how steeply the function leaves zero at a mark is the distance from the hole as a complex number: with the rays taken as spinors its derivative there is
  2 (r - i a cos(theta)), and its size grows by |r - i a cos(theta)| for each radian on the sphere -> T PT quadric_roots, DT/KerrSpinor.lean:76 quadric_factor, complex_distance (a
  resting point mass seen from a complex place; kerr_dt_eq_re); the graph is the function's size once round the sphere through both marks, computed. The angle between the
  marks alone does not give it: without spin it is a half turn at every distance. Zero exactly on the ring, where the marks meet -> T PT distance_eq_zero_iff
- one over the function, summed round a loop that keeps the two marks apart, is one over that distance, whatever the loop -> T DT/KerrSpinor.lean:101 kerr_value.
  Drawn: the integral itself, partial sums and all, over the loop drawn (at forty random places and loops its end agreed with 1/(r - i a cos(theta)) to one part in five hundred)
- each ray's share is constant along the ray -> T DT/CarterTwistor.lean quadric_ray; summed, that is Dirac's equation without mass, for one hand ->
  T DT/DiracTwistor.lean:178 weyl_field, DT/KerrSpinor.lean:127 kerr_spinor (off the ring and the axis; for the first power the spinor depends on the axis
  chosen). Penrose 1969; new in the tree. The hands drawn over the slice are 1/(r - i a cos(theta)), its first component
- the square gives Coulomb's law from a complex place -> T DT/HoleFields.lean:231 hole_photon, DT/Maxwell.lean maxwell_iff. That its real part is the electric field of a
  spinning hole with a charge, the hole's pull left out -> C (Newman and others, 1965). Its source is the ring together with a disc of the opposite charge, so on the axis it is zero one
  spin above the middle and points the other way below that (recomputed); the lines drawn are that real part, some of them from the ring to the disc
- the cube gives the hole's curvature -> T DT/HoleFields.lean hole_graviton_is_weyl (the flat field of spin two is, up to a factor, Psi_2 of the curved metric);
  the ovals are small circles under the tide, the real part of the second derivatives of one over the distance (strength compressed for the eye)
- in imaginary time the curvature is two numbers, one for each hand, each with its own centre, at the heights minus the spin and plus the spin, so the spin is
  how far each has moved (they are two spins apart) -> T DT/TwoHands.lean:210 hand_values, kretschmann_kerrNUT (N = 0), DT/SelfDualKerr.lean:112 real_distance. The way between, one ring sliding up and one down a sphere: the place where the distance vanishes
  when the shift i a is turned to a real one -> DT/SelfDualKerr.lean:116 centre_moved, computed. In real time the two centres are at complex places
- Dirac's equation with rest mass, round the hole, comes apart into distance and angle, because mass times the complex distance is a function of the one plus a
  function of the other -> T DT/DiracSeparation.lean dirac_separation, twistor_eigen. The net drawn is the level lines of that distance's two parts
- none of this fixes the strength of light: with the charge alone there is a bound electron for every strength below a limit -> T DT/ChargedElectron.lean:214
  electron_bound, alpha_of_bound. The cloud is that state's density. (A hole with a horizon holds no electron: T horizon_none; the cloud is round a charge)
- all the rays through one event make its cone; signs: one of time, the rest space -> the definition
Not claimed: that a twistor space exists for the curved hole; the converse of Kerr's theorem; the value of the fine-structure constant.

## V.11 Glued from planes (`sec/p5_glue.py`)

**The idea.** Glued from planes: why a black hole in eight dimensions keeps turning up beside E eight. Both are built by one move: add a plane. Start with one plane of E eight, which has two rays of light at a prime, and one plane of the hole, which holds time and a line of space. Add a plane to E eight and every count of steps is multiplied by the prime, with a new first and a new last on the new plane's two rays; add a plane to the hole and it can turn in it. After four, fold the row of eight counts in the middle (Turok's swap): each plane's two rays are the two horizons of one hole, three of them zooms, and the plane we began with is the cold one that stands still. In the black hole the plane we began with is the one with time in it, and it does not turn. Three and three.

**Voice.** Seven directions of space. Give a black hole that much room, and it keeps turning up beside E eight. Why? Because both are glued. Take six arrows, three numbers each. In the Grassmannian, their diagram is a small square. Stitch two together with three links, and it's a diagram for eight arrows. Six moves rearrange it, and it's E eight's own. Inside E eight, two halves like that, at right angles, hold forty-eight of the points. The rest is glue, one piece from each half. It comes in three packets, eight by eight, and a third of a turn carries each to the next. E eight is also four flat planes, on the corners of a square. The rule: any two match, up to an even step, and all four add up to something even. Four E eights, by the same rule, make the next lattice. And so on, forever. Myers and Perry's black hole is put together from planes too. Start with time and one line of space. Add a plane to turn in: the ordinary spinning hole, four dimensions. Another: six. A third: eight. Now count the steps out of E eight at a prime, the same way. One plane has two rays of light: two steps. Add a plane: every count is multiplied by the prime, with a new one in front, and a new one behind. Again, and again. Four planes, eight counts. Now Turok's swap, large for small: fold the row. First meets last, and they're the two rays of one plane. Every pair multiplies to the same number. Halve them, and they're the two horizons of a spinning hole, and the swap trades them. Three pairs are zooms: one ray stretched, the other squeezed. The last is the plane we began with. Measured by the cube, it's one horizon, at one half, perfectly cold. It doesn't move. So one plane stands still, and every plane you add brings one that moves. The hole grows in step: one plane stands still, and every plane you add brings one that turns. In eight dimensions, both have three. Thirty-two dimensions, sixteen planes, all but one moving. The count is proved, and the pairing, and that these holes solve Einstein's equations. A map from one to the other is not. Now the quark: a likeness, not a theorem. Look at one of those planes three times a turn, and you find it in three places. The strong force counts in the same thirds: the colours of three quarks can cancel, in exactly one way. Those of two never can. And the plane that never turns is the one with time in it. Seven directions of space against one of time. Everything so far hangs on that one minus sign.

**What rests on what.**

- in eight dimensions seven directions are space: one line and three planes -> Nov17/YmGapNewer/PlaquetteCell.lean:114 spatial_split
- a diagram for six arrows with three numbers each (the columns of a point of Gr(3, 6)) is a square with a diagonal; two of them and a seam of three links are a diagram for eight
  -> Dec26/GrassmannCluster/Seam.lean:36 left_half, :37 right_half, :42 seam (the rectangle seeds of Gr(3, 6) and Gr(3, 8)). The triples in the nodes are Scott's rectangle
  coordinates (classical), the left square on the arrows 1 to 6, the right one on 1, 2, 5, 6, 7, 8
- six moves (mutations at the nodes 0, 1, 6, 7, 2, 3) turn it into the E8 diagram -> Dec26/GrassmannCluster/GrassmannE8.lean:110 gr38_typeE8. The arrows are the seven exchange
  matrices, computed here by `mutate` (13, 11, 11, 11, 9, 8, 7 arrows) and ending in the tree 4-0-6-3-7, 7-1, 7-2-5 (checked in `moves`)
- "two halves like that, at right angles, hold forty-eight": each square's form is D4's (Seam.lean:66 halves_D4); in the E8 lattice D4 + D4 at right angles is the kernel of the glue
  map (:97 glueClass_eq_zero_iff) and holds 48 of the 240 roots, each glue class 64 (:162 glue_root_counts). The two squares of the diagram are themselves not at right
  angles, so the voice says "inside E eight, two halves like that"
- every other point is one piece from each half, eight by eight in each packet -> computed in `prepare` (each packet is all 64 sums of 8 pieces and 8 pieces, each of half a root's
  squared length); classical
- a third of a turn carries each packet to the next -> Seam.lean:121 glueClass_tri, :85 glueTurn_cycle, with the isometry `tri` of order three (Dec20/LisiTriality/Triality.lean:181).
  The view is a true shadow of the 240 points in three dimensions in which `tri` IS the turn by 120 degrees about the upright axis (checked to 1e-9); the packets are moved apart along that
  turn, which is said on screen
- E8 is four planes on the corners of a square, any two alike up to an even step, all four adding up to something even; four E8 by the same rule are the next lattice; and so on
  -> Dec24/InversionPath/FourCorners.lean:63 four, :369 cA_plane, :513 gluedN_four_KF, :695 four_e8_lattice, :206 Rung.next, :821 e8_tower_min. The red arrows fail the sum, the green ones pass both
  (checked in `prepare`); the same arrows at every corner are a vector of every later lattice (differences 0, sum 4e)
- the hole: time and one line of space, then one plane of spin at a time, two dimensions each -> Dec25/WeakCoupling/GluedHole.lean:109 glue_plane; Dec24/PlaneJoins/CascadeSpins.lean:171
  spin_vertex_myersPerry (dimension 2 + 2n). Myers and Perry, 1986. The pages are a schematic drawing; in eight dimensions the planes are at right angles
- the steps out of E8 at a prime p number 1 + p + p^2 + p^3 + p^3 + p^4 + p^5 + p^6 -> Dec24/WittEight/Nbr8.lean:165 nbr8 (every prime), Definitions/Def_U64_GluedGenus.lean:318 e8Neighbours; at the prime two they are 135, one dot each
- add a plane: every count times p, a new first and a new last -> Dec24/PrimeLayer/LayerLadder.lean:211 photon_step, :262 e8_from_d4; Dec13/ShtukaRungs/ShtukaFamily.lean:65 W_succ (one more plane
  in the sum that counts them). One plane 1, 1; two 1, p, p, p^2; three 1, p, p^2, p^2, p^3, p^4; four the row above
- the working step, drawn at the prime five: a step whose last ray is an old plane's may also take any multiple of the new plane's blue ray, five of them, so each count opens into five
  and closes up as p times itself -> classical, the same computation; the sum over one more plane is ShtukaFamily.lean:65 W_succ. The five places are the ray's five points on the tile
  modulo five: (0, 0), (1, -2), (-1, 2), (2, 1), (-2, -1), which is why the drawn ray wraps round
- each plane has two rays of light at the prime, and the counts are the steps sorted by the last ray they use -> classical (Schubert cells of a split quadric), computed: at five the planes are E8's own
  four tiles, whose arrows of squared length zero modulo five fill the two rays y = 2x and y = -2x, the two turned grids of Part III; the sorted counts are 1, 5, 25, 125, 125, 625, 3125, 15625, in all
  19656, which a separate direct count confirms (`checks`). Not a theorem of the tree
- the fold pairs the eight counts, each pair multiplies to p^6 -> Dec18/TurokCmHartnollMp/GlobalHoles.lean:51 pairing_dual, :55 pairing_product; that the two of a pair belong to one plane -> the same computation
- half of each pair are the two horizons of a hole, all four with one spin -> :74 pair_horizons, :84 spin_eq; three have two horizons (:88 pair_sub_extremal), the last one double horizon at p^3/2
  (:97 centre_extremal), one half when measured by p^3 (CascadeSpins.lean:106 boosts_that_move); that is cold: Vendor/Dec12/MyersPerry.lean:133 extremal_cold_and_photon_centre
- the fold is Turok's swap of large for small, and it trades the two horizons -> Dec24/InversionPath/HoleJoin.lean:65 kerr_inversion, :92 turok_swap_is_inversion
- each of the three is a zoom: one ray times p^j, the other divided by p^j, j = 3, 2, 1, and the last is j = 0 -> CascadeSpins.lean:94 photonCount_boosts, :106 boosts_that_move. The stretch is drawn
  smaller than it is, in the right proportion, and the screen says so
- one stands still and three move; one does not turn and three turn; at thirty-two, fifteen and fifteen -> CascadeSpins.lean:137 spin_vertex_planes, :144 spin_vertex_boosts; LadderHoles.lean:73, :83
- these holes solve Einstein's equations of empty space -> Dec24/GravityLaw/MyersPerryVacuum/Vacuum.lean:250 mpMetric_isVacuum (every number of planes, every spin)
- a map from one to the other -> not proved, and said so (CascadeSpins.lean:58: "Not here: a map from the vacuum hole to the neighbour step"). Nothing on screen passes between them
- one plane looked at three times a turn is found in three places -> Dec25/AbcStacking/TimeCrystal.lean:111 spin_stacks, :93 abc_period; they are the three classes of the centre of the colour group: nothing, a
  quark, an antiquark (0, 1/3, 2/3) -> Dec25/AbcStacking/ColourStack.lean:133 time_crystal_colour, Dec23/CubeGlue/Colour.lean:335 colours, :337 nality_colours. Three quarks cancel in exactly one way, two never
  -> Colour.lean:366 baryon, :356 no_diquark. The likeness of hole and quark is said to be one

## V.12 One minus sign (`sec/p5_positive.py`)

**The idea.** One minus sign: the light cone, the table of overlaps, Weil's form, and the last turn of time. The idea: a form with exactly one minus has a rule (whatever is square to an arrow that counts minus counts plus), and that one rule is the light cone, Hodge's theorem on a curve times itself, and the Riemann hypothesis for the waves that the primes weigh. One picture carries it all the way: the cone y^2 = (1 + c) x^2 + (1 - c) z^2 with its floor. While both numbers are positive it stands; when one goes negative a second direction counts minus, and the cone falls over. The viewer should come away knowing why "never a second minus" is what holds the roots on their circle, what is proved about it and what is open. Then the minus is turned into a plus, and the cone closes into the sky on which the last chapter opens.

**Voice.** One minus sign. A step through space counts plus, a step through time counts minus, and light is where they cancel. What can one minus do? It brings a rule. Take any arrow inside the cone, and the floor that's square to it. Tip the arrow, and the floor tips to meet it, but it can never get in. One arrow counts minus, its whole floor counts plus. You can see that without the cone. Take any arrows, and write down every pair's overlap: the Gram table again, and its index. Add as many arrows as you like. At most one bar ever hangs down, never a second. And on the floor every squared length is a fair chance, as Born's rule needs. André Weil's curves obey it. Multiply a curve by itself, and count how curves on that surface cross. The one odd direction is the rows and columns together. Drop two curves onto its floor, a step at one prime and standing still, and the shape of that floor is our quadratic. The floor can never change sign, so the two roots can't leave the circle. For the primes themselves, the arrows are waves. Their table weighs how they overlap, slid by the logarithm of every prime, and of its powers. One wave hangs down: the one whose tones are zeta itself. The Riemann hypothesis says it's the only one. A zero off the line would be a ghost: a second bar drops, and the cone falls over. Every prime has a finite table of its own, and there it's proved: never more than one. For all the waves at once it's Riemann's hypothesis, and that's proved too. For the billiard's notes, ask that the chances add up to something finite, for every spin there is, and you've asked for exactly Ramanujan's bound. That one's still open. Now turn time one last time. The minus becomes a plus, the cone closes, and every direction is alike. A sky.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here)

- steps in space count plus, in time minus, light nothing; what is square to an arrow inside the cone lies outside it -> C (reversed Cauchy-Schwarz); T
  Vendor/Whole/Dec24/PlaneJoins/TriangleStar.lean:1191 walls_hodge for the lattice E8 + plane. Drawn exactly: arrow and floor are orthogonal for x^2 + z^2 - y^2
- the table of overlaps of any arrows there has at most one negative eigenvalue -> C (Sylvester). The table and bars are computed from the arrows drawn
- squared lengths as chances (Born's rule) must be positive -> C (quantum mechanics); on the floor they are, by the rule above
- Hodge's index theorem on a curve times itself: rows and columns together count plus, everything square to them minus (the picture has the signs turned round, and says so); hence Weil's bound -> C (Hodge; Weil);
  T Vendor/Nov02/CastelnuovoSeveri.lean:38 castelnuovo_severi, :56 weil_bound, from that rule as a hypothesis. The step and standing still are not on the floor themselves; what is
  left when their rows and columns are taken out is, and there, for a curve of genus one, m steps and n times standing still make 2 (q m^2 + a m n + n^2) with the sign turned (recomputed from the crossing numbers): positive exactly when a^2 < 4 q,
  the quadratic of Part III with its roots on the circle. Drawn for q = 5, a = -2 (y^2 = x^3 - x), then with a pushed to the edge and past it.
  The square with its two crossing lines -> schematic drawing
- Weil's form on waves: H0(g, h) = the part of infinity minus sum over n = p^k of log p / sqrt n times the overlap of g with h slid by log n; the kernel Phi of xi has
  H0(Phi, Phi) = -1/2 and H0(Phi, g) = - (the even state's share of g) -> T Vendor/Whole/Nov21/HodgeKernel/HodgeKernel.lean:332 H0_kernel_self, poleMoment_eq_neg_H0,
  weilForm_eq_H0. The part at infinity is in the table and not in the voice
- the Riemann hypothesis says that every wave square to the even state counts plus, so there is no second minus -> T Vendor/Nov01/WeilHodge.lean rh_iff_weilHodgeIndex
  (Weil), HodgeKernel.lean:344 hodgeIndex_iff_stability, :370; and it is proved -> RH.riemann_hypothesis
- the waves, their overlaps, table and bars -> N: Phi and five smooth waves on |w| < log(6)/2, H0 recomputed from the definition; H0(Phi, Phi) = -0.500000, the five count
  1.198, 1.115, 0.755, 0.458, 0.046. The bars are drawn with their sizes compressed
- "a zero off the line would be a ghost, a second minus": the converse of the same theorem; the falling cone is the exact picture of one floor number going from plus to minus
- a finite table for every prime, with one minus and no second: the supersingular curves at the prime p, their steps at another prime q, and the form 4q |u|^2 - |T u|^2 -> T
  Vendor/Whole/Dec23/FltInputs/EveryLevel.lean:21 ramanujan_every_level (Ramanujan's bound there, no hypothesis left open) with
  Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralSeat.lean:203 ghost_is_photon (minus on the even state, not minus on anything square to it). Theorems/Thm_RH_PencilGaps_pencilGram_card_negEigen_le_one.lean
  and Thm_RH_KreinLanger_kernel_card_negEigen_le_one.lean say it for any vectors, but take that bound as a field of their tower. Drawn: the tables at p = 23, 47, 71 for steps at two,
  computed with Sage: -1 once, all others between 1.7 and 8
- for the billiard's notes: a finite sum of chances for every spin (every symmetric power) is the same as Ramanujan's bound -> T Vendor/Whole/Dec26/RootInputs/BornIsRamanujan.lean rp_iff_symPowBorn, and
  Dec25/ColeyProblems/RamanujanBianchi.lean SymPowBorn (the squares |A(n)|^2, weighed by n to a power beyond one, add up): an equivalence, no progress on it; the bound itself is open.
  Drawn at the prime two: the floor of spin k/2 has the k + 1 numbers r^(k - 2j) at the angles (k - 2j) theta, and a finite sum keeps them inside the circle of radius root 2; theta from the
  first odd note's computed value -1.0683 at two; the size r = 1.12 off the circle is made up ("suppose"). The note's own is on the circle, as far as computed
- the last turn: x^2 + z^2 + s y^2 = w^2 with s from -1 to 1 -> computed; that time turned imaginary changes the sign -> C (Wick)
Changed 27 December (the film read as one script): the ladder of cones is cut with its picture; the last two beats, the tree and the stars, are now the chapter
p5_tree; this one ends on the sky at rest; "a storey of spin" is "every spin there is", in the voice and on the labels; the rule of beat 1 and the one bar of beat 2
have a pause after them, and beat 2 is split for it.

## V.13 One tree (`sec/p5_tree.py`)

**The idea.** One tree: the end of the film. The question of the first part (six famous questions in one autumn: a coincidence?) is answered in one picture, the tree of the opening, climbed down from the tips. The stars of the sky fall into place as the lights at the tips. Down four branches come four changes, weighed on one beam; below them is one step, and the step is the sky, zooming and turning either side of a mirror; four things the viewer has met land on that mirror, one yellow line; two branches are still open or claimed; one has already borne fruit; then the camera draws back, as at the beginning, and the trunk lights from the root up. The viewer should come away knowing what is theorem, what is likeness, what nobody has written, and why it was worth asking.

**Voice.** We began with a tree, and an autumn when six famous questions seemed to give way together. Was that a coincidence? Climb down the branches. The zeros, the sums, the powers, the ranks: in each of those proofs, something is changed at a few primes, and weighed against infinity. And the primes never win more than infinity pays. Make that change at a single prime, and it's a step. And a step moves like the sky. The state we called light, it zooms. Every other state inside the edge, it turns. And between the two stands a mirror, at one half. That mirror kept coming back. The zeros can't leave it. A cold hole's horizons meet on it. A universe that stands still sits on it, and a quantum one has its notes pinned to it. The strong force has a step of its own, one tick of time, and whether its gap survives is still open. And water, if the claim stands, zooms and turns at once, all the way in. The tree has already borne something. An idea from the claimed proof about water, average first, went into the strong force's simplest cousin, and the range where its gap is proved more than tripled. So, is it one thing? Much of it is theorem. Some of it is a likeness, and we've said so each time. One proof for all of it, nobody has written. And why the primes should move like starlight, nobody knows. When life exploded, half a billion years ago, it looked like a dozen separate beginnings. It was one tree. This one may have a trunk too.

**What rests on what.** (T = theorem of the tree, C = classical, N = computed here, S = schematic; each is a chapter's claim, and that chapter's docstring has the sources in full)

- six questions, one autumn -> p1_burst (dates there), p1_question. "Seemed to give way": the claim about fluids is claimed, and the voice keeps it so. Poincare's light
  is on the tree and is not one of the six
- the endings for zeros, sums, powers and ranks: a change at a few primes, weighed at every prime and at infinity, and the primes cannot win more than infinity pays
  -> p2_endings, beat 1: big picture 3.3, `total_drop_le` (Vendor/Whole/Dec12/OpenaiErh), `frey_szpiro_legs` (Dec14/AbsoluteShtuka), `flagMod_degChange` (Dec24/SpectralShtuka),
  `quotMod_degChange_eq_sum` (Dec20/BsdRank); for the zeros written at integers only (said there). The little pictures are the clips of p2_endings; the blocks on the beam -> S
- a change at one prime is a step; drawn: the square lattice, its sublattice at five and the lattice turned -> p3_object; T Vendor/Whole/Dec14/GaussianShtuka
- a step moves like the sky: on the state no step changes (light, p3_gap) it is a zoom, on a state inside the edge a turn -> T Vendor/Whole/Dec25/PenroseSky/Sky.lean vacuum_sky,
  ramanujan_iff_sky_turns, boost_sky. "Inside the edge" is a condition: for the billiard's notes it is open (p4_angles)
- the mirror at one half: the two exponents add to one, so the edge between zoom and turn is the exponent one half -> p3_quadratic (T Vendor/Whole/Nov16/LightCone.lean), p3_one
- the zeros are on it -> T RH.riemann_hypothesis. Drawn: the first ten zeros at their heights
- a cold hole's two horizons are both at one half -> T Vendor/Whole/Dec22/HartnollAdelic/HalfColdRung.lean:40 half_cold_rung_iff, :66 half_is_cold_rung (p4_flip): the size is chosen so that the two
  distances add to one, and then the inner one is at one half on every rung of p4_flip's ladder. Drawn by the distance alone
- a universe of radiation, curvature and dark energy that stands still has its pair of turning points together at one half -> T Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean:146 turok_cold_iff,
  Dec18/TurokCmHartnollMp/HartnollTurok.lean:187 einstein_static_bottom (p4_table; again the unit of size makes the pair add to one)
- a quantum universe, near its Bang and at one point of space, is a wave on the billiard table, and every note's pair is on the line -> T Dec21/BilliardBound/WaveDoor.lean:108 wave_on_half_line (p4_table).
  Drawn: the lowest note, Hejhal's numbers, from p4_table's data
- the strong force has a step of its own, one tick of time, and its gap is open where the twists are held tight -> p3_gap beats 5 and 9; LIVE_PROOF.md, Yang-Mills link 5. It is NOT said to be on the mirror
- water: the claimed collapse repeats smaller and turned -> claimed (Alpoege and Buckmaster, 20 November 2026), p1_fluids, p2_fluids; T for the symmetry alone, Dec25/HiggsTorus/HiggsTorus.lean TurnedPeriod.
  Drawn from its symmetry only
- average first: taken from the claimed proof about water into the gap of SU(2) on the lattice, from beta = 1/8 to 2/5, 3.2 times as far -> T Dec25/PatchGap/SlabSU2.lean:391 uniformGap_two_fifths against
  Dec25/SpectralWeight/SmallBoxTwo.lean:16; the credit: Dec25/PatchGap/PatchCriterion.lean, docstring; README. SU(2) is "the strong force's simplest cousin"; lattice, strong coupling, not the continuum
- "much of it is theorem", "a likeness", "one proof for all of it, nobody has written" -> p3_one beat 5; big picture 3.3 ("No single theorem has them all as instances"); README claim 6
- all animals share an ancestor -> C; the tree and its creatures are the drawing of p1_burst -> S. "May have a trunk": a claim, left as one
Written 27 December: new chapter; the tree of p3_one (taken out there) and the last two beats of p5_positive come here.

