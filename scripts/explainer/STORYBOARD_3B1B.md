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
"you missed the poinclair in the intro what the hell".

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

**Refined** (all three parts). Every section was watched against its words: no picture stands still for more than about two seconds, labels are readable on a phone, each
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

---

# Part I · What fell

## I.1 A Cambrian explosion (`sec/p1_burst.py`)

**The idea.** The Cambrian explosion, in life and in mathematics: one ribbon of time, read twice. The viewer comes away with a shape: a very long quiet line and then a burst, first for life, then, on the same ribbon with the years changed, for seven famous questions, one of them answered a generation ago. The film opens on the burst itself, runs the ribbon back to the single cells, and comes forward to the burst again. Then one zoom into the last sliver of the same ribbon, from a billion years to two centuries, and another, from two centuries to eight weeks; both are drawn to scale, from the dates.

**Voice.** Half a billion years ago, life on Earth did something strange. For about three billion years before that, it had stayed small and simple: single cells, dividing. Then, in what was geologically an instant, most of the body plans we still see today appeared together. It's called the Cambrian explosion. Mathematics has just had one. Here are some of its most famous questions, each a line from the year it was asked. They sat open for decades. The oldest of them, about the prime numbers, waited more than a century and a half. Only one of them had ever fallen. In nineteen oh four, Henri Poincaré asked: if a closed space of three dimensions lets every loop be pulled shut, must it be a sphere? Almost a century later, Grigori Perelman proved it must, with a flow that rounds space off. Keep that flow in mind. It comes back. Now look closely at the end of the line, at this autumn. In about eight weeks, one after another, the rest gave way. Nearly all of them came with a proof written out in full, so that a computer could check every single step. The claim about fluids is still being checked by experts. In this series, we'll take them all at face value. What do they say? How were they proved? And why do they seem to be talking to each other?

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
- Navier–Stokes blowup, Alpöge and Buckmaster, 20 November 2026 -> claimed, unreviewed
- abc: Alpöge and collaborators 7 December, OpenAI 12 December 2026 -> intake/raw/plans_2026-12-14/abc_port/NOTES.md; en.wikipedia.org/wiki/Abc_conjecture
- Beal, OpenAI, 14 December 2026 -> intake/raw/plans_2026-12-14/beal_port/NOTES.md
- the rank part of Birch and Swinnerton-Dyer, OpenAI, 19 December 2026 -> CLAUDE.md; thenextweb.com/news/openai-birch-swinnerton-dyer-rank-conjecture-proof
- the animals and the branching are drawings, not a phylogeny -> schematic drawing

**Changed from the last cut.** Fermat's last theorem no longer falls this year (it fell in 1994); each question is a line from the year it was asked to the day it fell, to scale; the claimed one is drawn as claimed; the burst is shown by a true zoom from two centuries to eight weeks. Poincaré (26 December, Tom: "you missed the poinclair in the intro"): his line, 1904 to 2003, his question and Perelman's flow, and his place in the middle of the ring. Refined 26 December: opens on the burst; Fermat's line is gone (nobody said what it was, and it was older than "the oldest of them").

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

**Voice.** Multiply two numbers, and their primes simply join up. Add the same two numbers, and every one of those primes is gone. Something new appears, with no trace of what went in. You get to choose two of the numbers. Make each one a single prime, repeated as often as you like. But then the third is decided for you, and it comes out as strangers. So can two perfect powers, cubes or higher, ever add up to another one? They can, by a cheap trick. Take any sum, and multiply every term by the same number, picked so that each of them fills up to a perfect power. But the trick leaves a fingerprint. The prime you multiplied by now sits in all three. Beal's conjecture says there is no other way. Whenever powers above the square add up to another, all three share a prime. If the three exponents are equal, you can divide that shared prime straight back out, again and again, until nothing is shared. And that is forbidden, so there are no solutions at all: Fermat's last theorem. The abc conjecture measures the same scrambling for every sum whose numbers share no prime. Take each prime involved just once, multiply those together, and compare with the sum. Here is every such sum up to ten thousand. Nearly all of them fall far below the line where the two are equal. The few above it are freaks, built mostly from repeated primes. abc says they stay rare. Tilt the line up by any amount, however small, and only finitely many are ever left above it. All of that is now proved. And there's another way to see an equation. Divide through by the right-hand side, and every solution becomes a point on a curve.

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
- the cloud: all 15,198,742 coprime sums a < b, 3 <= c <= 10^4; the points above the line: all 1,268 with c < 10^6 -> computed in `prepare`
- the record triple 2 + 3^10 * 109 = 23^5 (Reyssat) -> classical; its place in the picture is computed
- x^3 + y^3 = 1 has only the two rational points (1, 0) and (0, 1) -> classical (Fermat at 3, Mathlib `fermatLastTheoremThree`)

**Changed from the last cut.** "the sum can't be much bigger than the product of those primes" is replaced by abc's own form (tilt the line by any amount, finitely many above); the random 16,579-point sample is replaced by every sum up to ten thousand; the list of three Beal identities is replaced by the trick that makes them and by the exhaustive scan. Refined 26 December: timed on the words; opens on the last picture of the section before; the example of abc is drawn large and becomes the first point of the plane; Fermat's towers fall when the voice says there are none.

## I.4 Points on a curve (`sec/p1_bsd.py`)

**The idea.** Points on a curve: chord and tangent, then the original experiment of Birch and Swinnerton-Dyer. The idea: solutions in fractions are a global thing, hard to exhaust. Reduce them modulo a prime and each one leaves a shadow on a small grid, where counting is easy. A curve with more independent points looks crowded at prime after prime, so the product of (points over prime) climbs, and its slope on Birch and Swinnerton-Dyer's own axes is the rank. The viewer should leave with: a fact about the whole curve can be read one prime at a time, and the flatness of one function at its centre is the same number. The four curves are the ones of smallest conductor with rank 0, 1, 2, 3, all of the shape y^2 + y = a cubic: 11a3 (x^3 - x^2), 37a1 (x^3 - x), 389a1 (x^3 + x^2 - 2x), 5077a1 (x^3 - 7x + 6).

**Voice.** Here's another equation, and its curve. Of all the points on it, how many have fractions for coordinates? Start with two that do. The line through them meets the curve a third time. Flip that point over, and go again. Two fractions leave the third no choice, so every new point is a fraction too. The points keep coming, but they take more and more digits to write. The digits grow like the square of the step. On some curves you run dry after a handful. On others, apart from a handful like that, one starting point builds everything, or you need two, or three, or more. That number is the rank. In the nineteen sixties, Birch and Swinnerton-Dyer tried something easier. Wrap the numbers around a clock with a prime number of hours. Every fraction point leaves a shadow on the clock. So a curve with many of them should look crowded, at one prime after another. Divide each count by its prime, and multiply as you go. Four curves, and four slopes. Each slope is about the rank. One function gathers all of those counts, and at its centre the rank is how flat it lies. Rank zero misses the axis. One crosses it. Two touches and turns back. Three flattens as it passes through. That these two numbers always agree is the part of the conjecture that's now proved, and checked by machine. They also predicted how steep that first bend is, and that part is still open in general. So a fact about the whole curve can be read one place at a time. Physics does the same.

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
- the size of the first nonzero coefficient is predicted by the full formula, whose proof is open in general -> not claimed by the source (paper, section 1)

**Changed from the last cut.** the counting experiment is now the centre of the section (it was missing); the L-function is shown as the same number read as flatness, on the completed function so the mirror is visible; "that is now proved" now says which part. Refined 26 December: the chord rule runs again and again, in exact fractions, through four beats; the camera goes into the centre to show flatness; starts on the last curve of the section before and ends on the first grid of the next.

## I.5 Yang–Mills: a grid of twists (`sec/p1_yangmills.py`)

**The idea.** Yang–Mills: a grid of twists. Carry an arrow round a small square; the turn it comes back with is the field inside, and only that loop twist is real. In Yang–Mills theory the arrow turns in space, where order matters, so the field makes more field. Tile four dimensions with such squares, make them finer, and one measured thing (the pull between two charges) lands on one curve. The viewer should leave knowing what the field is, why a limit is the question, and what the limit does up close and far away.

**Voice.** Physics reads the world one small place at a time too. Take a square, and carry an arrow around its edge. Each side has a rule for how far to turn it. Come home, and the arrow may not match the one you left with. That leftover twist is the field inside the square. Nobody can say which way is up at a corner. So turn the corners however you like. Every rule changes, and the leftover twist doesn't. Only the loop is real. Now give opposite sides the same rule. For light, the arrow turns in a flat circle, turns simply add, and two routes to the same corner agree. In Yang–Mills theory it turns in three dimensions, in a space of its own, where order matters. There the routes disagree, so the field stirs up more field. Now tile space and time with such squares. This is a computer simulation: one slice of a jittering field in four dimensions. Cut the squares finer and each one is calmer, because every big twist is the small ones multiplied together. The question is whether the physics settles as the grid gets finer. So measure something: how hard two charges pull on each other. Coarse grid, finer, finer still. The points land on one curve. Measured against light's, the pull goes slack up close. Far apart it never lets go, because the lines of the field bunch into a tube, where light's lines spread out and fade. For fifty years that rested on physicists' calculations and on simulation. The new proof builds the limit itself, with a coupling that fades up close. The tube, and whether its ripples have mass, are still open. And a twist measured around a loop is also how you'd catch a whirlpool.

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
- the limit exists, with a coupling that fades up close (a statement about the coupling, not about the force points drawn) -> OpenAI's submission: `YangMills.jointExistence`, `WilsonRegularity.running`
  (intake/raw/yangmills_ym; dag/YM_MAP.md 3.1), all compact simple groups; its docs/checks.md: no mass gap, no confinement asserted
- up close the pull itself grows; only its ratio to light's law falls, and that ratio is what is drawn and spoken -> the same simulation
- pure SU(2), no quarks (with quarks the tube can snap), said on screen -> the program below
- the tube and the mass gap are open in the continuum -> open (README "What is open", 1); the tube's outline here is a schematic drawing

**Changed from the last cut.** the painted field and the invented "one measured quantity" (0.98, 0.84, 0.795, 0.783) are gone; the field and the curve are now simulated. "Weaker at short distances" is shown on the simulated theory next to light, not as a textbook curve alone. Refined 26 December: timed on the words; labels that only repeated the voice are gone; what is proved is shown on a grid that keeps being cut finer, apart from the simulated points, and what is open is written on the tube it is about.

## I.6 A whirl that pulls itself tight (`sec/p1_fluids.py`)

**The idea.** A whirl that pulls itself tight. Why a fluid might blow up: pull a tube of spinning water and it thins and spins faster; press the flow flat and there is nothing to pull; in space whirls pull on each other, so the spin can raise the rate at which it grows, and then infinitely many doublings can fit before one fixed moment. The viewer should leave knowing the loop, and why it can end in finite time.

**Voice.** Water swirls too. Leave it alone, with nobody stirring. Could it ever whip itself into an infinitely fast whirl, in a finite time? Take a tube of spinning water, and pull on its ends. The water inside has to go somewhere, so the tube gets thinner. And like a skater pulling in their arms, it spins faster. Now take a flow that is flat, like a soap film. There is no length to pull on. Each drop keeps the spin it started with, and the flow only carries it around. In open space, whirls pull on each other. Each one winds the other up and stretches it. A stretched whirl is thinner and spins faster, so close beside it the pull is harder. That is a loop: the faster it spins, the faster the spin grows. Ordinary growth doubles at a steady pace. It gets huge, but at any moment it is still finite. When the rate climbs along with the spin, each doubling can take half as long as the one before. Then all of them, infinitely many, fit in before one fixed moment. Friction fights back. The thinner the whirl, the faster it smears out, and under a steady pull from outside, the two call a truce. Levent Alpöge and Tristan Buckmaster claim that a perfectly smooth flow, left alone, can win that fight. Theirs collapses in repeats: the same picture again, smaller, every arm moved on to its neighbour's place, in less and less time. Others are still checking. Remember that loop. Light runs into it too. But first, look at all six, side by side.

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
- A smooth flow with nobody stirring can collapse in finite time (not a small calm one: small smooth flows are known never to blow up, classical) -> claimed, unreviewed (Alpoege and Buckmaster, 20 November 2026; the numerical
  certificate it rests on is not public); the tree states Fefferman's problem without proof (Vendor/Whole/Dec25/ColeyProblems/Statements.lean:72,
  NavierStokesA) and proves nothing about solutions of Navier-Stokes
- It repeats itself, smaller and turned: nineteen spiral arms, two wave patterns turning against each other by one arm spacing in each period of
  logarithmic time, lengths like the root of the time left -> their claim as read by Newton, Gibbon, Sreenivasan, arXiv:2612.09131, section 11;
  the symmetry is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean
- The picture of the arms -> illustration: a made-up field with exactly that symmetry, not their profile; that each repeat takes half the time of
  the one before is the drawing's choice (theirs shrinks by a fixed factor, not given here)

**Changed from the last cut.** the old picture was a flat swirl tightening, which is the one case where the spin cannot grow. Now the tube is in space, the flat case is shown to be the calm one, the finite time comes from the halving steps of the stairs, and the claimed collapse is drawn as what it is said to be, a picture that repeats inside itself; no engineered force (that is OpenAI's September result, a different construction). Refined 26 December: opens looking down the whirl of the section before and swings round to the tube; a magnifier on the last moment shows that the halving steps never run out; the claimed collapse now runs to the end of its sentence; ends as the sixth small picture of the next section.

## I.7 The question (`sec/p1_question.py`)

**The idea.** The question: is there one mechanism underneath? Six live pictures from the sections before, and what they share. The viewer comes away with one observation that the rest of the video is about: each of these questions is about a whole thing (all the primes, every solution, a whole field, a whole flow), and each is measured one place at a time. So what matters is what the places owe each other. The six pictures shrink to rows of places; one place is pushed; the row turns into a beam on a pivot, which is where Part II starts.

**Voice.** So here they are: the primes, sums of powers, points on curves, the strong force, and water. Six questions from corners of mathematics that hardly ever speak to each other, and six answers within a few weeks, one of them still being checked. Is that a coincidence? Look at how each one is asked. The primes come in one at a time. A sum of powers is taken apart prime by prime. A curve's points are counted at each prime in turn. The force is built up from one little square at a time, and a flow is followed parcel by parcel. What we want to know is always about the whole thing. What we can measure is always one place at a time. So the real question is what the places owe each other. If something changes at one of them, what has to give at the others? That turns out to be what the proofs are about. Let's open them.

**What rests on what.**

- the zeros of zeta, the staircase and the prime sums are built one prime at a time (the Euler product, the explicit formula) -> classical
- abc and Beal are statements about the primes dividing each term -> classical
- the L-function of a curve is a product over primes of local counts -> classical; `order_curveL_eq_finrank` for the rank
- Yang–Mills on a lattice is a product of one weight per little square -> classical (Wilson)
- a flow follows each parcel of fluid along its path -> classical
- that the places of a number must balance is the product formula -> classical, shown in `p2_balance`
- the rows of places are a drawing of the idea, not data -> schematic drawing

**Changed from the last cut.** the ring of six icons with threads and a question mark asserted a link and showed nothing; now the six moving pictures themselves come back, and the shared shape is drawn out of them. Refined 26 December: timed on the words; six places to a row, large enough to read on a phone; the row being spoken of is the one that is lit; starts on the six frames the section before ends on.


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

**Voice.** How can a ruler say anything about prime numbers? First you need something made of numbers that also has a shape. Take a table. Its two sides are its legs. Choose a row on one leg, a column on the other, and read off the entry. This table says one only when the two letters match. So pin its legs to two distant points. The table has become a wire: a demand that two far-off places agree. Join two wires, and add up over every letter the middle could hold. Only one lets both ends agree, so the middle drops out, and you have one longer wire. Now our code. Its big table of signs looks tangled, but it is one small tile at each point. Every bit is handled where it stands. So the code is free, however far apart the points are. What does cost something is agreement at a distance. Here are two thick wires, joining opposite corners of a square. They have to cross. Could you fake that with wires along the sides? Slice the square. The crossing sends everything through, whichever way you cut. But give each corner no more strands than the crossing had, and it must share them out, so what one cut gains, the other loses. Add up many fakes and you can repair the damage. But as the wires thicken, the number you need explodes. These proofs grow out of that theorem. If a few fakes add up to a thing, no fair price charges it more than the dearest of them. And whenever a few won't do, some fair price does charge it more. So some fair price charges more for the crossing than for any of its fakes. On a tree, the diagonals would share the trunk with two of the sides, and cost no more. So the trunk has to open into a sheet, and out comes a price whose distances are those of the flat plane.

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

**Changed from the last cut.** "at the prime two it costs one small notch per bit" was wrong (the price can only DROP there, by at most one bit per point, `price_walsh_two_adic`); that line is gone. The node-and-legs diagram is replaced by a table that turns into a wire; the code is shown as the product of its tiles, and free; the crossing and its cuts are new. Refined: the sentence about fair prices is split in two steps; beads run along the strands to show what a cut lets through; the count of fakes keeps growing to the end; every timing hangs on a word.

## II.4 What agreement costs (`sec/p2_price.py`)

**The idea.** What agreement costs, and the mirror that proves Riemann. In the flat price a cluster that must agree costs its average reach, the rubber band around it, so a point inside the band is free. The proof's trick is to make such a point expensive. Hold a long list at points above a line, shuffle it, let only points below the line know the shuffle, and show the shuffled list at a point inside the band. For the price that point lies on a second sheet of the plane, glued to the first only where the shuffle is known. The price is at least what it is with the sheets swung fully open, and then the second sheet's upper half is the mirror image of the first: the free point is on the far side, and the band must stretch. Every entry pays that toll, and pays it again for each digit it is read to, so the price per entry has no limit; an excess of primes, which a zero off the line would cause, puts a ceiling on it. The viewer should leave having SEEN why the cost has no limit, and what a counterexample would cap.

**Voice.** So in the flat price, a wire costs its length. A cluster that must agree costs its average reach, on the same scale. Turn a straight edge all the way round it: how far out it stands is the reach, and the edges wrap it like a rubber band. A point inside costs nothing more. Now the trick that proves Riemann. Hold a long list of numbers at points above a line. Shuffle it, and tell only the points below the line how. Then show the shuffled list at one more point, inside the band. It looks free. But without the shuffle, nothing above can use that list. So for the price, the new point sits on a second sheet, joined to the first only where the shuffle is known. And the true price is at least what you would pay with the second sheet swung fully open. Its upper half now lies flat, as a mirror image, and the point that looked free is on the far side. The band has to stretch. That stretch is a toll on every entry of the list. Now give each entry more digits. Every new digit pays the toll again, and the price per entry climbs past any limit. The primes say otherwise. A whole number divisible by more than its size can only be zero. With the right price, tensors obey the same rule, with cheap in place of zero. Normally, the primes in a stretch just balance the size of one entry. A zero off the line would, again and again, crowd a few more into a stretch. The beam tips, and the price per entry gets a ceiling. A ceiling from the primes, no limit in the plane. Both can't hold. So there is no such zero. An endless supply of bad abc triples, bad by a fixed margin, breaks the same way. Far enough out, they'd let you hide a marked copy in a pile for a fixed fee. But three corners must agree on where it sits once it's found, and the plane's charge for that grows with the pile, past the fee and the cost of looking. One price, under Riemann, under abc, under questions about e and pi. And a second proof arrives at the same charge.

**What rests on what.** (ERH/ = Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/, Tr/ = .../NumberTheory/Transcendence/, ABC/ = .../NumberTheory/ABC/)

- a cluster sharing one letter costs its width: the mean reach, up to a fixed factor half the length of the band -> `Flat.width`
  (Tr/Tensor/Flat/Defs.lean), `val_shared` (ERH/Price/Sum.lean:113), `width_eq_angular` (ERH/Angular/Width.lean), `width_eq_w844658`
  (Vendor/Whole/Dec25/PictureJoins/PlaneWidth.lean:163), Cauchy's formula (classical). A point inside the band adds nothing -> classical
- the set-up: the list b on the holdings K1, the shuffle on the controls S, the shuffled list shown at (-1, 1) -> `baseView`, `permuted`,
  `MirrorBound` (ERH/Reflection/Mirror/Spec.lean); S lies in the closed lower half-plane and has two points of the axis on either side of
  the holdings -> `MirrorData` (Mirror/Data.lean). The holdings drawn satisfy its conditions (upper half-plane, `zero_cone`)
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
- their saving lets one marked copy hide among m copies for a fixed fee -> `MarkedBound`, `markingCost` (ABC/Cost/
  MarkedSpec.lean), through `Menu`; the plane charges for its position, known at three corners A, M, T, their width times log m -> `focus`,
  `Activation` (ABC/Cost/FocusSpec.lean), `Final.mismatch` (FinalNumbers.lean); together `price_jump`, `no_transport` (ABC/Cost/Main.lean). The
  heights of the two bars are schematic; the triple shown, 2 + 3^10 * 109 = 23^5, is real
- Riemann and abc call on one existence theorem for the price -> `Price.Height.exists_price`, `HeightPrice.exists_price`, both through
  `heightObstruction` (ERH/Price/TensorHeight.lean:47); the flat prices were set up for e and pi -> comment in Tr/Tensor/Flat/Defs.lean. The proofs
  about e and pi are not on disk, only their statements and this shared price
Left out: the fan of angular sectors that splits a value (ERH/Reflection/Fan), the pulse that makes the shuffle out of multiplications
(ERH/Resonance), the cone of directions that is read (ERH/Comparison/Aperture.lean). The proof runs over every number field and a class of primes, not only
over the rationals.

**Changed from the last cut.** "the price balances at every place" is an inequality (`ColdPrice.ProductFormulaAt`), and "Riemann, abc and transcendence are one call" now shows what the call is for: the mirror and the ceiling are new, the list of three laws has moved to the next section. Refined: "reach" is explained while the edge turns; the copies of the list and of the shuffle are seen going to their points; the marked copy's place is said the way it is drawn (three corners must agree on it); every timing hangs on a word.

## II.5 The same charge, found twice (`sec/p2_alpoge.py`)

**The idea.** The same charge from the other side: half the rubber band is the average reach, and shadows show why. Alpöge's proof starts from the same crossing, and what it charges a cluster comes out as half the length of the band around it. The reach one way plus the reach the other way is the cluster's shadow; the band throws the same shadow, and its pieces cover that shadow twice, front and back. Every straight piece throws the same wave of shadow as the light turns, scaled by its length. Slide the waves into step and they stack to the band itself, laid out straight and halved. The viewer should leave knowing WHY the two pictures give one number (Cauchy's formula), what has and has not been joined between the two proofs, and where Alpöge's goes next.

**Voice.** There is a second proof, by Levent Alpöge, an anonymous collaborator and Claude. It begins at the same crossing. And what it charges for a cluster comes out as half the length of the rubber band. Why should that be the average reach? Think of shadows. The reach one way, plus the reach the other way, is the cluster's shadow. And the band throws exactly the same one. Now take the band apart into its straight pieces. As the light turns, each piece's shadow swells and shrinks in the same rhythm. Only its length and its starting moment are its own. Over a whole turn, the starting moment can't matter. So slide the waves into step. They stack up to the band itself, laid out straight and cut in half. Two pictures, one number. That picture is a classical theorem. What the project has checked by machine is that both proofs charge the same average reach. And any price of OpenAI's flat kind, on tables of fractions, obeys Alpöge's rules. Stretch the plane, and the cost stretches. Let go of a point, and it can only fall. The way back is still unwritten. From there Alpöge's proof goes its own way, to a lattice measured at every prime and at infinity. What it gives up at all the primes together is never more than its ordinary size. So, two proofs that share a crossing, and charge a cluster the same. The next one, which also goes back to Alpöge, has no price at all. It weighs the lattices themselves.

**What rests on what.**

- the second proof is by Levent Alpöge, an anonymous collaborator and Claude -> ATTRIBUTION.md; the GRH proof of the next section is a rewriting of
  Alpöge's Lean proof -> Ports/GrhCompact/NOTICE
- it starts from the crossing that no small sum of side networks can imitate -> `w423685 : w026558` (Ports/AlpogeZeros/AlpogeZeros/P/
  M91195.lean:9, M32970.lean:28); every one of its target theorems reaches it -> dag/plans/2026-12-25_big_picture.md section 2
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

**Changed from the last cut.** 4.7690 against 4.7688 was integration error, both are 4.7688; the "same number" is now explained by a classical theorem, and not claimed as checked; "two proofs running on the same engine" is replaced by what is proved (same starting crossing, same width, one-way map between the prices). Refined: the cluster of the last section turns into the crossing and back; the long beat about what is checked is two beats, each with its own motion.

## II.6 GRH: a volume pinned from both sides (`sec/p2_grh.py`)

**The idea.** The generalised Riemann hypothesis: a surplus of one kind of prime, multiplied by the square root of links and turned into a lattice too small to exist. The viewer should come away with the mechanism: whole numbers hold a volume up and dividing out primes pushes it down; at each link of the proof's chain the numbers grow like a factorial (every prime once) and the primes of one kind divide back out twice over; so the race between the two kinds is what is left, once per link, and a zero off the line would press the volume's ceiling through its floor. The proof, last step first (N = `Ports/GrhCompact/New`): 1. A zero rho right of the line is a pole of the transform of R(e^v), R = the weighted count of the non-split primes in one class less its expected value; so R(x) > x^(beta - 1) for arbitrarily large x, for every beta in (1/2, Re rho) -> N/Endgame/PrimeError.lean `primeError`, `isPolar_primeError`; Lib/Analytic/Landau/PolarLandau.lean `IsPolar.landau`; N/Endgame/OneSidedCriterion.lean `entireL_ne_zero_of_primeError_le`. 2. R enters m times. In each of the m theta lifts of the definite chain the values are jets (Taylor coefficients) of theta functions of order about a: at infinity their square is of size a! (`Data.jetSize`), and at every prime p that does not split it is divisible by p to about 2a/p (N/Curve/LiveSum.lean `localAsk`, `gain`; N/Curve/JetDivisibility.lean); log a! has every prime power once, the depth has the non-split ones twice, and the difference is the main amount less R -> N/Columns/LocalStatement.lean `weylNormSq_Bmu_le`, `exists_indexDvd_Bmu_divisible`; gains add along the chain, N/Columns/ChainValuation.lean `gaugeLe_chain`; `Data.remainder_eq`. 3. Ceiling: divided by those primes, nearly a basis of the rows (forms on an indefinite unitary group) is integral with small index at every prime and of covolume at most exp(n (h - m R + small)) at infinity -> N/Endgame/ShortAndEnough.lean `short_forms`, `enough_forms`, `heightPerRow_le`; N/Endgame/LongForms.lean `exists_family_covolumeSq_le`; the link between the two chains is N/Seesaw/SeesawTheorem.lean `Data.seesaw`. 4. Floor: the volume z(theta) of the other chain is a product of m single-lift volumes; with a twist theta chosen for each prime, 1 is written as (z(theta)/z(1))^2 times (z(1)^2/z(theta)^2), of heights at most 2 (V + 2 delta + small) and 2 D (small - h) -> N/Rows/RowVolume.lean `volume_iota_eq_prod_liftVolume`, N/Rows/LiftVolumeHeight.lean `heightLe_liftVolume_ratio`, N/Heights/OneDeterminant.lean `one_determinant`, N/Endgame/LongForms.lean `integral_forms_long`. 5. The number 1 has height >= 0 (product formula: its sizes at infinity and at all the primes cannot add up to less than nothing), so h <= h - m R + small, that is m R <= small with m >= sqrt(x), against 1 -> N/Heights/Heights.lean `HeightLe.nonneg`, `log_product_formula`; N/Main.lean `star_inequality`, `eventually_primeError_le_rpow`, `New.grh`.

**Voice.** Take the square grid. Some primes are the squared length of an arrow in it. The others never are. Do the two kinds stay level? That race has zeros of its own. Put a pair off their line, and the primes no arrow reaches run up a surplus, again and again, far beyond the square root. The proof turns that surplus into something impossible. On a grid of whole numbers, two arrows that don't line up always span at least one tile. If a prime divides every entry, divide it out: the patch shrinks, and stays on the grid. So primes push a volume down, and whole numbers hold it up. The proof does this in a vast number of dimensions, and reaches one lattice by two roads: one through round spaces, one through a saddle that unbends, link by link, until it's round. Look at one link of the round road. The numbers in it grow like a factorial, where every prime has its share. What divides back out has none of the gold, and the blue primes' share twice over. If the two kinds are level, that cancels. If blue is ahead, each link comes out a hair too small. There are about as many links as the square root of how far you count, and every one lowers the ceiling on the volume. The saddle road gives the floor. With every zero on its line, there's room between the two. With a stray pair, the ceiling falls through. No lattice fits in there, so there's no stray pair, however you sort the primes by remainder. That's the generalised Riemann hypothesis, and it's proved. From link to link, the lattice moves by at most a single step at any one prime. Keep that step in mind: part three is about it. Next, the same weighing, done with flags.

**What rests on what.** of the picture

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

**Changed from the last cut.** the chain, the sphere, the saddle and the two red walls were symbols with nothing moving them. Now each wall is what one road does, the ceiling moves by the computed surplus, and the reason one link loses is on screen: a factorial against one kind of prime. Refined: the last section's lattice squares up into the grid; one prime too many is tried and springs back; a line runs up the two columns as they cancel; every timing hangs on a word. "The volume of the whole chain is pinned" was loose: what is pinned is the volume of one lattice, reached along two chains.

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

**Voice.** A grid can always be made finer. So how do you prove that the answers settle? The new proof starts from a grid as fine as you like, and steps back. Each block of small squares becomes one big square. A new side listens to all the fine paths running beside it, and takes their average, with a little noise. One fine picture can become many big ones, each with its own chance, and the chances add up to one. So whatever you ask of the big grid, the fine one gives the same answer, averaged over every big picture it can become. But details wash out. Here are three different rules for the smallest squares, set to hold equally tight. Merge four into one, then again, and all three give the same curve. One number survives: how tightly the twists are held. In four dimensions every scale looks almost like the next, so each doubling moves that number by nearly the same notch. Start finer, and you must start higher. Pick each start right, and they all land on the same value at one fixed size. The real work is what's left over: small corrections, and rare wild spots. The proof keeps both under an allowance that doesn't care how fine the grid is, or how big the box. So in any box the answers settle, and out comes a theory. Now follow a ripple in it, in the grid's kind of time, which is just one more direction of space. Its size can only shrink, and it can't go below zero. So it has to settle. That argument never says how fast. These two ripples both die. Count in factors of ten, and one falls at a steady rate forever, while the other keeps slowing down. A steady rate means the lightest particle has mass. The proof can't tell which of the two it has built. That's the mass gap, and it's still open. The fluid proof steps down through scales as well. What it claims to find at the bottom is a collapse.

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
- in any box the answers settle -> docs/checks.md (full UV convergence at fixed volume); the infinite box is along a subsequence only
- a ripple's size only shrinks and is at least zero, so it settles; the time is the grid's own, Euclidean ("imaginary time") -> YM/OS/Core.lean `norm_decrease`, `emerges`: no rate in the statement
- a steady rate is a mass gap; the proof does not have it -> docs/checks.md ("does not assert ... a mass gap"); open
- the two ripples -> computed: exp(-m t)(1 + t/a)^(-3/2) (energies above a floor) and (1 + t/b)^(-8) (energies down to zero; the power
  with which light's own energy density decorrelates), chosen to look alike at first
Refined 2026-12-26: every motion is timed on its word; the blocks are seen to become big squares; the chances are said plainly; the three starts land at
the same moment; the marker of the open question goes back and forth between the two answers.

**Changed from the last cut.** the painted refinement and the tick list are gone; the picture is now the proof's own block step. The gap is shown as "dies at a rate" against "dies" on one graph; the ladders of energies come last, as what the two rates are made of.

## II.10 Follow the collapse (`sec/p2_fluids.py`)

**The idea.** Follow the collapse. How one proves that a flow becomes infinite when no computer can follow it to the end: zoom in exactly as fast as it collapses, and the endless collapse is a short loop; hold on to the loop; average the term with no sign before friction has to absorb it. Two of the ideas are at work in the project's gauge theory: that averaging, and one count that can only change at a crossing.

**Voice.** How could anyone prove that a flow becomes infinite? A computer can follow the claimed collapse for a while. But soon the heart of the whirl is smaller than one square of its grid. So zoom in, exactly as fast as the flow collapses. On that camera nothing runs away. Two sets of waves turn against each other, and after one beat, every arm stands where its neighbour stood. So the claimed collapse becomes one short loop of film. A computer can find a loop, and a proof can hold on to it. The computed loop is only almost right. So they bound every error, and claim that an exact loop lies close by, inside a thin tube. The file behind that step is not public yet. Then a real flow has to fall in step. Most wobbles die away, a few grow. Start a little high and you drift off above, a little low and you drift off below. So somewhere in between is a start that stays. The danger is that stretching feeds the wobbles. Here it feeds them, there it starves them. So they average it first, over one beat and all the way round. What is left, they claim, is small enough for friction to absorb. That idea has travelled. In the project's gauge theory, the four links of a square tug with no fixed sign. Averaged first, they gave a gap on the lattice over more than three times the range it had before. One counting argument serves both worlds. Stretch a ball of water inside a growing shell, and count the directions that poke out. That count changes only when a direction meets the shell. If the shell grows faster there, the count never rises. Count energy levels instead. A count that stays at one, on every finer grid, is the Yang–Mills gap. Whether the levels always pass that test is open. So fluids join this story by method. The other proofs share more: the way they end.

**What rests on what.**

- On a camera that zooms at the collapse rate the flow repeats: two sets of nineteen waves turn against each other by one arm in each period of
  logarithmic time -> claimed, unreviewed (Alpoege and Buckmaster, 20 November 2026), as read in arXiv:2612.09131, section 11; the symmetry
  W(s + P, y) = R W(s, R^-1 y) is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean:350
- The arms on screen -> illustration with that symmetry (sec/p1_fluids.py, arms_rgb), not their profile
- An exact loop lies near the computed one, by certified error bounds; the certificate is not public -> claimed; their repository's README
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
- the Navier–Stokes blowup -> claimed, unreviewed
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
Refined (2026-12-26): every picture is timed on its word; the section opens on the lattice and the seesaw p2_endings leaves; "a step" is now said and
shown (down to the gold points alone, then up into the new grid); why the two grids share points is now said (the turn sets the new grid's purple
points on the old grid's gold ones); three new points hop at once; light runs along the strip of places and only the grid over five answers; the
lattice is folded into the empty box of the number, which p3_quadratic takes up.
Changed from the cut before: "turned by exactly the right angle" now has its reason (mirror copy lands on gold); the claim that the step
exists at primes in general is corrected (the square grid: only sums of two squares; D4: not at two; E8: every prime).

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
Refined (2026-12-26): every picture is timed on its word; the empty box p3_object leaves is filled by the count (6 - 8 = -2) and moves into the
quadratic; the 25 places are tried one by one; the two sides come off the rectangle and lie down as the fence; the picture tips as the roots part;
the turned lattice is drawn, not said; the pair a bigger miss would tear apart is shown and taken back. Voice: "always" became "whatever the
number", since the number runs while it is said; "Last step" is gone.
Changed from the cut before: the dial had no origin and the circle no reason; now the number is counted on a real curve, the edge is the
square, and the circle is Pythagoras. "Every change at a prime" sliding onto a point is replaced by all the primes of a real curve.

## III.3 A quadratic that is a black hole (`sec/p3_kerr.py`)

**The idea.** The quadratic is a spinning black hole. The idea: halve the two roots and the same curve is Kerr's horizon function, and there it has a meaning you can watch: at each distance it is the speed of light aimed straight outward. Tilt the picture and the curve comes apart into a straight line (the pull of the mass) and a bowl (room plus spin): two horizons because a line cuts a bowl twice, cooling because the angle of the crossing closes, an edge because a line can graze a bowl. Past the edge the crossings turn a corner: a second curve, at right angles to the first, is the one that meets the floor. With mass one half that second curve stands on the critical line.

**Voice.** Draw the quadratic as a curve, and it crosses the line at its two roots. Cut both in half, and they're two distances from the centre of a spinning black hole. So what is the curve doing there? It tells light which way it can go. Aim a flash outward from any distance. Where the curve is above the line, the flash makes headway. Where it dips below, even outgoing light is carried in. At each crossing it hangs still. That's a horizon. Why two? Tilt the picture. The straight line is the pull of the mass. The bowl resists it: far out with sheer room, near the centre with spin. Take the spin away, and the inner crossing falls into the centre. Swing the crossings round, and there's the hole: outer horizon in gold, inner in blue, and around them a shell where space is dragged too fast for anything to stand still. Now turn the dial: less mass, same spin. The line cuts the bowl at a smaller and smaller angle, and that angle, spread over the horizon's area, is the temperature. When the line only grazes the bowl, the horizons meet, and the hole is perfectly cold. Turn further and the line misses. No horizon: the ring at the centre lies bare. But the crossings aren't lost. They turn a corner, off the real line, as a mirror pair. Try it with a mass of one half. Without spin, the horizons sit at zero and one. Add spin: they meet in the middle, turn the corner, and run apart along the line through one half. The zeros of zeta live on that line. So each zero is one of those lost crossings, for this hole spun far past its limit. The higher the zero, the faster the spin. That much is an identity, true of every point on the line. Why just those spins? We claim they're the hole's own levels, and that's open. What a spinning hole surely has is energy you can take out.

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
- why those spins and no others: that they are the hole's own levels -> README, claim 4: a claim, open
Refined (2026-12-26): every picture is timed on its word; the section opens on the dark disc and the pair of roots p3_quadratic leaves, and the pair
parts along the line into the two roots; a place runs under the curve while the question is asked; pull and resistance are two bars at one place,
2Mr and r^2 + a^2; the bare ring slides back and is clothed in its horizons again (p3_penrose starts from that hole). Words unchanged.
Changed from the cut before: the ergosphere, horizons and ring were ellipses with made-up radii and are now Kerr's; the thermometer had a made-up
scale and is now kappa; "hole of a zero" is now shown as where the over-spun horizons go, with the whole line, and the claim is separated from
the identity.

## III.4 Mining a black hole (`sec/p3_penrose.py`)

**The idea.** Mining the hole. The idea: one right triangle. Its long side is a spinning hole's mass, one leg is locked behind the outer horizon's area, the other is spin; mining swings the mass down onto the locked leg. Dropped onto the mass, the corner cuts it in the ratio of the two horizons, and at the edge the cut is at one half. The same triangle is then a sheet of the gauge lattice (its two levels are the two horizons, and the share that could be mined bounds every loop), and its angle is one plaquette, a page of a book whose other pages are a hole's further planes of spin: two more dimensions each.

**Voice.** A spinning hole is a flywheel. Run light both ways round a ring of mirrors. Far out, the two flashes part. Close in, space is dragged so hard that both go the same way. In there, energy can be negative. Seen from far off, energy counts how a thing moves through far-off time. Inside the shell, that time has tipped out of every possible future, and whatever fights the drag hard enough counts for less than nothing. So let something fall in and split. One piece drops through the horizon owing energy. The other climbs out with more than you sent in, and the hole pays, in mass and in spin. How much can you take? Short of quantum effects, the outer horizon's area can never shrink. So draw the mass as the long side of a right triangle. One leg is locked behind that area. The other is spin. Mine the spin, and the mass swings down onto the leg it can't pass. Drop a line from the right angle, and it cuts the mass in two, in the ratio of the two horizons, the two roots. More spin lifts the corner round its circle. At the top, the cold edge, the cut falls at exactly one half. Now take a sheet of the lattice, for the strong force's simplest cousin. It too has two levels, with flux and without, and they make the same triangle. Its rectangular loops are held below a power of the spin's share, and the power grows with the loop's area. So quarks there stay confined if that share dies away exponentially with the sheet's area. Where the coupling is strong, that's proved. Where it's weak, it's open. This hole turns in one plane. Read a turn by the angle in the corner as one plaquette, one square of the lattice. Add two dimensions, and a hole can turn in a second plane, at its own speed. Add two more: a third. Each plane reads as one more square, glued on along a shared edge. The squared shadows of the turns add up, and what stands above one half is the heat. Cold is one half again, now split among the planes. So the more ways a hole can spin, the more of it you can mine. But why does a horizon hold light at all? Follow a bundle of light as it begins to close.

**What rests on what.**

- in the ergosphere both senses of light round the hole go the hole's way; at its edge one stands still: the rates are the two null
  directions of the metric on a circle, (-g_tf +- sqrt(g_tf^2 - g_tt g_ff))/g_ff -> classical; d_t spacelike exactly there:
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

**Changed from the last cut.** the higher-dimensional hole is shown before its pages, spinning in one plane, then two, then three, and each plane lifts off it to become its page; the area meter is gone (nothing said what it was); the squares on the legs of the triangle are the discs of the two horizons, carried over; the sheet grows while the share dies; every picture is timed on its word.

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
- The claimed collapse of water repeats smaller and turned -> S, claimed and unreviewed (arXiv:2612.09131, section 11); not the same equation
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

**Changed from the last cut.** the bundle is the one the section before ends on; one gauge shows the runaway in place of an unlabelled clock; the dial is on screen when it is turned; the untwisted point falls into the focus first, then the twisted one passes over it, then the roots leave the line; the torus is shown unrolled beside itself; the circles round the root, which nothing explained, are gone.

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

**Voice.** What bounces on that table? A universe. Run one back toward its Big Bang: one direction stretches while two squeeze, until curvature pushes back, and they trade. Follow only the shape, and it's a ball on a table with three walls, one for each direction. If space is empty, closed and the same at every point, Einstein's equations almost always settle onto exactly this. Forget which direction is which, and the table folds down to our triangle. Unfold the mirrors instead, and the zigzag is one perfect arc. Latham Boyle and Neil Turok put a mirror image behind the Bang. Use the rim as a ruler for the universe's size. One edge of the triangle reflects it through the Bang, another trades large for small. Both together are our flip. Make the ball quantum, and it's a wave, held still at the walls like a drum skin. Fold out the mirrors, and one note fills the plane. Nothing leaks through the walls, and the table is too narrow for a slow note, so none can swell or die away. That pins every note to the line at one half. And the table knows the primes. Inside a grid sit three grids twice as sparse. Add the wave over those three neighbours, and you always get the same multiple of the wave where you stand: a dial setting. Every prime gives one, and for this note, at every prime we've computed, the roots land on the circle. Whether they always do, for every note, is Ramanujan's question here. It's open. Sean Hartnoll and Ming Yang read this as a gas, a particle for each prime. Try it on a wave that's flat everywhere, out past the edge. Each extra one adds in the same direction, and at one temperature every prime piles up without end. Inside the edge, each arrives turned, and the sum curls up. So the table's points are shapes of grids, and its notes hear the primes. And the ball just goes on bouncing. What would bring it to rest?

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
- a grid has p + 1 sublattices of index p; the sum of the wave over them is lambda_p times the wave -> HeckeWave.lean:154 (last clauses),
  Dec24/GravityLaw/CoverJoins.lean:50 coverOp_eq_heckeOp. Drawn: every point of the right-hand plot is computed at that moment's z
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

**Changed from the last cut.** the pictures are timed on their words; the whole ruler of sizes is carried by each reflection; the last beat folds the half table out to the table with three walls. Before that: three bars on sine curves stood for the universe; now box and ball are one solution. "Swapping the sheets is the very same flip that swaps the horizons" was wrong as stated: the sheet swap is a -> -a, the exchange of the two turning points (and of the horizons) is a -> 1/a, and the flip is the product. "The pole of the zeta function is a condensation, all the light piling into one state" is replaced by what is proved: at s = 1 the quanta of the flat wave condense, at each prime. The dial setting was a picture of one number; now it is measured, as the slope of a line that the moving point draws.

## III.8 The flow that rounds space off (`sec/p3_ricci.py`)

**The idea.** The Ricci flow: the billiard's universe under the other law. One push, read as a change of speed, makes the shape bounce for ever; read as a speed, it makes the shape round and ends it in a finite time. The viewer should come away knowing why the flow rounds and ends things (nothing can overshoot, and curvature feeds itself by light's focusing law), what that has to do with the light cone (outside it the flow closes down onto the cone, inside it opens for ever), why it answers Poincare's question, and that the notch of the Yang-Mills section is this flow on the group's own three-sphere.

**Voice.** That ball never settles down. Draw its universe as a blob with three widths. Curvature pushes on each. For Einstein, a push changes the speed, so as it all shrinks the widths overshoot and trade, again and again. Now let the very same push be the speed. Nothing overshoots. The longest width gives way first, the blob grows rounder as it shrinks, and in a finite time it's gone. That's the Ricci flow. Why must it end? The tighter space curves, the faster it tightens: the runaway law that focused our light. Among blobs that start with the same overall curvature, the round one lasts longest. Light shows it too. Straight light rays, woven round one point of flat space-time, make a narrow waist, like our twisted bundle. Let it flow. Every ray keeps its slope and slides in, until all of them lie on the light cone. There it ends. Inside the cone is a bowl: Henri Poincaré's half-plane, the home of our billiard table. It curves the other way, so the same flow, at the same pace, opens it forever. A sphere closes instead. Poincaré asked: if a closed space of three dimensions lets every loop be pulled shut, must it be a sphere? On a doughnut, some loops catch. Richard Hamilton's idea was to let the space flow until it's round. A neck may pinch first. Grigori Perelman showed how to cut there and go on. If every loop pulls shut, every piece is gone in a finite time, and each one is a sphere as it goes. So it was a sphere all along. A sphere like that is also inside the simplest Yang–Mills theory: it's all the twists one side of the grid can have, and the tighter they're held, the bigger it is. Step back to a coarser grid, and it shrinks, nearly as this flow shrinks a sphere. That was the notch. The existence proof follows it only part of the way down. Whether there's a gap is decided further on, and that's open. The two laws even meet. Turn Einstein's time imaginary, into one more direction of space, and his equations contain the flow: the shrinking blobs nest, and fill a patch of empty world, in four dimensions. Read another way, the blob's whole life is a point sliding down Poincaré's half-plane, one shape of grid after another. So what do all the grids look like together?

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

**Changed from the last cut.** the section is new.

## III.9 The outside of a knot (`sec/p3_knot.py`)

**The idea.** The outside of a knot: a lattice in the plane is two complex numbers, and the only pairs that are not lattices are those where a cube equals a square. Two dials locked at two turns against three draw a trefoil on a doughnut, so the space of all lattices is what is left of the three-sphere when a trefoil is taken out. The viewer should come away knowing why a knot appears at all, what going round it and along it do to a lattice (a full shear, half a turn), that the surfaces it bounds are made of the billiard's tables, and that the loops on them, rung by rung, link in the pattern of E8.

**Voice.** Give every grid, every lattice, its own point, and together they fill a space. What does it look like? Give each lattice two arrows, made by adding up one over a power of every one of its points. Shear it, and the arrows move. Almost any pair of arrows belongs to a lattice. The exception is when the cube of one equals the square of the other: there the lattice has collapsed to a single row. That locks the arrows together. Two turns of one for three turns of the other, drawn on a doughnut, is a trefoil knot. So, by a classical theorem, the lattices of one size fill everything outside this knot. Shear one by a full step, and it's the same lattice again; its point has gone once around the knot. Turn it through half a circle, and it's the same lattice again; its point has run the whole length of the knot. The lattices whose cube misses the square in one chosen direction form a surface, and the knot is its edge. Turn every lattice, and the surfaces turn like the pages of a book. One page is twelve of our billiard tables, sewn into a torus with a hole. It has two loops. They link once, so they act like two arrows at an angle, and make the hexagonal lattice. Raise the power: cut the knot, add a third of a twist, glue it back. Every rung adds two loops. The links make D four, then E six, then E eight, the lattice one bit built. Take two copies of the space around that last knot, join them through a page, and you have Poincaré's sphere: a dodecahedron where you leave by one face and come back through the opposite one, a tenth of a turn round. It sank his first guess: every loop in it bounds a surface, and still some can't be pulled shut. Now draw which loop links which. It's known that the same grid sits inside the Grassmannian, where physicists compute how particles scatter, and the project checks it at every rung. This shape has a corner for every way six particles, kept in order, can branch. The project shows that its corners, edges, faces and inside, each given its weight, add up to an average of cubed distances: from the one state that every step leaves alone to all the rest, if those are spread in the standard way. The smallest distance is the gap.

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
  the lattice identity, for every rung b and up to the signs (-1)^(i+j), is checked in `Milnor.lean:103 milnor_ladder`, whose Milnor form is
  Sebastiani and Thom's formula taken as the definition (`milnorBP`), not derived from the surfaces; eight particles at the fourth rung; the node
  labels are the rectangle seed's triples (classical, Scott)
- the associahedron of the hexagon has 14 corners (the planar branchings of six particles), 21 edges, 9 faces -> computed; with weight (q - 1)^dim the
  corners, edges, faces and inside add up to the mean of the cubed distance (q + 1 - 2 sqrt q cos t)^3 over the semicircle law
  -> `Dec25/PositiveGeometry/AssociahedronHecke.lean:417 faces_weight_eq_moment`; shown at q = 5: 14 + 84 + 144 + 64 = 306, and the average is 306
- the average is over the semicircle law (Sato-Tate, the tree's `haar`), not over a list of actual states, and the voice and the screen say so; that
  actual states stay inside the band is Ramanujan's bound, the next section's subject
- the smallest of those distances is (sqrt q - 1)^2, the gap -> `AssociahedronHecke.lean:436 faces_weight_bounds` (`LadderGap.gap_le_rotEnergy`)

**Changed from the last cut.** every picture is timed on its word, the grids stand where the section before leaves them, each point's share is seen flying into the sum, each rung's diagram lights up as it is named, and the eye closes in on the gap at the end. Before that: "turning the lattice once goes round the knot" is now two statements, a full shear goes once around the knot, half a turn goes along its whole length; the pages are lit surfaces with the knot as edge, not point clouds; the knots change by cutting, twisting and gluing, not by a cut in the film; the E8 diagram is read off eight real loops; the Euler-product sentence is gone (it had no picture).

## III.10 How fast does a step forget? (`sec/p3_gap.py`)

**The idea.** How fast does a step forget? One even state that every step leaves alone, and everything else dying at a rate. Shown on a real network (supersingular curves modulo 313, joined by steps at five), explained by the two roots, then read as physics: the same picture is one tick of time of a gauge field, and on a coarse grid the project's proof that the pattern dies is a bill one can add up around a single side.

**Voice.** Every step mixes things up a little. How fast does it forget? Here's a real network. Each ball is a curve, and each line is one step at the prime five. Put all the light on one ball, and let every step share it out. One state never changes: the even glow. Everything else is a pattern of too much and too little, and it dies. The two roots say why. The even state has roots five and one. Every other pattern's roots are mirror images on the circle, so their sum falls short. That shortfall is the gap. There's a way to say it without roots, and it goes back to Henri Poincaré. Paint the balls however you like. Every line is strained by the difference between its ends. Weigh the strain against the spread, and no pattern falls below one straight line. Its slope is this network's own gap. That's how we use him: strain adds up one link at a time. Take a wave on a line, with one weighted average taken out. Slide a copy along it, and charge for every mismatch, and extra each time it has slid by the logarithm of a prime. If no such wave falls short, however wide, that gives the Riemann hypothesis again. Now read it as physics. Let each ball be a snapshot of a whole field, and each step one tick of time. How fast patterns die is the mass of the lightest particle. On a coarse grid, the project proves they die. Refresh the sides of the squares one at a time, sweeping back through time. If the sides were strangers, one sweep would wipe the pattern out. But every side in a snapshot sits on six squares. Through each one, its sides remember a little for each other. Charge each square at its worst, and the bill runs far over. So use the trick from the fluid proof: average first. Let the other sides swing, most of the pull cancels, and the bill comes to just under one. Just under is enough. Every sweep loses a fixed share, in a box of any size. But make the grid finer, and the pull grows. There, where the real world lives, what's missing is Poincaré's inequality with a share that holds however big the box. The gap is still open. One picture, then, for curves and for fields: an even glow, and a gap below it. And those two roots, five and one? One stretched, one squeezed. That's a change of speed.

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
  family to the continuum -> open, TripleJoin.lean:832 FamilySlicePoincare. The green line that sinks as the box grows is that share (schematic,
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
- the averaging idea is from the fluid paper -> PatchCriterion.lean, "Where the idea is from" (none of their code is used)
- past 2/5 the bill of this estimate runs over -> the same formulas (TwoSpin.lean `kapp`, and the algebra of `four_core`) evaluated past the
  range where they are proved; the method stops there. The gap at weak coupling -> open (README "What is open", 1). Computer simulations of
  the continuum run at beta near 2.5 (sec/p1_yangmills.py), the right end of the ruler, which is to scale; OpenAI's family at much larger ones (dag/YM_MAP.md 8.4)
- the first sweep drawn moves the pattern one slice back and leaves it fainter (`sweep_deep`, `sweep_contract`); the second is the case of sides
  that share nothing -> schematic drawing
- how much the glow fades from slice to slice -> schematic drawing (the proved share is tiny: 0.001/576)

**Changed from the last cut.** Poincare's inequality (beats 3 and 4) is new. Before that: the ring of dots with an invented rate is replaced by a real network with its computed patterns; the table of four rows ("proved", "open") by the proof itself. The vacuum energy beat is dropped (it belongs to the universe, not to the gap), and the boost and the ranks 18 and 26 are left to p3_ladder.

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

**Changed from the last cut.** "26: Leech" is wrong and gone. Leech has rank 24; 26 is Leech plus the plane, where it is one lattice with its rooted neighbours. Rank 10 is E8 plus the plane and was missing, and so was rank 32. The corner rule is stated with both of its conditions. The boost picture had three dots on hyperbolas and no lattice.

## III.12 How the primes fit together (`sec/p3_euler.py`)

**The idea.** How the primes combine. Every dial before this section belongs to one prime; here they are put together, by sorting the grids in a grid. The idea: a grid six times as sparse is the overlap of one grid twice as sparse and one three times as sparse, in exactly one way. A walk along a line that is in neither meets every mix of "every second" and "every third" once; and the overlap remembers its pair, since the one grid is the points whose triple lies in it and the other the points whose double does. So a count of all the grids, the sparse ones weighing less, is an area, a box, a product with one side for each prime. Along one side the prime does get in its own way: roads meet, and taking back what is counted too often is the last term of the quadratic of p3_quadratic. So a side blows up at the first of that quadratic's roots, and its formula at both, the horizons: one spinning hole for each prime. The product then stops for one reason only, that there are infinitely many primes, and it stops in layers: every prime once gives out at one; every prime twice is the same sum with the exponent doubled, so it gives out at one half. The viewer should leave knowing why primes multiply, where the prime at the end of the quadratic comes from, and why one half is where the second layer ends.

**Voice.** Every dial so far belonged to one prime. But the primes never end. So how do they fit together? Look for grids inside a grid. Three are twice as sparse, four are three times as sparse. Lay one of each together, and the points they share make a grid again, six times as sparse. Every pair gives another, all twelve there are, once each. Walk along a line that's in neither, and each mix turns up once before they meet. And gold remembers its pair: three blue steps, or two pink, always land on gold. Different primes are strangers. So count every grid, the sparse ones for less. Put the twos along one edge and the threes along another, and the sum is an area. Bring in the fives, and it's a box: one side for each prime, multiplied. That's Euler's product. What's one side made of? One prime, again and again, and there the roads do meet: go down by two, twice, and three of the nine end on the same grid. Take back the extra ones, and the tower adds up to one over our quadratic. So a side blows up at the first of the two roots, and its formula at both. For the prime five, they're the horizons of the very hole we met. Each prime brings one spinning hole, and their towers multiply to the whole. Add up anything that a step only multiplies, and the dials move. Plain counting, or the shells of E eight, each on its own scale: every dial at the far end. A curve: all inside the edge. A note of the billiard: inside too, as far as we've looked. So where does it break? Take a single row of points, with one grid inside it for each whole number. Add them up: that's Riemann's zeta function. No one prime breaks it: there are just too many. So peel them in layers: every prime once, twice, three times. Now let the sparse ones count for more. At one, the first layer gives out: double the digits, and it climbs almost the same step again, forever. The second counts each prime twice, so half the exponent does the same: it gives out at exactly one half. From the other side, the flip shows the same, and one half is the seam. Right of it, only the first layer could hide a zero. The product can't say: it stopped at one. The flip gets across, but only to say a zero has a twin. What settles it is the balance: a zero off the line would tip it.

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
  97; for every note and prime: open, Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson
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

## III.13 One mechanism? (`sec/p3_one.py`)

**The idea.** One dial: six of the pictures of this part, all computed from the same number, change at the same moment; then one dial for every prime, tied together by the balance; then what is open; and the tree of the opening, read backwards: one trunk. It opens on the last picture of p3_euler: the line of the zeros rolls up into the circle of the roots (x = q^s takes the line at one half to the circle of radius root q), and the other five pictures come up beside it. The viewer comes away with the claim made visible: the roots, the horizons, the two points of the modular curve, the flow with a steady source, the sky and the mined share are one quadratic. Nothing in the six panels is drawn separately; turn the dial past the edge and all six change together. The second half, the balance over the primes, is what the big proofs close on. What is a theorem and what is the project's picture is said in words.

**Voice.** So, are these proofs secretly one proof? Here is the best answer the project has. Six pictures, and you've met five of them. The roots of a quadratic. The horizons of a black hole. Its two points in the half-plane of shapes. Light, with a steady source. How much of a hole can be mined. And a new one: the sky you see when you speed up, or turn. All six are wired to one dial. None of them is drawn separately: each is computed from the same number. And at one setting, everything happens at once. The roots collide. The horizons meet. The two points touch. The resting places disappear. The sky stops zooming, and starts to turn. That setting is the edge, and its mirror is one half. That's half of the answer: one object, seen from six sides. The other half you've just seen: one of these for every prime, strangers to each other, and still the steps behind them have to balance. Whatever is lost at one place is made up, there or somewhere else. The proofs about zeros, about sums, about powers and about ranks all close on that balance. Nobody has yet written them as a single theorem, so one mechanism is a picture with many proved parts, and still a claim. And the open questions sit where the picture says to look. Is every note of the billiard inside the edge? Does the gap survive at the strength of the real world? What is the object beyond eight dimensions? And will the claim about fluids stand? When life exploded, half a billion years ago, it looked like a dozen separate beginnings. It was one tree. This explosion may have a trunk too. And this is what it looks like so far.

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
- open: Ramanujan's bound for the waves of the table (`RamanujanPetersson`); the four-dimensional gap at weak coupling (`UniformGap`); the
  object above rank 24 (`GlobalShtuka`); the claimed blowup of Navier–Stokes, unreviewed -> open
- the four windows: the wave and the settings of its dials, prime after prime, are Hejhal's numbers of p3_billiard, on the edge's circle at every
  prime up to 97 (always: open); the turning figure is E8's 240 shortest vectors in its Coxeter plane; the two levels and the swirl -> schematic
- the tree of animal body plans is a drawing, with the creatures of p1_burst; that all animals share an ancestor -> schematic drawing; classical

**Changed from the last cut.** three words around a circle are replaced by the demonstration itself, one dial driving six computed pictures.

