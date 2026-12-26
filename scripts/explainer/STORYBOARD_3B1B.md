# The Cambrian explosion of mathematics: storyboard v3 (animated, in the 3Blue1Brown manner)

Tom 2026-12-26: "so space it out and start math cambrian explosion then list them, assume they are all true, we use them and should
show, and then how are they proved, how are they connected". Before that: "what does that mean for physics and more importantly what
are these proofs' mechanism and how are we understanding"; "hypothesis: there is more overlap between these problems, and they give
deeper insights into number theory, and perhaps some glimpses into black holes"; "no Myers–Perry … no modular curves"; "see if Neil
Turok and Hartnoll, Nima bring in their ideas"; "no so what or why or really a thread, no animation or cool looking topology"; "you
shouldn't be narrating arithmetic"; "you shouldn't be focusing this by explaining the Lean".

**Shape.** Three parts, spaced out, each a video of its own, about ten to fifteen minutes:

- **Part I · The explosion.** Mathematics just had its Cambrian explosion: problems that stood for decades or centuries fell within
  months. We list them, take them all as true, and show what each one says.
- **Part II · How they were proved.** One proof at a time, the idea that makes it work, as a picture. By the end the same move
  keeps coming back.
- **Part III · How they are connected.** That move is one balance on one object, a lattice changed at a prime, carrying one
  quadratic per prime with its edge at one half. Seen from different sides it is a black hole, a point of a modular curve, a
  universe bouncing near its Big Bang, a gas of primes, a knot, and a lattice gauge theory.

**Rendered.** The animated cut follows this storyboard; the words spoken are the beat lists in `part1.py`, `part2.py` and
`part3.py` (one sentence per beat, each picture starting with its sentence), which tighten the drafts below. The videos:
`dag/viewer/explainer_part1.mp4`, `explainer_part2.mp4`, `explainer_part3.mp4`.

**The thread through all three.** *So many proofs at once: are they really separate, or is there one mechanism underneath? And
if there is, why does it look like physics?* Part I poses it, Part II collects the evidence, Part III answers it.

**Rules.** The voice explains ideas and never reads symbols or numbers. The pictures move to show *why*. Formulas, when they appear,
morph into each other with colours tied to the picture. Nothing about Lean on screen; "checked by machine" is as far as the voice
goes. Each section lists **What you see** (the motion), **Voice** (draft), **So what** (the hand-off) and **Notes** (sources: what is
proved where, what is classical, what is claimed or open). Navier–Stokes is a claimed proof still under review; the video takes it
as true with the other results, as Tom asked, and says once that it is still being checked.

---

# Part I · The explosion (about 9 minutes)

## I.1 A burst (0:00–1:40)

**What you see.**
- Deep time. A dark ribbon of history runs left to right, nearly empty: a few simple shapes drift along it for billions of years.
- Then, in a sliver at the right end, the ribbon bursts: branches fan out in every direction, each tipped with a new body plan
  (abstract silhouettes, all drawn as geometry: spirals, segmented chains, radial stars). Label: *the Cambrian explosion*.
- The camera pulls back and the ribbon becomes a second timeline: the history of famous open problems. Pins appear where each was
  posed: Fermat's last theorem in the 1600s, the Riemann hypothesis in 1859, Birch and Swinnerton-Dyer in the 1960s, abc in 1985,
  Beal's conjecture in the 1990s, Yang–Mills and Navier–Stokes as Millennium Prize problems in 2000. Long empty stretches between.
- At the right edge, this year, the timeline bursts the same way: proof after proof lands within a few months, each pin flipping
  from grey to gold, with a small "checked by machine" seal.

**Voice.** "About half a billion years ago, life on Earth did something strange. For billions of years it had been simple. Then,
in what was geologically an instant, almost every basic body plan appeared at once. We call it the Cambrian explosion.
Mathematics just had one. Some of its most famous problems stood for decades, some for centuries. This year, they started
falling within months of each other, and the proofs weren't just written: they were checked, line by line, by machine. In this
series we're going to take those results at face value. We'll assume every one of them is true, use them, and ask what they
mean together."

**So what.** Before asking how, we need to know *what*: Section I.2 introduces the results one at a time.

**Notes.** Cambrian explosion: about 538 million years ago (classical). Dates of the problems: Fermat 1637, Riemann 1859,
Birch–Swinnerton-Dyer 1960s, abc 1985 (Oesterlé, Masser), Beal 1993, Clay Millennium problems 2000. This year's results: see I.2.

## I.2 The Riemann hypothesis: the primes are as even as they can be (1:40–3:00)

**What you see.** The staircase that counts primes, climbing; a smooth curve laid over it, the prime number theorem's guess. Zoom
in: the staircase wobbles around the curve. A pale band hugs the curve, growing only like the square root, and the staircase never
leaves it. Then the music behind the wobble: the zeros of zeta, each one a wave, stacking up to rebuild the staircase, and all of
them standing on one vertical line.

**Voice.** "First, the Riemann hypothesis. Count the primes up to any point and you get a staircase. There's a smooth curve that
predicts it beautifully, and the question is how far the real staircase can stray from it. The answer is: as little as it
possibly could, only by about the square root. That precision comes from a hidden set of numbers, the zeros of the zeta function.
Each zero adds a wave to the staircase, and the Riemann hypothesis says they all stand on a single line. The same is now true for
every number system of the same kind, a version called the extended Riemann hypothesis."

**Notes.** RH: `RH.riemann_hypothesis` (OpenAI's ERH port), with Levent Alpöge's Lean proof certified 2026-11-21 by the Lean FRO
and the Mathlib Initiative (`CLAUDE.md`, memory). ERH for every number field (OpenAI's `dedekindZeta_criticalLine`); GRH for
Dirichlet `L` (grh-compact `New.grh`). The square-root error under RH is classical (von Koch, Schoenfeld). Zeros from published
tables.

## I.3 abc, Beal and Fermat: adding is at war with multiplying (3:00–4:40)

**What you see.**
- Three numbers that add up, each broken into its prime factors as coloured beads. When the numbers are built from very few
  distinct primes (lots of repeated beads), the sum is never far bigger than the product of the distinct beads. A scatter of famous
  triples sits under a ceiling; only a handful ever poke slightly above it.
- Then stacks of cubes, and of fourth and fifth powers, trying to add up to another perfect power. They only ever fit when all
  three share a common prime bead, glowing in every block. Fermat's case, the same power three times, appears as a special column.

**Voice.** "Next, a family of problems about a quiet war between adding and multiplying. Take two numbers that add up to a third.
If all three are made of just a few primes repeated over and over, the abc conjecture says the sum can't be much bigger than the
product of those primes. Adding scrambles the prime structure, so you can't get something very structured out of an addition for
free. Beal's conjecture goes further. If one perfect power plus another equals a third, with all the exponents bigger than two,
then the three numbers must share a prime. And when all three powers are equal, that's Fermat's last theorem."

**Notes.** abc with an explicit constant (OpenAI, `OAI…ABC.abc`); Beal, hence Fermat (OpenAI, `OAI…Beal.conjecture`); big picture
§1 table. The triples shown are classical examples.

## I.4 Birch and Swinnerton-Dyer: counting points with an echo (4:40–6:00)

**What you see.** An elliptic curve drawn in the plane. A couple of rational points sit on it; lines through pairs of points hit
the curve again, and new rational points cascade out (the chord-and-tangent rule). A counter shows how many independent starting
points you need: the rank. Beside it a graph of the curve's L-function near its special point touches zero and flattens, and the
flatness matches the counter.

**Voice.** "Then curves. On an elliptic curve, a few rational points can generate infinitely many more: draw a line through two of
them and it hits the curve at a third. How many independent starting points do you need? That number is the rank. Birch and
Swinnerton-Dyer predicted you could read it off from a completely different object, a function built from counting points on the
curve prime by prime: the rank is how flat that function is at one special point. That's now proved for every elliptic curve over
the rational numbers."

**Notes.** `weakBSD` (OpenAI, openai/math), compiled in this tree since 2026-12-25; over ℚ for every elliptic curve:
`RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank` (`CLAUDE.md`). Only the rank statement; the full BSD formula is not
claimed.

## I.5 Yang–Mills exists (6:00–7:20)

**What you see.** A four-dimensional grid of tiny squares, each carrying a twist (a rotation), flickering. The grid refines: the
squares halve, and halve again, and the flicker converges to a smooth field. Out of the limit, a theory reassembles itself: a
particle detector icon, correlations between points, the strength falling off slowly at short distances (asymptotic freedom).

**Voice.** "Physics next. Yang–Mills theory is the mathematics behind the strong force, the force that holds the nucleus together.
Physicists have used it for seventy years, but nobody had built it as a rigorous mathematical object in four dimensions. The new
proof starts from a grid of tiny squares, each carrying a twist, and shows that as the grid gets finer, the theory settles down to
a limit, with all the properties a quantum field theory has to have. The famous second half of the problem, the mass gap, isn't
part of it, and we'll come back to it."

**Notes.** OpenAI's submission of 2026-10-28 (`intake/raw/yangmills_ym/`; the review package's `combined_acceptance`): Wilson's lattice
law, fixed-volume UV convergence and IR extraction, Osterwalder–Schrader axioms (scalar sector), translation Ward identity, leading
logarithmic short-distance law. The package states that it does not assert a mass gap or confinement.

## I.6 Navier–Stokes can blow up (7:20–8:30)

**What you see.** Water swirling in a box, smooth and calm, no stirring from outside. A vortex ring tightens and tightens around a
point, its spin meter climbing faster and faster, and at a finite time the meter goes to infinity: a white flash.

**Voice.** "And fluids. The Navier–Stokes equations describe water and air. The question was whether a smooth flow, left alone,
can ever develop an infinitely sharp spike. The new claim, still being checked by experts, says yes: there are calm flows with no
outside force that tighten into a singularity in a finite time."

**Notes.** Alpöge and Buckmaster, 2026-11-20: unforced finite-time blowup, computer-assisted, with a Lean formalization, not yet
independently verified; OpenAI claimed a forced blowup in September ([The Next Web](https://thenextweb.com/news/navier-stokes-blow-up-without-force-buckmaster-alpoge),
[Science News](https://sciencenews.org/article/ai-math-puzzle-navier-stokes-openai), [Buckmaster's statement](https://cims.nyu.edu/~tristanb/statement.pdf)).
Not in this tree: the tree states Fefferman's problem without proof.

## I.7 The question (8:30–9:10)

**What you see.** The six result tiles from I.2–I.6 arranged in a ring. Thin threads start to appear between them, faint and
uncertain. A question mark at the centre.

**Voice.** "So: primes, sums of powers, curves, the strong force and fluids, all at once. Is that a coincidence of timing, or are
these really connected? To find out, we'll open the proofs, one by one, and look at what makes each one work."

**So what.** Part II.

---

# Part II · How they were proved (about 15 minutes)

## II.1 The shape of a global proof (0:00–1:30)

**What you see.** A fraction sits on a seesaw whose pegs are the primes two, three, five, seven and onwards, plus one peg marked
"∞". At each peg, the fraction's size *at that prime* appears as a weight: small if the prime divides the top, large if it divides
the bottom. At the ∞ peg, its ordinary size. The seesaw wobbles and settles exactly level. Then the same seesaw with other
fractions, always level.

**Voice.** "Before any single proof, here's a pattern to watch for. Every whole number or fraction has a size at each prime: being
divisible by a prime makes it small there. It also has its ordinary size. Multiply all of those sizes together and you always get
exactly one. Nothing is gained anywhere that isn't lost somewhere else. Keep this seesaw in mind, because the proofs keep ending
on it."

**Notes.** The product formula (classical). The fraction shown: 12/35.

## II.2 The code: one bit, built up (1:30–3:30)

**What you see.**
- One bit, a switch with two states. Its sign table appears as a two-by-two square of plus and minus tiles: the only pattern
  that flips sign when both switches are on.
- The square doubles into a four-by-four, then an eight-by-eight, by placing copies of itself and a sign-flipped copy in a
  block pattern: the tensor powers of one bit. Each row lights up in turn.
- Each row, read as a string of bits, is a codeword. At three bits the sixteen words (the rows and their opposites) are the
  extended Hamming code: any two differ in at least four places, shown as glowing mismatches.
- The codewords become points in eight dimensions (a rotating projection), and filling in around them gives the E8 lattice,
  sphere-packed. The same move one level up, from a code of length twenty-four, gives the Leech lattice, and three copies of E8
  twisted together give it too.

**Voice.** "To see how these proofs work, we need two ingredients, and the first is a code. Start with the simplest piece of
information there is: one bit. Its sign table is a tiny square of pluses and minuses, flipping only when both switches are on.
Now copy the square into a bigger one, with a flipped copy in one corner, and again, and again. The rows of these squares are
codewords: any two of them disagree in many places, so a few errors can't turn one into another. Three steps in, you get the
famous extended Hamming code. Turn those codewords into points in eight dimensions, and they're the skeleton of E eight, the
densest way to pack spheres in eight dimensions. One more level up, a longer code gives the Leech lattice, the densest packing
in twenty-four. Everything here grows out of one bit."

**Notes.** `RH.OpenAIERH.Tensor` (`VW/Dec12/OpenaiErh/CodeTensor.lean`): the hole is the character table of `ℤ/2`, its `n`-th tensor
power is the code tensor `(−1)^{a·x}` (`code_eq_tpow`), whose rows and their negatives are `RM(1, n)`, the extended Hamming code at
`n = 3`. Hamming → E8 (Construction A) and Golay → Leech: classical; `leech_from_three_E8` (three E8 glued by a twist);
densest packings: `spherePackingConstant_eight`, `_twentyFour` (Math Inc's proofs, joined to the tree's lattices).

## II.3 The geometric tensor: data with legs, placed in the plane (3:30–5:00)

**What you see.**
- A tensor drawn as a node with legs: a box of numbers, each leg an index. Two tensors join leg to leg (contraction).
- Now the twist: each leg is pinned to a point in the plane. The tensor becomes a constellation of dots, each carrying its legs.
- The code from II.2 drops in: one copy of the bit's sign table at each of three points, side by side. The constellation *is* the
  code, one bit per site, nothing hidden between the sites.
- The code's transform (multiplying by the big sign table) acts on the constellation. A meter beside it never goes up. At every
  odd prime it stays exactly level, and at the prime two it dips by one fixed notch per bit.

**Voice.** "The second ingredient is a geometric tensor. A tensor is just a box of numbers with legs, one leg for each index,
and you can plug tensors together leg to leg. The new idea in these proofs is to pin each leg to a point in the plane, so a tensor
becomes a constellation, data laid out in space. And our code fits right in: put one copy of the bit's sign table at each of a few
points, and the whole code is a tensor of this kind, one bit sitting at each site. This is the object the proofs put a price on.
And the code behaves beautifully under that price: transforming by it never makes the price go up, at every odd prime it changes
nothing at all, and at the prime two it costs exactly one small notch per bit."

**Notes.** `code_pure` (the code is a pure tensor on the cube layout, bit `i` at site `σ i`), `price_walsh_le` (the code transform
never raises a price; OpenAI's `mono_kernel`), `price_walsh_eq_of_v_two` (unchanged at every odd place), `price_walsh_two_adic` (at
the 2-adic place, lowered by at most `n log 2`, one `log 2` per bit), all in `CodeTensor.lean`. OpenAI's flat layouts
(`Transcendence/Tensor/Flat/Defs.lean`); Alpöge's rational tensors with legs at points of the plane (big picture §3.3).

## II.4 Riemann, abc and the transcendence work: a price on shapes (1:30–4:00)

**What you see.**
- The constellation from II.3: a geometric tensor, dots with legs. A light turns around them and throws a shadow
  on a line; the shadow's length is tracked as the light turns, and its average is half the perimeter of the rubber band around the
  dots. Label: *the price*.
- Two clusters join: their prices add. Two legs are tied off: the price can only go down. The picture scales up: the price scales
  with it.
- The cluster now lives in a number system with its own primes. The seesaw from II.1 returns with the price as its weights, and it
  balances: a cold price obeying the product formula on every number field.
- Three proofs (Riemann, abc and the transcendence results) are drawn as three roads, and they merge into one lane: the same lemma.

**Voice.** "OpenAI's proofs of the Riemann hypothesis, of abc and of a batch of results about transcendental numbers turn out to
share one engine. They put a price on exactly the geometric tensors we just met, constellations of data in the plane. The price is a width: shine a light from
every direction and average the shadow. It behaves like an honest price. Combining two bundles adds their prices, tying loose ends
never raises it, and spreading the points out scales it. The key fact is that such a price exists on every number system and
balances on the seesaw, at every prime and at infinity. Riemann, abc and the transcendence results are all one call to that same
fact."

**Notes.** Big picture §3.3: OpenAI's price (`ERH/Price/Defs.lean`, `Flat.width`); "inside OpenAI's code the sharing is literal:
abc's `HeightPrice.exists_price`, ERH's `Price.Height.exists_price` and the Schanuel library's `HeightObstruction.of_estimates`
are one call chain". Cauchy's mean-shadow formula: classical.

## II.5 Alpöge's proof: the same price, from the other side (4:00–5:40)

**What you see.** Split screen. On the left, the price defined OpenAI's way, with a random direction of light; on the right,
Alpöge's way, half the perimeter of the rubber band. The same cluster on both sides; the two meters climb together and stop on
the same number. Then Alpöge's second step: a lattice is measured at every prime and at infinity, its degree at each place a
small bar, and the bars balance.

**Voice.** "Levent Alpöge proved the Riemann hypothesis independently, with Artin's conjecture and dozens of related statements.
His proof defines its price differently, as half the perimeter of the band around the points. It looks like a different idea, but
it's the very same number: averaging the shadow over all directions gives exactly half the perimeter. Then his proof measures a
lattice at every prime and at infinity, and checks that the measurements balance. Two teams, written independently, and the same
engine."

**Notes.** Alpöge's price `w844658`; `RH.PictureJoins.width_eq_w844658` (the two widths are one number) and
`w830936_shared_eq_label_cost`; his measured lattice over ℚ with a degree at every prime and at ∞ (`v827334`). Alpöge's ERH and
Artin's conjecture, ported (`RH.AlpogePortErh.erh`), and his 41 statements (README "One engine under two sets of proofs").

## II.6 GRH for Dirichlet: a chain pinned at both ends (5:40–6:50)

**What you see.** A chain of links, each link a lattice in a slightly different space, running from a "definite" world on the left
(round, closed) to an "indefinite" one on the right (saddle-shaped, open). The volume of the whole chain is squeezed between two
walls, from above and below, and the squeeze forces the zeros onto their line.

**Voice.** "The proof of the generalised Riemann hypothesis for Dirichlet's functions, the ones that count primes in arithmetic
progressions, uses a chain of lattices running between two kinds of geometry, one round and one saddle-shaped. Its volume is
pinned from above and from below, and that pinning is what forces the zeros onto the line. Every link of the chain is a step of
the same kind we'll meet in Part III."

**Notes.** grh-compact `New.grh`: covolume of a chain of about `√x` theta lifts between a definite and an indefinite unitary group,
bounded both ways (`HeightLe`, `Ports/GrhCompact/New/Heights/Heights.lean`); its Eichler map and Levi element are the Kneser step
(`RH.PlaneJoins`, big picture §3.3).

## II.7 Beal: flags at every place (6:50–8:00)

**What you see.** A number system with a twist (a CM field) drawn as a ring of places. At each place a little flag is planted: a
line inside a plane. The flags' tilts are measured place by place, and the measurements balance on the seesaw. A hypothetical
counterexample to Beal tilts one flag too far, and the seesaw can't balance.

**Voice.** "Beal's conjecture is proved with flags. At every place of a cleverly chosen number system, the proof plants a flag,
a line inside a plane, and measures how it tilts. The tilts have to balance over all places. A counterexample would force one flag
to tilt too far, and the balance breaks."

**Notes.** OpenAI Beal: flags at the places of a CM field, `Spectral.inequality`; written in the tree as a balanced modification:
`flagMod_degChange`, `sum_delta_rat`, `flagsInf_balancedInf_iff_j` (`VW/Dec24/SpectralShtuka`). The "counterexample tilts a flag" picture
is a schematic reading of the inequality and is labelled as such on screen.

## II.8 BSD rank: points that agree to more and more digits (8:00–9:10)

**What you see.** Rational points on the curve, written in a prime's own number system (p-adic digits). Two sections agree to one
digit, then two, then many: a column of matching digits grows. Each matching digit is a saving, and the total saving is weighed on
the seesaw against the order of vanishing.

**Voice.** "The rank part of Birch and Swinnerton-Dyer is proved by watching points agree. Written in the number system of a prime,
two families of points can match to more and more digits. Each extra digit of agreement is a saving, and the savings, balanced
against everything else, pin the rank to the flatness of the function."

**Notes.** OpenAI `weakBSD`: a common quotient of sections modulo `p^k`, the saving `k log p`; in the tree as a balanced
modification `quotMod_degChange_eq_sum`, `quotShtuka`, `frobShtuka` (`VW/Dec20/BsdRank`).

## II.9 Yang–Mills: a grid that settles (9:10–10:20)

**What you see.** The four-dimensional grid of twists from I.5 refines step by step; at each step its statistics (correlations at
fixed separation) are plotted, and the plots converge. From the limit, the theory is rebuilt: correlations, the energy flow (a
stress tensor), the slow fall of the coupling at short distances.

**Voice.** "The Yang–Mills proof is a construction. It starts from Wilson's grid of twists, makes the grid finer and finer in a
box of fixed size, and proves the statistics converge. From the limit it rebuilds a quantum field theory that satisfies the axioms
such a theory must satisfy, and shows the coupling weakens at short distances the way physicists expect. What it doesn't do is
prove the mass gap: that massless waves are forbidden. That's the half still open."

**Notes.** The review package's checks: `LatticeAndScale`, `PhaseAndOS`, `TranslationWard`, `LeadingTrace`, `combined_acceptance`;
"does not assert uniqueness of the large-volume limit, a mass gap, confinement" (`intake/raw/yangmills_ym/submissions/openai-20261028/docs/checks.md`).

## II.10 Navier–Stokes: follow the collapse (10:20–11:20)

**What you see.** On a computer screen, a numerically computed swirl collapsing toward a point. Over it, a ghostly true flow
tracks it, wrapped in a shrinking tube of guaranteed error. The tube never lets go, and the true flow's spin goes to infinity.

**Voice.** "The Navier–Stokes claim is built differently. First find, on a computer, an approximate flow that collapses onto a
point. Then prove that a true flow stays inside a tube around it, with every error bounded rigorously, all the way to the
collapse, where its spinning blows up. Experts are still checking it."

**Notes.** Computer-assisted: a numerical profile, then rigorous error control; blowup via the Beale–Kato–Majda criterion
([arXiv 2612.09131](https://arxiv.org/pdf/2612.09131), [The Next Web](https://thenextweb.com/news/navier-stokes-blow-up-without-force-buckmaster-alpoge)).
Not connected to the balance in the tree; Part III does not claim it is.

## II.11 The same move, again and again (11:20–12:10)

**What you see.** The proofs from II.4–II.9 shrink into a row of cards. On five of them, the final step glows with the same seesaw
icon. Four of those seesaws merge into one picture: a lattice that changes at a single prime and balances against infinity. The
Navier–Stokes card stays apart, and so does the Yang–Mills card, with a dotted line to the gap.

**Voice.** "Look at the endings. Riemann, abc, Beal and Birch–Swinnerton-Dyer all close on the same move: something changes at
finitely many primes, it's measured at every place, and the measurements balance. Four of them can be written as one picture: a
lattice that changes at a single prime and balances against infinity. Navier–Stokes is a different animal, and the Yang–Mills
construction connects through its gap. So what is that object, the lattice changed at a prime? And why would it have anything to
do with physics?"

**So what.** Part III.

**Notes.** Big picture §3.3: "Four of the six global proofs have had their closing step written as the degree balance of a lattice
modification. The two left are Alpöge's and grh-compact's. No single theorem has the six as instances." README claim 6 ("the
Riemann hypothesis, abc, Beal and the rank statement are one statement, conservation of the shtuka's degree over all places") is a
claim.

---

# Part III · How they are connected (about 16 minutes)

The acts of storyboard v2, in order, each with its own hand-off. Part II has already covered the price and the balance, so Part
III opens on the object.

## III.1 The object: a lattice changed at one prime

**Question.** What is being balanced?

**What you see.**
- A quick reprise of Part II's code: one bit, its sign table, the Hamming code, E8, Leech, flashing by in a second each.
- Back to two dimensions: the square lattice of Gaussian integers. A sparser sublattice lights up in gold, the multiples of
  two plus i, five times as sparse. The whole lattice turns by just the right angle, and the new lattice passes through every gold
  point and through none of the others.
- A counter on the left reads "five times sparser" going down and "five times denser" coming back up. The two arrows cancel.

**Voice.** "The simplest piece of data is one bit. Stack bits together and the good arrangements form codes; turn the codes into
points and they become lattices, crystals in higher dimensions. One bit, built up, gives the famous E eight lattice in eight
dimensions, and three copies of it give the Leech lattice in twenty-four. In fact the tree shows that the bit inside OpenAI's proof
object is exactly this bit. Now here's the move every one of these proofs makes, seen on the simplest lattice. Take the square
grid of Gaussian integers. Pick out the points that are multiples of two plus i: a sparser grid, five times sparser. Now turn the
original grid by exactly the right angle. You get a new grid that shares the sparse one, and nothing else changed. We went down by
a factor of five and came back up by a factor of five, at the prime five, and nowhere else. The change balances. That's the object:
a lattice changed at a single prime, balanced against infinity. Over function fields, mathematicians call it a shtuka; it's the
engine of the Langlands program there. The tree builds it over the ordinary rational numbers, in two, four and eight dimensions,
with no assumptions, and four of the big proofs end with exactly this balance."

**So what.** The change at a prime is a step. Every step has a *number* attached to it. III.2 looks at that number.

**Notes.** `RH.OpenAIERH.Tensor.code_eq_tpow` (the tree's code tensor is a tensor power of one bit inside OpenAI's price);
`leech_from_three_E8`; the Gaussian rung `RH.GaussianShtuka.gaussShtukaInf` (`L′ = (π/π̄)L`, `L ∩ L′ = πL`, index `p` each way);
`RH.HurwitzShtuka.doubling_run` (ranks 2, 4, 8, no hypothesis); big picture §3.3: four of six global proofs have their closing step
written as this degree balance (OpenAI's ERH, abc, Beal, BSD rank); Alpöge's and grh-compact's not yet. "Shtuka" over ℚ is the
tree's candidate definition (`AbsShtuka`).

---

## III.2 One quadratic per prime, and its edge

**Question.** What number does a step carry, and where does the balance pin it?

**What you see.**
- A dial labelled with a prime, five. Two dots (the roots) on a number line. As the dial turns, a point slides along a hyperbola
  in the plane of root pairs, where the product of the two roots stays fixed at five.
- The point reaches the diagonal: the roots collide. The number line tilts up out of the screen into the complex plane, and the
  two roots split vertically into a mirror pair.
- A root and its mirror image each grow an arrow from zero; the arrows' lengths multiply to five, so both have length root five,
  and a circle traces itself out as the dial keeps turning.
- A log-scale ruler of exponents slides in beneath: swapping the two roots reflects the ruler around its midpoint, and the circle
  sits exactly at the mirror, labelled **½**.

**Voice.** "Each step at a prime comes with a number, and that number sets up a little quadratic, one for each prime. Think of it
as a dial. Whatever the setting, the quadratic's two roots multiply to the prime. So as the dial turns, the pair of roots slides
along this curve where the product stays put. Turn far enough and the two roots crash into each other. On the real line they'd be
stuck, but they don't stop: they step off into the complex plane as mirror images. A number times its mirror image is its length
squared, and the product is still the prime, so both roots now have the same length, root of the prime. They're trapped on a
circle. Measure sizes as powers of the prime and something clicks. Swapping the two roots is a reflection of that power around
one half, and the circle, where the roots are mirror images of each other, is exactly at one half. This edge has a name in number
theory: Ramanujan's bound. Here is where the object meets the balance: the step's two roots, and the mirror at one half."

**So what.** This quadratic isn't only number theory. Physicists know it. III.3.

**Notes.** Elementary algebra. Naming the edge "Ramanujan's bound" in this normalisation: `ErgoTemp.ergo_outside_iff_ramanujan`.
Big picture §3.4 "The line": "½ is where the hole and the balance meet". Where ½ is proved and where it is still open: below.

---

## III.3 First glimpse: the quadratic is a black hole

**Question.** Why would physics care about this edge?

**What you see.**
- The quadratic's graph squeezes sideways and becomes the horizon function of a spinning (Kerr) black hole. Its two zeros
  inflate into two nested glowing spheres, the outer and inner horizons, around a dark centre, with the swirl of the ergoregion.
- The dial now controls the mass, and the prime sets the spin. A thermometer and an "area" meter sit beside the hole.
- The dial turns toward the edge: the horizons close in, the thermometer falls, and at the edge the spheres merge (extremal, cold).
  Past it they vanish. In a corner inset the roots step onto the circle at the same moment.
- A zero of zeta (one of the zeros from I.2) drops onto the picture: a black hole spun past its limit, by the zero's height.
- Then the hole gains dimensions. A higher-dimensional (Myers–Perry) hole spins in several planes at once. Each plane, read at the
  horizon, becomes one little square plaquette, the building block of Yang–Mills theory. Plaquettes glue together along a shared
  edge, and with each one glued on, the hole gains two dimensions and its temperature and area update as sums and products over
  the plaquettes.

**Voice.** "Squeeze the graph of that quadratic sideways and it becomes the formula for the horizons of a spinning black hole.
The dial sets the hole's mass and the prime sets its spin, and the two horizons are exactly the two roots, cut in half. When the
hole has two real horizons, all of black-hole thermodynamics comes along: its temperatures, its entropy equal to a quarter of its
area, the first law. Now turn the dial toward the edge. The horizons close in, the hole gets colder, and right at Ramanujan's edge
they meet. This is the extremal black hole, spinning as fast as a black hole can, at zero temperature. Push past it and the horizons
are gone: that's where the roots moved onto the circle. Even a zero of the zeta function has a place here: it's the horizon of a
black hole spun past its limit by exactly the zero's height. And black holes in higher dimensions, which can spin in several
planes at once, turn out to be built from Yang–Mills plaquettes. Read each spinning plane at the horizon as one plaquette; the
hole's temperature and area come out of the plaquettes, and gluing on one more plaquette adds two dimensions."

**So what.** The two horizons are two points, and swapping them is a flip. Where does that flip live? III.4.

**Notes.** `HeckeHoles.kerrDelta_hole`; thermodynamics with two real horizons (`4q ≤ λ²`): `KerrCFT.frobenius_of_temps`,
`FabricEntropy.cardy_eq_area`, `entropy_product`, `GravityLaw.Horizon.first_law_of_metric`; extremal at `λ² = 4q`, no real horizon
below. Zeros: `HawkingRungs.zero_rest_hole` (the point `½ + iγ` solves the horizon equation of the hole of mass `½`, spin
`a² = ¼ + γ²`: an identity about the critical line, true of every point on it). Myers–Perry: `RH.SharedLink.temperature_is_plaquettes`,
`area_is_plaquettes`, `glue_plane`, `drop_limit_is_hole`, `hole_is_blind` (README "it is Yang–Mills plaquettes glued on a link").

---

## III.4 Second glimpse: the horizons live on a modular curve

**Question.** Where does the flip that swaps the horizons live?

**What you see.**
- The upper half-plane with a fine grid. The two horizons appear as two points on the imaginary axis, one high and one low.
- The modular flip happens: the whole grid swirls around one fixed point, until outside has become inside, and the two horizons
  have traded places. The unit circle is carried onto itself.
- Both horizons get a little torus attached (the elliptic curve of each point), and the two tori turn out to be the same shape,
  with the same j-number. They're one point of the modular curve.
- The prime's own hole gets a second flip, Fricke's, and its inner horizon sits exactly at that flip's fixed point.
- The dial goes past the edge: the two points slide off the axis onto the unit circle.
- Then the big reveal. The flip and the unit shift repeat over and over, and copies of one curved triangle tile the whole
  half-plane, shrinking toward the edge in an endless lacework.
- The tiling folds up: the triangle's sides glue together and the half-plane rolls up into a surface, the modular curve (a sphere
  with a cusp). For the K3 family studied in the tree, the group that matters has 96 tiles. They glue into a surface with three
  handles, shown turning in 3D.

**Voice.** "Put each horizon on the upper half of the complex plane, one high and one low. Now apply the modular flip. The whole
plane swirls around one point until the outside is inside, and the two horizons trade places. And look: the two horizons aren't
just two points. Each one is the shape of a torus, a doughnut, and the two doughnuts are exactly the same shape. The hole's two
horizons are one point of a famous space, the modular curve. For the hole of the prime itself, the inner horizon sits exactly at
the fixed point of a second flip named after Fricke. And when the hole spins past its limit, the horizons slide onto the unit
circle. Now keep flipping and shifting, and one curved triangle copies itself across the whole plane. Fold the copies back up and
glue the edges, and the plane rolls into a surface: that's the modular curve. Change which flips you allow and you get other
surfaces. For a family of K3 surfaces in the tree, the right group has ninety-six tiles, and they roll up into a surface with three
handles."

**So what.** That curved triangle, cut in half, is a billiard table, and something very physical bounces on it. III.5.

**Notes.** `HoleComplexTime.flip_swaps_horizons`; `same_curve` (the two horizons' curves have the same `j`); `rung_fricke`;
`horizon_wall`. The tessellation and the modular curve `ℍ/PSL₂(ℤ)` (sphere with a cusp): classical. K3 family: period group
`C_ns(24) ∪ σC_ns(24)`, 96 elements mod 24 (`GrassmannCluster.PeriodGroup`, `cartan_sl2_card`); "index 96, genus 3, 4 cusps, 16
elliptic points of order 2" is from the rank-33 notes (not a Lean theorem; the drawing is a genus-3 surface).

---

## III.5 Third glimpse: the early universe plays billiards, and the primes are a gas

**Question.** What bounces on the table, and what are its notes?

**What you see.**
- Half of one tile becomes a billiard table. A ball bounces off its three walls. Then the reflections are unfolded: the ball keeps
  going into the mirror tiles, and the zigzag becomes one smooth arc through the lacework.
- Title card: "a universe near its Big Bang". The ball's position is the shape of space, stretching differently in three
  directions.
- Turok's universe: two sheets meeting at the Big Bang, mirror images of each other. The swap of the two sheets is drawn as the same
  flip as the horizon swap and as the swap of the two roots, three pictures in a row morphing into one.
- The ball becomes a wave: the table's lowest standing wave, computed, then copied across the whole tiling like a kaleidoscope.
  Its notes line up on a vertical line marked ½.
- From one point, three special neighbours (for the prime two) light up, then their neighbours, a branching tree. Averaging the
  wave over the neighbours gives a dial setting. For this wave the dial lands inside the edge, and its roots sit on the circle.
- Hartnoll and Yang's primon gas. Each prime becomes an energy level with particles of charge plus and minus. The dial's angle becomes a
  chemical potential, and inside the edge it turns imaginary. At the pole of zeta, the light particles all pile into one state
  (condensation).

**Voice.** "Cut one tile in half and you have a billiard table. A ball on it bounces forever, and if you unfold the bounces into the
neighbouring tiles, its path is one smooth arc. That table isn't a toy. Follow Einstein's equations for a universe that stretches
differently in different directions back toward its Big Bang, and the shape of that universe moves exactly like this ball. Neil
Turok and Latham Boyle picture the Big Bang as a mirror between two sheets of the universe, and swapping the sheets is the very same
flip that swaps the horizons and the roots. Now make the ball quantum: it becomes a wave, and the table plays notes. Here's the
lowest, and since the table tiles the plane, so does the wave. Every note sits on the line of one half. And each note has a second
symmetry. From any point there are special neighbours, one more than the prime, and averaging the wave over them gives a dial
setting, so every note hands us a quadratic, and a black hole, for every prime. Ramanujan's conjecture says every one of those dials
lands inside the edge; for these waves, that is still open. Sean Hartnoll and Ming Yang saw that the quantum version of this
billiard, near the end of time, turns the primes into a gas: each prime an energy level, with charged particles. In that gas,
Ramanujan's edge is where the charge's chemical potential turns imaginary, and the pole of the zeta function is a condensation,
all the light piling into one state."

**So what.** The table's points are shapes of lattices. What does the space of *all* lattices look like? III.6, where it gets strange.

**Notes.** Billiard from Einstein's vacuum equations (Bianchi IX): `GravityLaw.Root.RootI`; ergodic flow; unfolding is classical.
Turok: `turok_swap_is_inversion` (the sheet swap `m ↔ 1/m` is the inversion), README dictionary row `s ↦ 1 − s`. Waves: computed by
Hejhal's method (`scripts/explainer/maass.py`); every Hecke wave has `Re s = ½` (`HeckeWave.half`); Hecke neighbours `p + 1`;
Ramanujan–Petersson open (`rp_iff_circle`). Hartnoll–Yang: "The Conformal Primon Gas at the End of Time" (Sean A. Hartnoll, Ming Yang, 2025): BKL dynamics as a particle in
half the modular domain, quantised to a primon gas; in the tree `ChemicalPotential.ramanujan_iff_imaginary`, `potential_temps`,
`photon_condenses` (README "And it has a charge and a chemical potential").

---

## III.6 The space of all lattices is the outside of a knot

**Question.** What shape is the space of all lattices, and where do E8 and the Grassmannian come from?

**What you see.**
- A lattice in the plane shears and stretches, and a dot walks around the table recording its shape.
- All lattices at once: the three-sphere, shown as all of space plus a point at infinity, with a trefoil knot drilled out of it.
  The lattices fill everything but the knot.
- The knot is the curve where y squared equals x cubed. Change the power: the trefoil morphs into three linked circles, then into
  tighter torus knots. These are computed: each one is that curve on the three-sphere, projected.
- Around each knot, space falls into surfaces fanned like the pages of a book around its spine (the Milnor fibration). The pages
  rotate around the knot. Loops drawn on one page link with each other when pushed off, and their linking pattern is drawn as a
  Dynkin diagram: A2 (the hexagonal lattice), D4, E6, then E8 at the fourth rung.
- At the fourth rung the space itself is Poincaré's homology sphere: a dodecahedron with opposite faces glued with a twist,
  rotating.
- The same ladder appears in a different place: the Grassmannian, the arena of Nima Arkani-Hamed's positive geometry. Its
  2-by-b grids of arrows morph into the Dynkin diagrams. An associahedron (the polytope of particle scattering) rotates in 3D, and
  its faces light up and add into the moments of the Hecke gap.

**Voice.** "Every lattice in the plane has a shape, and the shapes are the points of our table. Now take every lattice at once,
every shape and every rotation. That's a three-dimensional space, and a classical theorem says exactly what it is: the
three-sphere with a trefoil knot drilled out. The knot traces the curve where y squared equals x cubed. Change the powers and the
knot winds tighter, rung by rung. Around each knot, space comes apart into surfaces, fanned like the pages of a book around its
spine. On each page there are loops, and the way they link with each other is a lattice. At the first rung it's the hexagonal
lattice, then D four, E six, and at the fourth rung E eight, the same E eight that one bit built back in III.1. There, the whole
space is Poincaré's homology sphere, made from a dodecahedron. Here's the twist: the tree proves that the same ladder of lattices
comes out of the Grassmannian, the space Nima Arkani-Hamed uses to compute how particles scatter. And the Euler product of the
primes, the thing that defines zeta, unfolds as an alternating sum over Grassmannians too. The faces of the associahedron, the
shape of tree-level scattering, add up to the moments of the very same gap."

**So what.** The one number that matters is that gap. III.7 measures it, in gauge theory.

**Notes.** Shapes of lattices = points of `ℍ/PSL₂(ℤ)`: classical. `SL₂(ℝ)/SL₂(ℤ) ≅ S³ ∖ trefoil` (Milnor, *Introduction to
algebraic K-theory*): classical, not in the tree. Links of `x³ + y^{b+1}` drawn from the definition (as in the gallery's "chain");
Milnor fibration, Poincaré sphere as the link of `z² + x³ + y⁵`: classical. Ladder lattices: `GrassmannCluster.milnor_ladder`,
`milnor_icosian`, `ladder_step`. Euler product over Grassmannians: `eulerDet_eq_sum_trace_compound`; associahedron:
`PositiveGeometry.faces_weight_eq_moment` (faces weighted by `(q − 1)^{dim}` give the moments of the Hecke gap under Sato–Tate).
The amplituhedron is a definition in the tree (`PositiveGeometry.amplituhedron`); the claimed `m = 4` proof does not prove it.

---

## III.7 The gap, the gauge theory, and strings

**Question.** How hard does each step push away from balance, and what does that have to do with the strong force?

**What you see.**
- A network of lattices, with one state glowing evenly over all of them (the vacuum), and every other pattern shrinking a little at
  each step. The shrink rate is drawn as a gauge.
- The same gauge appears in three places at once: the two lattices of dimension sixteen; the supersingular curves at a prime; and
  a four-dimensional Yang–Mills lattice, where the gauge is the mass gap. It is green at strong coupling and drawn as a question
  mark at weak coupling.
- A step drawn as a Lorentz boost: points slide along hyperbolas in one extra plane. The two sixteen-dimensional lattices, which
  look different, merge into a single lattice in eighteen dimensions, and Leech and its rooted cousin merge in twenty-six. The
  dimensions 10, 18 and 26 are flagged as string theory's.
- The early-universe gauge: positive vacuum energy and the line of one half are drawn as the same condition.

**Voice.** "On this network of lattices, one state is untouched by every step: the even spread over all of them. Call it the
vacuum, or light. Everything else shrinks a little at every step, and how much it shrinks is the one number that matters. It's
the gap. For the two lattices in sixteen dimensions the tree computes it exactly, at every prime. For curves over finite fields
it's Ramanujan's bound. And in Yang–Mills theory it's the mass gap, which the tree proves at strong coupling and which is still
open at the weak coupling of the real world. One more surprise: each step is secretly a Lorentz boost, special relativity in one
extra plane. So the two sixteen-dimensional lattices, which look different, are one lattice in eighteen dimensions, and the Leech
lattice joins its cousin in twenty-six: the dimensions where string theory lives. Even the sign of the vacuum energy shows up: for
the M-theory potential in the tree, a positive cosmological constant is the same condition as the line of one half."

**So what.** Put it all together. III.8.

**Notes.** Vacuum and gap: `D16Rung.massGap_lattices_691` (with `wittRank16`), Ramanujan for the supersingular step
(`FltInputs.ramanujan_every_level`, with integrality hypotheses), Wilson transfer operator gap for `β ≤ 1/160`
(`TransferOperator.uniformGap_small`); weak coupling open (`UniformGap`, README "What is open"). Boost: `D16Rung.map_nbrIso`,
`e8e8_d16_one_lattice`, `leech_one_lattice`, `e8_plane`. Vacuum energy: `HartnollTurokVacuum.vacuum_selberg`,
`exists_deSitter_minimum` (README claim 5; "this is why the vacuum energy is positive" is a claim, not a theorem).

---

## III.8 One mechanism

**What you see.** The pictures of every act fly back in and collapse into a single glowing quadratic with its circle: the price
and the seesaw, the turning lattice, the circle at ½, the merging horizons, the swirling flip and the tiling, the billiard and its
kaleidoscope wave, the knot and its pages, the boosted lattices. Around it four words appear: *one object, one flip, one rapidity,
one balance*. Then the open questions, as dim lights: Ramanujan for the notes of the table; the Yang–Mills gap at weak coupling;
Lindenstrauss's even spreading, written out in full; the coupling that has to run with scale; what lies beyond twenty-four
dimensions; Navier–Stokes, claimed and waiting to be checked.

**Voice.** "So, back to the question: are these proofs secretly one proof? Here's the picture the tree builds. One object: a
lattice changed at a prime, which carries one quadratic per prime, and that quadratic is also a black hole. One flip that swaps
its two roots, whose mirror is one half: the coldest black hole, the wall of the table, the line where every note sits. One balance
over every prime and infinity, which the big proofs all close with. The problems overlap because they're questions about the same
object, and the physics isn't borrowed. Black holes, the bouncing early universe, Yang–Mills plaquettes and string dimensions are
that object seen from different sides. What's still open is exactly where the picture says to look: whether every note of the table
stays inside the edge, whether the gap survives at weak coupling, and what lives beyond twenty-four dimensions."

**Notes.** README "The mathematics" and big picture §1 (the four hubs and the one-sentence summary). "The proofs are one proof" is
README claim 6, stated there as a claim: four of six closing steps are written as the degree balance; no single theorem has all six
as instances yet. The closing sentence of the voice is worded as the tree's picture, not as a theorem.

---

## Production

- **Tool:** Manim (the library 3Blue1Brown's videos are made with), for the morphs, the grid warps, the tiling, the 3D knots and
  surfaces. It is not installed here. It needs `pip install manim` (into its own virtual environment) and TeX's `dvisvgm` for
  formulas (`tlmgr install dvisvgm`; basic TeX is already here). The computed pieces carry over from `scripts/explainer/`: Hejhal's
  waves (`maass.py`), the billiard, the Hecke points, the knots (`ladder_scene.py`).
- **Voice:** the Mac voice used so far, or a better one if you have one. Captions stay.
- **Colour:** dark background, one hue per idea (the roots and their circle, the horizons, the tiling, the lattice), consistent
  across acts.
- **Length:** Part I about 9 minutes, Part II about 12, Part III about 16. Each part is its own video.
