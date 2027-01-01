#!/usr/bin/env python3
"""scripts/viewer_nav.py — the one frame of every page of dag/viewer: its menu, the strip at its top, the links at its foot, one page width.

SECTIONS below is the one list of pages: section, page, title, kind, and one line saying what the page holds, what is proved and what is open.
From it every page gets
  - the Pages menu, grouped by section, inside `<details><summary>Pages ▾</summary><nav …>…</nav></details>`;
  - a strip at the top of its text: the way back to the overview, the section, the kind of page, and the line;
  - at its foot, the page before and the page after in its section;
and overviewview.py draws the site's contents from the same list. The kinds are
  now      about what the tree proves today; kept current;
  picture  objects drawn from their definitions; the theorems beside them are cited;
  record   what was found on the dates it names; its statuses are of that date, and the line says what has changed since.

THE TEMPLATE of a subject page (scripts/notepage.py writes them; hodgeview.py is the pattern to copy), in this order:
  1. the question, in ordinary words, with what is proved and what is not in a marked box;
  2. the statement: the Lean definitions copied from the files on every run, each term explained beside them;
  3. the pictures, each computed in the page from the definitions, each with the theorem it shows;
  4. what follows from it, and what it shares with the other pages;
  5. what is missing;
  6. the theorems on the page, with the words of their Lean files; every one on the three standard axioms, or the generator stops.

This script writes only what is named above and three blocks of its own: `#vnav-css` before `</head>`, `#vnav-top` and `#vnav-foot`, and
`#vnav-js` before `</body>`. Run it after any generator: `/usr/bin/python3 scripts/viewer_nav.py`. A new page is added to SECTIONS; a page
not listed there, or listed and missing, stops the script.

2026-12-27 (Tom: "can you make sure the nav is all good"): the menu stays inside the window, in three columns, or one column that scrolls on a
narrow screen. 2026-12-28 (Tom: "I like the style but pick a comprehnsive template and ensure its good"): the sections, the strip and the foot.
No library."""
import glob, html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIEW = os.path.join(ROOT, 'dag', 'viewer')

RH_CLOSED = 'The Riemann hypothesis was still open in this tree when it was written; it was closed on 13 December 2026.'
with open(os.path.join(ROOT, 'dag', 'routes.jsonl'), 'rb') as _f:                        # one line to a statement of the graph
    STATEMENTS = sum(1 for _l in _f if _l.strip())
SECTIONS = [
    ('start', 'Start here', 'What the project is, and the ways into it.', [
        ('story.html', 'The whole story', 'now', 'The project as one story, for somebody who has never seen it: one dial with four pictures on it, fifteen dials, the primes, a universe, nine questions about matter, the edge of the map, and what is still missing. Live.'),
        ('overview.html', 'Overview', 'now', 'What is proved, what is open, every page of the site, and how the parts fit together.'),
        ('film.html', 'The film', 'picture', 'The project told in five animated parts, just under two hours. Finished on 26 December 2026; what came later is not in it.'),
        ('gallery.html', 'The gallery', 'picture', 'Each picture is computed in your browser from the definitions its caption names, and rests on theorems with only the standard axioms.'),
        ('notebook.html', 'Notebook', 'now', 'The running record, section by section, beside the Lean statements it quotes, with live figures.'),
        ('state.html', 'The state map', 'now', 'The project’s working map, <span class="mono">dag/STATE.md</span>, word for word. Its first section and the rows of §5 are current; §§1, 3, 4 and 7 to 10 are the history of the Riemann hypothesis.'),
    ]),
    ('nine', 'Nine questions', 'The thesis, chapter by chapter, each told as one story with live pictures: one network, and what it says about the world.', [
        ('thesis4.html', '4. What is space made of?', 'now', 'The chapter as one story, in six steps. <b>Proved:</b> a hole spinning equally in every plane at its fastest has size over spin 1/√(d − 3), which is 1/(φ + 1/φ) exactly in eight dimensions; the 240 roots of E₈ are fifteen frames of sixteen, with no neighbour in its own frame and four in each other; the jitterbug’s nearest neighbours change over at 1/φ; the fold has two lengths, a factor φ apart; the golden pair of tones at 23, 67, 107 and 167, still there on the core of twelve. <b>The chapter’s idea:</b> that these are one thing, and the thing is space.'),
        ('chapter5.html', '5. Why does anything move?', 'now', 'The chapter as one story. <b>Proved:</b> the law 3 − B is the sum of the differences between neighbours; fifteen notes, two of them golden, on the two pairs Frobenius swaps; at every prime level all notes but the stillness lie between √2 − 1 and √2 + 1; Dirac’s operator on curves and roads is its square root. <b>The chapter’s readings:</b> that the stillness is light and the gap is weight. Live: lift a curve, play its notes, change the road between the twins, grow the net, stop it when it is flat.'),
        ('thesis6.html', '6. Why 137?', 'now', 'The chapter as one story. <b>Proved:</b> 144 steps of size 64 lead a curve of the 167 network back to itself, and 144 − 7 = 137; the number that answers for itself when the fifteen tones are added is one, 137.03186702…, of degree exactly 16; eight conditions on eight digits in base 240 have one solution, and with it the number is 137.035999083999997850…; SL₂(ℤ) made commutative is a clock of twelve hours. <b>Open:</b> why each invariant stands at its corner. Live: count the ways home, ask the number, light eight lamps, turn the clock.'),
        ('chapter7.html', '7. What makes things heavy?', 'now', 'The chapter as one story. <b>Proved:</b> only light stands still between steps 2 and 3; the golden wave stops short by exact amounts; what it leaves over at 197, 263 and 349; the trips 4, 50, 34. <b>The chapter’s readings:</b> that this is mass, and 34 × 54 the proton. Live: hands, a door, a ladder, trips, a test for luck.'),
        ('chapter8.html', '8. Why these forces?', 'now', 'The chapter as one story. <b>Proved:</b> the octonions’ small turns that fix e₇ are su(3); three copies of one family among E₈’s 240 roots; its four sums vanish. <b>The chapter’s readings:</b> that the fixed direction is time and the three pairs colours. Live: turn, multiply, hold, take one away.'),
        ('thesis9.html', '9. How strong is the strong force?', 'now', 'The whole chapter, section by section. <b>Proved:</b> Deligne’s floor (√q − 1)² is the exact infimum of the gaps over the supersingular tower and, over q + 1, the AdS black-hole window; the surface gap and the joint floor; tiling and AdS pick the primes 2 and 3; a prime certifies at most log cosh η<sub>q</sub> per lattice step, and on a block the root sits at q = 2, AdS₅; the AdS₅ thermal numbers. <b>Numbers:</b> against the large-N lattice the T⁻² tail is twice too big. <b>Open:</b> the gap of Yang–Mills at weak coupling, the way back from 11/25.'),
        ('chapter10.html', '10. Where does the line on the mug come from?', 'now', 'The chapter as one story. <b>Proved:</b> the hop is Dirac’s equation, with light and colour on turning roads; the crystal’s flaw is at most a²k⁴/8; round trips give Maxwell’s energy; only light is massless. <b>Put in:</b> Dirac’s matrices, the cost of a round trip, the network in each cell. Live: race, ripple, spin the dials, pluck, ring.'),
        ('thesis11.html', '11. What happens when you look?', 'now', '<b>Proved:</b> the measurement is Frobenius, trivial exactly at the Monster’s primes; the golden qubit, its Bell pair and its uncertainty circle; one power of 2 up is the Galois swap; the hole’s boost share passes ½ exactly where the confined phase loses its well. <b>Reading:</b> the hop as the Hamiltonian, and the muon’s decay as the cooling branch. <b>Not here:</b> which outcome a measurement gives.'),
        ('thesis12.html', '12. What is gravity?', 'now', 'The chapter as one story. <b>Proved:</b> on the golden rung n a twist of the cell is softer than a squeeze by φ²ⁿ; the mirror of the 167 table turns over the golden pair and nothing else; seven of its tones can never condense; with a stiff push put in, a universe of dust turns back at one size, and a lopsided one only if the push beats a third of its square. <b>The chapter’s readings:</b> that squeezing is gravity, twisting light, and the push the seven’s. Live: twist and squeeze, look in the mirror, turn up the coupling, run the universe back.'),
    ]),
    ('numbers', 'Numbers', 'The primes, the zeta function, elliptic curves and the networks: what is proved, and what hangs on it.', [
        ('themap.html', 'The map between two geometries', 'now', 'From the loops of constantterm/gln’s flow on the integers to the tree’s lattices. <b>Proved, no hypothesis:</b> the groups x R ⊂ ℝ, stretched in time, close into loops exactly at ℤ[1/p], with length log p, and the product over the loops is ζ; a lattice has a place on every loop, and a leg of the shtuka at p is one full turn; the orbit of ℤ is a line over all the loops at once, and the zeros of ζ are the poles less the infinite place less its returns; on constantterm/gln’s accepted flow, whose time is the line’s, the zeros are its notes, counted with multiplicity, and that equality is the trace formula of the line; and on one space, the functions on the points of the flow, the loops are the Euler factors of the line’s function and the zeros, trivial ones included, are exactly the notes it loses; and with the proved Riemann hypothesis the Weil form is the squared norm of a Hilbert space, positive definite on windows, on which a unitary flow has exactly the zeros as eigenvalues; the windows are dense in its mirror-symmetric part, not in all of it, and with the flow they are dense in all of it; and the flow is the translation of the line, acting on all test functions, whose squared length is the Weil distribution of the function’s overlap with itself: poles, less the primes, plus the infinite place; so one space carries both sides: on the test functions of the line of ℤ, one length is the sum over the notes of its translation and the poles, less the returns of the line to its loops, plus the infinite place. <b>Proved, with their loops as the hypothesis:</b> the map is one to one, keeps time and is forced. <b>Open:</b> the rest of their curve; a wave carried by the map.'),
        ('integers.html', 'Meet the integers', 'now', 'The integers as a flow whose loops are the primes and whose notes are the zeros. <b>Proved, no hypothesis:</b> the length where two pieces of them meet is the Euler characteristic of the tree’s surface, polarised. <b>With the loops as a hypothesis:</b> the shtuka’s degree is the length of the loops at its legs. <b>Proved on constantterm/gln’s accepted theorems:</b> several waves are a sheet of independent plaquettes with the area law; with Loeffler’s published form, the primes of ℚ(√−7) fill SU(3). <b>Open:</b> a map between the two geometries; SU(N) for N ≥ 4; four dimensions.'),
        ('surfacewave.html', 'The wave on the modular surface', 'now', '<b>Proved:</b> the even sound of the space of lattices taken apart into the constants, the cusp forms and one copy of L²(ℝ₊) where the Laplacian is ¼ + t²; the wave equation there, the wave group as a plain shift, the echo φ(½ + it) between what comes in and what goes out, and Lax and Phillips’ theorem: the tones of what is left are exactly the zeros of ζ, halved; their rate is half the inner-horizon depth of the photon rung’s Kerr hole, no two tones are at right angles, and the 167 network with Serre’s ray as its horn has the same theorem with its echo. That an even cusp form exists is Selberg’s published theorem, cited by name. <b>Open:</b> the Laplacian on all of the continuous part, and the tones as a basis.'),
        ('jl167.html', 'Fifteen curves, fourteen waves', 'now', 'Jacquet–Langlands at 167. <b>Proved, no hypothesis:</b> the fifteen supersingular curves at 167, joined by the steps at every prime, have fourteen patterns that keep their shape at all of them, and each is one modular form of level 167, with the same number at every prime q ≠ 167; so the characteristic polynomial of the step is that of Hecke’s operator times X − (q + 1). Live: paint the curves and take steps, the numbers of the forms against the network’s at 25 primes, and why one prime is not enough to know who is whose. And thirteen patterns live on the links alone, six currents and seven tensions, as many and with the same signs as the new forms of level 334. <b>Not here:</b> that those patterns are the forms, one by one; the same with multiplicities at other levels.'),
        ('turntable.html', 'Every L-function on one turntable', 'now', '<b>Proved:</b> at each level N one unitary flow, with a clock for one handle and the numbers prime to N for the other, whose joint turnings are exactly the zeros of every Dirichlet L-function of that level; a mirror pairs the space of χ with that of χ̄. Live: a dial for each zero, both handles to turn, and a hidden dial to name. <b>Not here:</b> multiplicities; the passage from one level to another.'),
        ('balance.html', 'The balance that never goes negative', 'now', 'One length, weighed on two sides. <b>Proved, with RH:</b> two poles, less the primes, less the place at infinity, is a sum of squares over the zeros of ζ. <b>No hypothesis:</b> the log counts of two combs, one stretched and one squeezed, differ by exactly −t, which is Riemann–Roch along the flow; and far out the primes add up like a ruler. Live: shape a bump and try to tip it below zero.'),
        ('shortsteps.html', 'Every zero from one short step', 'now', 'Walk along the primes in steps too short to reach one, and count what you land on after exactly n steps. <b>Proved, no hypothesis:</b> the count is μⁿ + νⁿ − Σ Â(ρ)ⁿ over the zeros of ζ, the shape of a point count on a curve; and for a step as short as you like, well chosen, the counts from the second on give the number of every zero, with its multiplicity. Live: both sides of the law computed apart, and the first zero heard in the counts alone. <b>Not here:</b> the zeros themselves from their numbers; other L-functions.'),
        ('weilgap.html', 'The Weil form in a box', 'now', '<b>Proved:</b> with RH, Weil’s form on windows of the box [−L, L] has a positive bottom in every box, never rising as the box grows, tending to zero, at most C x² e^{−πx/(2e⁶)}; what gaps the box is the count of distinct zeros (Zeta23’s Theorem A). <b>Open:</b> a lower bound on the size of the gap, its sharp constant.'),
        ('primongas.html', 'The primon gas right of the line', 'now', '<b>Proved:</b> with RH, the renormalised Euler products ∏(1 − p^{−s}) e^{E_N(s)} converge on Re s > ½ to a function with no zero, the record’s deep RH for ζ; the bosonic and fermionic primon gases have a thermodynamic limit there; for every nontrivial Dirichlet character the bare Euler product tends to L(s, χ), no counterterm. On the line, deep RH is exactly Conrad’s ψ₀(χ, x) = o(√x log x), proved for almost every x and on average at every height, from a truncated explicit formula proved here. <b>Open:</b> deep RH on the line for every x.'),
        ('shtuka.html', 'The shtuka over ℚ', 'now', '<b>Proved:</b> the candidate definition is met, with nothing assumed, at ranks 2, 4 and 8. <b>Open:</b> one object at every rank. At rank 16 every field of the picture on constantterm/gln and Chenevier–Lannes’s published count, with Lehmer entering only the phases of Δ; at rank 24 the Frobenius equation on gln, Weissauer and Chenevier–Lannes; at rank 32 every system the theta series sees, the Siegel side left.'),
        ('bsd.html', 'Birch and Swinnerton-Dyer', 'now', '<b>Proved</b> (OpenAI’s proof, compiled here): over ℚ the order of L(E, s) at s = 1 is the rank. <b>Proved by OpenAI, build deferred here:</b> the leading coefficient and the finiteness of Ш; what follows from them is proved on their statement. <b>Open:</b> other number fields.'),
        ('tau.html', 'Ramanujan’s τ', 'now', '<b>Proved:</b> Deuring’s count of curves by trace at every p ≥ 5, Eichler–Selberg for τ(n) at every n, τ’s tower over every 𝔽<sub>pⁿ</sub> with p ≥ 5, and Ramanujan’s bound |τ(p)| ≤ 2p<sup>11/2</sup> in two halves, the tower and Weil II, that meet at the tower’s statement. <b>Left:</b> loading both halves in one Lean environment; twenty names are defined twice.'),
        ('density.html', 'Density functionals', 'now', '<b>Proved:</b> the densities at the primes determine a wave, and for an elliptic curve over ℚ their product over all the primes vanishes at the centre to order rank + 1. Each density is the one minimiser of an entropy plus an energy, and the ground state of all the primes is at σ = ½. On OpenAI’s strong Birch and Swinnerton-Dyer, whose build here is deferred, the densities fix the order of Ш. <b>Open:</b> the size of the truncated product at the centre, one logarithm beyond the Riemann hypothesis, and a ground state that locates a wave’s own zeros.'),
        ('hodge.html', 'Hodge classes', 'now', '<b>Proved:</b> on every power of one elliptic curve, in the exterior-algebra model of its cohomology, every rational Hodge class comes from divisors. Over a finite field the model’s Frobenius roots are those of the curve’s own étale H¹, through AxiomMath’s Weil conjectures, compiled here. <b>Open:</b> other varieties.'),
        ('silent.html', 'The silent primes', 'now', '<b>Proved:</b> the network of special curves at a prime has light and no wave exactly at 2, 3, 5, 7 and 13, where p − 1 divides 12; the first wave is at 11; at 2, 3 and 5 the lattice E₈ has a turn of that order that holds no vector still; and the five are the prime Coxeter numbers of the lattices of rank 24. Live: the 240 roots of E₈ turning. <b>Not here:</b> a reason why the lists agree.'),
        ('pairhole.html', 'A pair of primes as a black hole', 'now', '<b>Proved:</b> read as a Hecke hole, a pair of primes has its horizons on the primes, past Ramanujan’s edge, swapped by the inversion that makes the codes; the codes sit on the edge’s circle; the phase of Kuznetsov’s first term is the hole’s distance from extremal; five more readings of the same pair; the holes of every level, and twins as exactly the pairs whose vacuum weighs the square of the pair; the whole twin chain as one map, to E₈. <b>Open:</b> parity over ℤ, the one missing input for the twin prime conjecture, set beside the proof over 𝔽_q[t].'),
        ('collatz.html', 'The Collatz map', 'now', '<b>Proved:</b> no second loop with one or two runs of odd steps, nor with fewer than 2966 odd steps; every number up to a million reaches 1; almost every number falls. <b>Open:</b> the conjecture, in both of its halves.'),
    ]),
    ('gravity', 'Gravity', 'Universes, black holes and light: from Einstein’s equations to the quantum, and back.', [
        ('roots.html', 'Quantum gravity: Root I and Root II', 'now', '<b>Proved:</b> Root I, gravity at one point of space, 45 clauses with no hypothesis; Root II, a whole circle of points: as ħ → 0 the quantum lattices follow Einstein’s solutions, and what they follow solves the equations for the two waves; with the energy of the waves and total momentum zero, all of Einstein’s vacuum equations; on the lattice relabelled together, both halves hold for universes that cross the table’s walls. <b>Open:</b> universes that lie along a wall, and the momentum constraint for those that cross one; a fixed ħ; metrics with no symmetry.'),
        ('universelight.html', 'The light a universe needs', 'now', 'A wave that runs round a closed universe leaves a gap in it, and light fills the gap. <b>Proved, no hypothesis:</b> what the quantum lattice of Root II follows by states of bounded energy, in the table, is exactly Einstein’s equations with light as the source; the light carries the momentum that the wave lacks, and no less will do; a superposition of universes is a mixture, its phases gone; and there are exact ripples of empty space that converge to a space with a beam of light in it, their energy the light’s. Live: a ring to close, dust in a passing wave, and two universes to add. <b>Not here:</b> that the light is the ripples of the states; which universe is found.'),
        ('latticegravity.html', 'Einstein’s equation on a lattice', 'now', '<b>Proved:</b> on the lattice with 24 neighbours Regge’s equation of a link is, for weak fields, one sum over 29 lengths, and that sum is Ricci’s curvature; its waves have no range, and of the twelve lengths at a site ten are the metric and two are heavy; the 24 links are the Frobenius maps at the prime 2; Einstein’s weak equation holds on the Hurwitz quaternions of every norm. It is <b>proved</b> too that the two shapes of a gravitational wave travel at slightly different speeds on the lattice, one a little faster than light and one a little slower, apart by the one form of the eighth degree that Hurwitz’s units keep; the units allow no other form, and on the lattices of the odd norms its size is a coefficient of a modular form of weight 6, at a prime a trace of Frobenius; both waves are there on every odd rung where that number is not 0, and where the lattice has a gravitational wave the third rung has one too. And every wave that strains the lattice <b>spins in space and either grows or decays in the lattice’s time</b>, never standing still, always with a partner that does the opposite. <b>Open:</b> strong fields on the lattice, and a flow that ends in the equation.'),
        ('hartnoll.html', 'Hartnoll and Yang', 'now', '<b>Proved:</b> the billiard at a singularity, its quantum waves and their evolution. Ramanujan’s bound for those waves, their zeros on the line and Sato–Tate are proved in the accepted Lean of constantterm/gln. The classical limit is Lindenstrauss’s published theorem, not yet in Lean. <b>Open:</b> the continuum of points.'),
        ('relabel.html', 'Forget the axes', 'now', '<b>Proved, no hypothesis:</b> a torus has p + 1 covers of degree p, and a weighted rule on them whose answer does not depend on how the torus is labelled is a multiple of Hecke’s operator; gravity labels all its tori together, so its rule is Hecke’s, and it goes along with the quantum evolution. Live: weigh the covers, change the axes, and watch the sum jump until the weights are equal.'),
        ('onepast.html', 'Two universes, one past', 'now', '<b>Proved, no hypothesis:</b> flat space and a space with a gravitational wave on its way are both solutions of Einstein’s vacuum equations everywhere, and are the same in all of an observer’s past; they part when the wave arrives. With all of space known, the change of curvature in time is fixed. Live: drag yourself through space and time beside two rings of dust, and bet which universe has the wave.'),
        ('lastlight.html', 'The last light of a black hole', 'now', '<b>Proved, no hypothesis:</b> light from a body that falls into a spinning hole comes later and later, by (1/κ) log(1/ε) from the distance ε outside, and goes round with the horizon; the two rates together give back the mass and the spin; flashes scaled at the edge arrive as even ticks. Live: drop a lamp, hide a hole and read it from its light, and the tick of each prime’s hole. <b>Not here:</b> a hole that is still forming, which is OpenAI’s theorem; rays in other directions.'),
        ('carter.html', 'Carter’s constant', 'now', '<b>Proved:</b> the fourth constant of a body round a spinning hole, on the full Kerr metric with mass and spin: constant along every geodesic, from the hole’s twistor (Walker and Penrose), a product over the hole’s two light directions; Dirac’s electron round the hole separates with the same twistor, its constant is the square root of Carter’s, and its values at every spin are named by the whole numbers and never touch. Joined: Carter’s constant enters the radial motion multiplied by Hecke’s quadratic, through the distances to the two horizons at half the Frobenius roots; the electron’s values without spin are the exponents at infinity of the forms of odd weight. <b>Open:</b> the scalar wave, whose values would carry Δ’s weights; Harish-Chandra’s matching in Lean.'),
        ('racket.html', 'The tennis racket', 'now', '<b>Proved:</b> a free spinning body is a Frey curve A + B = C with one number to each axis, and a spin is steady about the middle axis exactly as the curve’s two branches cross; at infinitely many primes Frobenius gives +1 to the axis that flips and −1 to the two that do not; every bounce of a closed universe near its singularity is such a flip, and the whole row of them is Euclid’s algorithm, its squares filling a rectangle. Two round tops coupled spin to spin are the controlled half-turn, the gate of a quantum circuit, and the same coupling at a real temperature is Lee and Yang’s two-spin magnet; a racket coupled to a top reverses its push at every flip, and a partner that spins fast enough stops the flip. Live: a racket to throw, and tops to couple. <b>Not here:</b> the universe at a finite time.'),
        ('gaugeuniverse.html', 'A universe filled with an SU(2) field', 'now', '<b>Proved:</b> the radiation of a closed universe is a classical SU(2) field, a ball in a double well, near every moment and at every coupling; Yang–Mills on the moving space and Einstein’s equations together are three ordinary equations, and the ball’s own is Friedmann’s. Live: the universe and the ball. <b>Not here:</b> the quantum field, and its gap.'),
        ('limits.html', 'Where the equations give out', 'now', 'Cosmic censorship, a hole in a growing universe, six bodies and a fluid. <b>OpenAI’s theorems, named here:</b> weak and strong censorship fail in vacuum; six or more bodies can fly to infinity in a finite time; Navier–Stokes breaks down at every viscosity. <b>Proved here:</b> their curvature is this tree’s, and their collapse is not the failure of a hole spun too fast; with Λ > 0 a hole fits only if 27M²H² < 1, and it is hotter than its universe; Newton’s equations have one solution from each start.'),
        ('flip.html', 'The flip and the two hands of light', 'now', '<b>Proved:</b> light led round a spinning hole has exactly two speeds, at every latitude; at the horizon they are one, and between the horizons they are −z and −z̄, z the shape of the hole’s torus, which is what the lattice of quantum gravity carries at each point. On the rim they are the spin’s speed with light’s own added by Einstein’s rule, forward and backward; the ergosphere, light’s two orbits and the horizon are read off that one pair, and its mean is the turn of the plaquette. The flip z ↦ −1/z is a spin with the values ±½: a quantum ring with the flip in it has its energy in whole flips of h/2 times their rate, a half spin for every quantum and a higher vacuum, and the hole splits its lowest pair by the drag of space. Most of it is known physics, proved here in Lean and joined. <b>Open:</b> the quantum lattice on a piece of the hole, and any correction it makes to the two speeds.'),
        ('flux.html', 'The flux and the golden ladder', 'now', '<b>Proved:</b> a ring of N springs carrying the flux g costs exactly d(p, g·p)²/N; a twist can be let go of; the cheapest flux that cannot is the half loop (1, 1; 1, 0), at (2 log φ)²/N, and the golden black hole of rung r is r turns of it; as a quantum ring its lowest energy is at least N/4 + ε(2r log φ)²/N, at the right rate; with a term that changes the flux, turns appear and vanish, and one mirror takes any number of them to flat at no cost to the springs; a gravitational wave carries them and does not change them; if each spring takes the nearest image of its neighbour, no turn is left, unless each point knows both its hand and its three axes; those match all the way round only for multiples of 6 turns, so not for 107. <b>Open:</b> whether points of space carry those marks, and why a hole should carry a flux.'),
        ('heat.html', 'Time fixes heat', 'now', '<b>Proved, no hypothesis:</b> a system in balance with its own clock at the step β is in the thermal state at 1/β and in no other; gravity’s quantum lattice has one at every temperature, and the gas of the primes only below 1, where its sum is ζ. Meetings that keep the energy leave each prime a temperature of its own. Infinitely many of gravity’s levels have a twin, so counting levels does not show that it is warm. Live: drag the weights and put them in step, warm the primes until they melt, and let two numbers meet.'),
        ('hysteresis.html', 'Hysteresis and condensation', 'now', '<b>Proved:</b> the width of a black hole’s hysteresis loop is the floor of a network’s spectral gap, and no eigenvalue lies inside it: Ramanujan’s bound at every prime level, and the Riemann hypothesis on the ladder. <b>Not here:</b> the motion through the loop.'),
        ('turok.html', 'Boyle and Turok', 'now', '<b>Proved:</b> the classical background of their universe, from Einstein’s equations, when its two sheets are twisted, its gravitational entropy with a first law, and the entropy of its radiation, which decides whether it turns back. <b>Not in Lean:</b> that the entropy counts states; the full quantum theory of its fields.'),
        ('penrose.html', 'Penrose', 'now', '<b>Proved:</b> theorems about eight of his ideas. <b>Hypotheses, not claims:</b> that gravity collapses the wavefunction, and that our universe followed another.'),
    ]),
    ('forces', 'The forces', 'The mass gap, and the shapes behind particles.', [
        ('yangmills.html', 'The Yang–Mills gap', 'now', '<b>Proved:</b> a mass gap on the four-dimensional lattice, the same for every large volume: SU(2) up to β = 11/25, SU(3) below 9/40, every SU(N) with N ≥ 4 below N²/40, each with its one box, because the curvature of the group beats the pull of the action; and the area law for every SU(N) below N²/24. At weak coupling, a gap for SU(2) on a small torus with a unit of flux, for SU(2) with one colour held, and for the blocked theory from every coupling. ’t Hooft’s duality for SU(2). <b>Open:</b> the full lattice at weak coupling, and with it the continuum: one box whose side grows with β.'),
        ('plaquette.html', 'A prime is a plaquette', 'now', '<b>Proved, no hypothesis:</b> read as a plaquette of SU(2), a prime has a weight of its own; going round it n times is a sheet of n squares, in every spin, so its loops obey the area law with string tension ½ log q and no coupling to tune; the network in which every point has q + 1 neighbours is the prime with a sign forgotten. Live: random turns multiplied in the page against the law. <b>Two dimensions only:</b> nothing here about the mass gap.'),
        ('strings.html', 'Strings and M-theory', 'now', '<b>Proved:</b> theorems about the lattices and the potential that string theory uses. <b>Not in the tree:</b> the strings themselves.'),
        ('arkanihamed.html', 'Arkani-Hamed', 'now', '<b>Proved:</b> a point of the amplituhedron has exactly k sign flips wherever none of its brackets is zero, so his k is a Morse index; on zeros of L-functions the flips are a binary word that marks the gaps holding a root of the window’s polynomial, for m = 2 and m = 4; the Gamma measure of the Kerr factor, |Γ(n/4 + it/2)|² at every rank, is a positive point of the shape through the Gauss nodes of its tower, and its code reads k; the loops of his four-particle amplitude are points of space-time, and his u variables sit on every triangulation. <b>Open:</b> any link from the shapes to a theory of particles.'),
        ('amplituhedron.html', 'The amplituhedron', 'now', '<b>Proved:</b> the shapes, their dimensions and faces, and the wavefunction of every tree diagram. <b>Open:</b> the form of the amplituhedron beyond polygons, and its link to the theory.'),
    ]),
    ('full', 'The chapters in full', 'For the nine questions: every section of a chapter, and the details behind one answer.', [
        ('runaway.html', 'Fifteen prisoners and a runaway', 'now', 'The inverse fine-structure constant from the network at 167 (thesis chapter 6). <b>Proved, no hypothesis:</b> of the sixteen roots of the network’s equation fifteen are held one in each gap between its tones, whatever the pull, and one is free; it stands at 137.03186702…, of degree exactly 16, and with the chapter’s table of corners at 137.035999083999997850…. Live: pull on the cage. <b>Open:</b> which invariant sits at which corner.'),
        ('quarks.html', 'The quarks of chapter 7', 'now', 'The quarks of chapter 7 on the Lean, with every pair placed on one axis by its share of the Ramanujan bound. <b>Proved:</b> each pair of Miller planes of B₂(167) is a type-A Dynkin forest with edges 2cos(π/h); the golden newform lives on the one A₄, with Hecke values at 3, 5, 7 and shares a²/4q inside MassRule’s light cones; one Satake pair never condenses and sits stably off the critical line at depth sin²θ, the photon overshoots by tan² of the Wick angle; the Higgs mass of a Frobenius turn is four times the depth; the top over the Higgs is the exponent pair pairSum φ (2/3) = φ^(2/3) + φ^(1/3), off the line, its Higgs mass negative; E₈’s triality projection keeps 2/3 of 108 roots in time; the ternary Golay code and the tetracode are perfect. <b>Speculative:</b> the golden shares as m_u/m_d, m_d/m_s, m_b/m_c and |V_us| (null-tested); charm near (24/7)²; the top as the Higgs through the time cone, m_t = m_H φ^(2/3) at +0.04σ; the base-12 Higgs table. <b>Open:</b> charm derived, an absolute mass.'),
        ('thesis5.html', 'Chapter 5 in full: the Brandt Hamiltonian', 'now', 'The whole chapter, section by section. <b>Proved:</b> B₂(167) as the Φ₂-correspondence on the 15 supersingular j-invariants, Frobenius as its symmetry and the golden pair as the odd sector; the hopping at which a mode condenses is the exponent object inverted and the AdS black hole’s inverse temperature, so the holonomy Hessian is the slope of the hole’s free energy and no cusp mode condenses below the Ramanujan edge; the photon condenses first by a margin exact over the tower, 1 − a/M for the Kerr hole of the rung, in every Ramanujan half-step family and at every prime level; the Frobenius flip gives φ; the quartic closed forms and the ordered saddle; H as d*d, with Dirac’s operator its square root on 53 dimensions and 25 zero modes; the genus 14. <b>Numbers:</b> S₁₂, the RM surface, Eichler–Shimura. <b>Open:</b> which way the hopping is hot.'),
        ('thesis7.html', 'Chapter 7 in full: the mass spectrum', 'now', 'The whole chapter, section by section, against the Lean. <b>Proved:</b> the colour planes as Dynkin forests and the golden form on the A₄; its Hecke values and shares; the staircase’s light cones; one Satake pair and the photon’s overshoot; the Higgs mass of a turn; the top/Higgs pair at φ with exponent 2/3 off the line. <b>Corrected:</b> the coarse eigenvalue 11, the meson value, the proton’s digits, which restate its measured mass; the Atkin–Lehner selection. <b>Speculative:</b> the shares as quark ratios, the charm lead, the top as the Higgs, the base-12 Higgs table. <b>Open:</b> charm derived, an absolute mass.'),
        ('thesis8.html', 'Chapter 8 in full: the gauge group', 'now', 'The whole chapter, section by section. <b>Proved:</b> every E₈ root has one profile, so 144 = 32 + 112 from each; the octavians carry a Hurwitz group on exactly the three Fano lines through e₇; one Standard Model generation with its charges in each weight of the outside SU(3), with SU(2) as the root e₃ + e₄; F₄ from the Hurwitz units, with ω = (1 + i + j + k)/2 as the triality of so(8). <b>Corrected:</b> the [111] projection is not hypercharge, and the outside SU(3) counts generations. <b>Reading:</b> e₇ as time.'),
        ('thesis10.html', 'Chapter 10 in full: the Lagrangian', 'now', 'The whole chapter, section by section. <b>Proved:</b> the action’s balance and its zeta function; the golden plane at 167 carries Dirac’s matrices, and what can be exchanged with its step never joins the hands, while the step split by colour does; the hop between twelve neighbours is Dirac’s operator, and with links it becomes Dirac’s equation in a field of light and colour. <b>Reading:</b> the golden pair as the electron’s two hands, which excludes 3 − B as the square of its mass. <b>Open:</b> its mass, and the Lagrangian itself.'),
        ('chain.html', 'The derivation chain, in Lean', 'now', '<b>Proved:</b> from Tom’s January chain, the echo of an open network and its closed rounds, the shells as one logarithm, the leaking resonances at 167, the pentagon and its Möbius ring, mass as turning, and the winding of a local factor, which stops at 1 exactly when the mode is not Ramanujan. <b>Readings:</b> the physics, every value of α, and every step to the zeros of ζ.'),
        ('icosian.html', 'The icosians and ABC stacking', 'now', '<b>Proved:</b> E₈’s three-fold screw C¹⁰ makes E₈ an Eisenstein lattice, (1 − C¹⁰)(1 − C²⁰) = 3 and |det(1 − C¹⁰)| = 81, and is the colour lattice’s ζ₃; its unit ω = ½(1 + i + j + k) turns about (1, 1, 1), and along that axis the close packing stacks B A C and the twelve frames of the icosians stack B C B C with one twist, E₆ = ±256√5·h at the two golden stages; every twin pair stacks C, A, B on the screw. <b>Open:</b> whether the 81 points of E₈/(1 − C¹⁰)E₈ carry the tetracode.'),
    ]),
    ('objects', 'Objects, drawn', 'The things the theorems are about, computed from their definitions.', [
        ('physics.html', 'The hole of a prime', 'picture', 'Each prime as a spinning black hole: its horizons, its temperature, and the band where the critical strip sits.'),
        ('kerr.html', 'The throat', 'picture', 'Stretch a bell curve and ask what is left of it. Told as a story: the answer is made of the factor that stands beside ζ on Riemann’s line, over the 24 grids of dimension 24 it is lowest for Leech, and in the plane it is what matter keeps in one step at a prime.'),
        ('kerrbench.html', 'The throat’s workbench', 'picture', 'The Kerr factor Γ(¼ + it/2) with all its instruments: the spiral, the whole numbers as arrows, the throat at every rank, over the 24 lattices of rank 24, Siegel–Weil, and the Galois side of Δ.'),
        ('flow.html', 'Flip, flow, triangles', 'picture', 'The flip X ↦ p/X, told as a story. One is a mirror. Two are a turn or a stretch. On a network, what the flow leaves is light. Three make a table, and its star turns at E₈ and stretches at E₁₀.'),
        ('torus.html', 'Holes, tori and ζ', 'picture', 'A hole’s two ends glued into a doughnut, told as a story. The miss of a curve is its twist, every prime gets a place on the table with three mirrors, and the field of gluons on a torus gives back Riemann’s zeta.'),
        ('geometry.html', 'One minus sign', 'picture', 'Seven places where exactly one sign differs from all the others. Told as a story: a clock, the size of a universe and of a black hole, a curve times itself, the windows of ζ, light on a network, and the vacuum of the gluons.'),
        ('geombench.html', 'The geometry workbench', 'picture', 'ℤ², ℤ⁴ and E₈ as spectra, holes in every dimension and where their ergospheres touch, walks, Wilson loops and the golden halves of E₈: twenty-one instruments drawn from the Lean definitions.'),
        ('unfold.html', 'The shadows of E₈', 'picture', 'Eight directions can only be seen as a shadow. Told as a story: one move builds the grid, its shadows have the same mean and spread from every side, and what does depend on where you stand is Ramanujan’s τ.'),
        ('unfoldbench.html', 'The workbench of E₈', 'picture', 'The doubling from a point to dimension 32 as a motion, the jitterbug and the two golden roots, E₈ on a torus, from E₈ to E₁₀, the views up to the eighth power, and the drums, which are speculative and exploratory.'),
        ('codes.html', 'Codes: Hamming, Fano, Golay', 'picture', 'From Hamming’s weekend at Bell Labs to E₈, from Golay’s code to the Leech lattice. Told as a story, with the difference between two codes that is Ramanujan’s τ, and the zeta function that a code has.'),
        ('spherepacking.html', 'Sphere packing: the proof in the tree and its joins', 'picture', 'Math Inc’s Lean proof of the densest packings in dimensions 8 and 24, from the inside, and where it meets the rest of the tree. <b>Proved:</b> Viazovska’s function from its modular forms (drawn here from the port’s own formulas), the F/G differential equations behind its signs, the Appendix A certificates in 24; uniqueness by Cohn–Elkies and by Bannai–Sloane, with D₂₄ inside Leech and Golay forced; 196560 by one polynomial; Hermite, Niemeier’s 24 lattices and D₂₄’s 1104, Mordell, Witt and 691; the twin partition functions, the throat over the genus, rung 8; the Leech designs, Δ² and the two eigenforms of weight 24. <b>Readings:</b> colour flux (240 = 4·6 + 8·27), de Sitter walls in E₈ ⊕ U, the rungs as holes. <b>Open:</b> Lehmer for Δ² past m = 49, the isotropic powers spanning the harmonics, Hecke at every prime.'),
        ('codebound.html', 'Codes below the MRRW bound', 'now', '<b>Proved</b> (OpenAI’s proof, compiled whole here): binary codes of relative distance δ have rate strictly below the McEliece–Rodemich–Rumsey–Welch bound at every δ in (0, ½), and kissing numbers are at most 2^(0.39661 n) for all large n. The two rates drawn from their Lean definitions. <b>Open here:</b> a join to the tree’s own sphere-packing work.'),
        ('levels.html', 'One motion', 'picture', 'The number of squares is a knob. Told as a story: the zeros leave Riemann’s line as it turns, and come home at two, four and eight, where the counts are made of primes.'),
        ('bench.html', 'The workbench of One motion', 'picture', 'The old slider from 2 to 36 with all its instruments: the jitterbug, the codes, light and matter as pairs, areas on a curve times itself, the hole, and the networks.'),
        ('cusp.html', 'Light and matter on the networks', 'picture', 'The special curves modulo a prime form a network, and its numbers turn up again when you count the points of a curve. Told as a story, with 58 networks built from one polynomial. The bound is a theorem at every prime, and one pattern of matter serves every step at once.'),
        ('brandt.html', 'Which levels map into which', 'picture', 'Five small networks seem to fit into bigger ones. Told as a story: one more step undoes all five, a real map goes from a prime to its multiples, and the primes whose flip moves nothing are the Monster’s.'),
        ('tower.html', 'The tower', 'picture', 'A city with ten roads at every crossing, laid out by an icosahedron. Told as a story: how many routes there are, how light spreads over them, and two ways to forget.'),
        ('towerbench.html', 'The tower’s workbench', 'picture', 'The instruments of November 2026: light on the lattice, the hole of 4 with the matter of each page on it, and the strands that the step at 3 empties.'),
        ('loops.html', 'Loops', 'picture', 'What goes round and what sounds are one thing in two forms. Told as a story, four times: on a network, in the primes and the zeros of ζ, in a field, and on a table with three mirrors.'),
        ('frey.html', 'a + b = c', 'picture', 'Add two numbers and ask only which primes occur. Told as a story: a curve that remembers the sum, two scales for its primes, and why no sum of higher powers without a common factor exists. Fermat’s theorem is its smallest case.'),
        ('frey3d.html', 'The Frey curve over Spec ℤ', 'picture', 'The curve of a + b = c, one fibre for each prime, with its Frobenius checked against a published table.'),
    ]),
    ('rh', 'The Riemann hypothesis in this tree', 'Proved. OpenAI’s proof of the extended Riemann hypothesis is ported here and closes the project’s own reduction.', [
        ('math.html', 'How it was proved', 'now', '<b>Proved:</b> RiemannHypothesis, with no open statement under it. Told as a story: a zero off the line would mean too many primes, and the books would not balance.'),
        ('mathbench.html', 'Our road, level by level', 'now', '<b>Proved:</b> the project’s own reduction of the Riemann hypothesis to one step from each level to the next. The step is closed by the ported proof.'),
        ('zeros.html', 'Zeros and the Weil form', 'picture', 'A number that cannot be negative. Told as a story: it is computed from the primes and from the zeros, and a single zero off the line would betray itself.'),
        ('graph.html#/live', 'Statement graph', 'now', f'Every theorem of the project, {STATEMENTS:,} of them, and what each one uses, as Lean printed them on 30 December 2026. The file is 38 MB.'),
        ('routes.html', 'Routes to the Riemann hypothesis', 'record', 'Record of November 2026: thirty ways the project tried to reach the Riemann hypothesis, each with the hypothesis it needed. ' + RH_CLOSED),
        ('holes.html', 'What was open, and what is left', 'record', 'Record of November 2026: the statements that were open around the proof. None is under the Riemann hypothesis now; the few left are side statements. ' + RH_CLOSED),
        ('step.html', 'The step, measured', 'record', 'Record of 13 to 15 November 2026: computations on the step from one level to the next. ' + RH_CLOSED),
    ]),
    ('dates', 'By date', 'What was added, and when.', [
        ('dec30.html', 'New in Lean: 30 December', 'now', 'One chain, from Frobenius to a shell of E₈: a flip that is a measurement, the golden qubit at 167 and its uncertainty principle, and the 17,280 points of the seed. Then the pull on Riemann’s zeros, twins among polynomials, and waves between twin primes, which are computed and not proved.'),
        ('dec29.html', 'New in Lean: 29 December', 'now', 'What closed that day, before and after, with four pictures: the gap colour by colour, the turn of a clog, Klein’s quartic and a teleported qubit.'),
        ('dec28.html', 'New in Lean: 27 and 28 December', 'record', 'Record of 27 and 28 December 2026. Since then the Weil conjectures, an input there, are compiled here; the gap ranges are wider; and the bound for τ is proved in two halves. The page for 29 December has them.'),
        ('dec25.html', 'New in Lean: 25 December', 'record', 'Record of 25 and 26 December 2026. The Yang–Mills page and the pages by subject carry what came after.'),
        ('dec13.html', 'New in Lean: 13 December', 'record', 'Record of 13 December 2026, the day the Riemann hypothesis was closed here. The generalised one followed on 14 December, after this page.'),
        ('new.html', 'New in Lean: 20 and 21 November', 'record', 'Record of 20 and 21 November 2026. ' + RH_CLOSED),
        ('results.html', 'New results: 8 to 17 November', 'record', 'Record of 8 to 17 November 2026. ' + RH_CLOSED),
        ('orbits.html', 'Orbits and log 2, log 3, log 5', 'record', 'Record of 11 to 15 November 2026: five computations on orbits of spinning holes, none of them a proof, with the verdict each one recorded.'),
    ]),
]
KIND = {'now': 'Current', 'picture': 'Pictures', 'record': 'Record'}
PAGES = [(h, t) for _, _, _, ps in SECTIONS for h, t, _, _ in ps]                        # (address, title), in the order of the menu
file_of = lambda h: h.split('#')[0]
ENTRY = {file_of(h): (sec, h, t, kind, line) for sec, _, _, ps in SECTIONS for h, t, kind, line in ps}
SECTION = {k: (t, d) for k, t, d, _ in SECTIONS}

# the pages with no header of the common kind: the menu's place on the window, or None for the end of the page's own header
PLACE = {'frey3d.html': 'top:12px;right:14px', 'sketch_integers.html': 'top:19px;left:229px', 'sketch_projection.html': 'top:19px;left:229px',
         'sketch_shtuka3d.html': 'top:19px;left:197px', 'sketch_shtuka.html': None}
# pages kept in the repository as they were, not in the menu and not published (.github/workflows/viewer.yml). Tom 2026-12-28, of the shtuka and
# Leech pages: "seems misplaced and a bad page a crank share vs. a notesbook"
SKETCH = 'sketch_'

MENU = re.compile(r'(<details)(?: class="vpages")?(><summary>Pages ▾</summary>\s*<nav\b[^>]*>)(.*?)(</nav>\s*</details>)', re.S)
OWN = re.compile(r'<(style|script|div|nav) id="vnav-(?:css|js|top|foot)"[^>]*>.*?</\1>\n', re.S)

CSS = '''<style id="vnav-css">
.vnav{position:fixed;z-index:80}
details.vpages{position:relative;flex:none;margin:0}
details.vpages>summary{list-style:none;cursor:pointer;font:13px/1.5 var(--sans,system-ui,sans-serif);padding:3px 10px;border:1px solid var(--line,var(--rule,#8886));border-radius:6px;white-space:nowrap;color:var(--ink)}
.vnav details.vpages>summary{background:var(--bg)}
details.vpages>summary::-webkit-details-marker{display:none}
details.vpages>nav{position:absolute;right:0;left:auto;top:calc(100% + 6px);z-index:80;display:block;box-sizing:border-box;width:min(740px,calc(100vw - 16px));max-height:calc(100vh - 70px);
  overflow:hidden auto;overscroll-behavior:contain;margin:0;padding:8px;column-count:3;column-gap:4px;text-align:left;white-space:normal;
  background:linear-gradient(var(--panel,transparent),var(--panel,transparent)),var(--bg,#fff);border:1px solid var(--line,var(--rule,#8886));border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.28);pointer-events:auto}
details.vpages>nav a{display:block;break-inside:avoid;margin:0;padding:5px 9px;border-radius:6px;font:13px/1.35 var(--sans,system-ui,sans-serif);color:var(--ink);white-space:normal;text-decoration:none}
details.vpages>nav div{margin:0 0 6px}
details.vpages>nav strong{display:block;break-after:avoid;margin:0;padding:6px 9px 2px;font:600 12px/1.35 var(--sans,system-ui,sans-serif);color:var(--muted,var(--mute))}
details.vpages>nav a:hover,details.vpages>nav a:focus-visible{background:var(--soft,rgba(128,140,180,.22));text-decoration:none}
#vnav-top,#vnav-foot{box-sizing:border-box;font:14px/1.5 var(--sans,system-ui,sans-serif);color:var(--ink)}
#vnav-top{margin:0 0 30px;padding:0 0 14px;border-bottom:1px solid var(--line,var(--rule))}
#vnav-top p{margin:0;max-width:900px} #vnav-top a,#vnav-foot a{color:var(--accent,var(--c2));text-decoration:none} #vnav-top a:hover,#vnav-foot a:hover{text-decoration:underline}
#vnav-top .vcrumb{color:var(--muted,var(--mute));font-size:13px;margin:0 0 5px}
#vnav-top .vk{display:inline-block;margin:0 9px 0 0;padding:0 8px;border-radius:999px;font-size:12px;font-weight:600;line-height:19px;vertical-align:1px}
.vk-now{color:#1f6b40;background:#e4f3ea} .vk-picture{color:#2450b8;background:#e8eeff} .vk-record{color:#8a5a0c;background:#fdf1d6}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .vk-now{color:#7fd6a3;background:#1b2d22}:root:not([data-theme="light"]) .vk-picture{color:#93b4ff;background:#1c2540}:root:not([data-theme="light"]) .vk-record{color:#f2c35b;background:#33290f}}
:root[data-theme="dark"] .vk-now{color:#7fd6a3;background:#1b2d22}:root[data-theme="dark"] .vk-picture{color:#93b4ff;background:#1c2540}:root[data-theme="dark"] .vk-record{color:#f2c35b;background:#33290f}
#vnav-foot{display:flex;flex-wrap:wrap;gap:6px 24px;justify-content:space-between;margin:34px 0 14px;padding:14px 0 0;border-top:1px solid var(--line,var(--rule))} #vnav-foot span:empty{display:none}
#vnav-foot small{display:block;font-size:12px;color:var(--muted,var(--mute))} #vnav-foot span:last-child{text-align:right;margin-left:auto}
@media (max-width:700px){#vnav-top{margin-bottom:22px}details.vpages>nav{width:min(340px,calc(100vw - 16px));column-count:1}details.vpages>nav a{padding:9px 10px;font-size:15px}
  main table,#stage~* table{display:block;max-width:100%;overflow-x:auto}main :is(div,p,label,section,span,figure){min-width:0;max-width:100%}main .grow,main .card{min-width:0!important}main .grow{flex-basis:100%}main .card{overflow-x:auto}main :is(.ax,.muted,.note,.legend span){white-space:normal;overflow-wrap:anywhere}main :is(.ctl,.controls,.legend,.seg,label){flex-wrap:wrap}main :is(code,.mono,.thm,p,b,a,td,summary){overflow-wrap:anywhere}main select{max-width:100%}}
</style>
'''
JS = '''<script id="vnav-js">
// the Pages menu opens inside the window, whatever it hangs from; it closes on a click elsewhere, on Escape, or on a link
document.querySelectorAll('details.vpages').forEach(D => { const n = D.querySelector('nav'), s = D.querySelector('summary');
  const place = () => { if (!D.open) return; const b = s.getBoundingClientRect(), d = D.getBoundingClientRect(), W = document.documentElement.clientWidth;
    const x = Math.max(8, Math.min(b.right - n.offsetWidth, W - n.offsetWidth - 8)); n.style.right = 'auto'; n.style.left = (x - d.left) + 'px';
    n.style.maxHeight = Math.max(160, innerHeight - b.bottom - 16) + 'px'; };
  D.addEventListener('toggle', place); addEventListener('resize', place);
  document.addEventListener('click', e => { if (D.open && !D.contains(e.target)) D.open = false; });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && D.open){ D.open = false; s.focus(); } });
  n.addEventListener('click', e => { if (e.target.closest('a')) D.open = false; }); });
</script>
'''


def nav_for(page):
    """The menu of a page: every section with its pages, less the page itself; a page not built yet is not listed."""
    out = []
    for _, title, _, ps in SECTIONS:
        links = ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t, _, _ in ps if file_of(h) != page and os.path.exists(os.path.join(VIEW, file_of(h))))
        if links:
            out.append(f'<div><strong>{html.escape(title)}</strong>{links}</div>')
    return ''.join(out)


def top_for(page):
    """The strip at the top of a page: where it is, what kind of page it is, and what is proved and open on it."""
    sec, _, _, kind, line = ENTRY[page]
    home = 'Unified Field Lean' if page == 'overview.html' else '<a href="overview.html">Overview</a>'
    return (f'<div id="vnav-top"><p class="vcrumb">{home} › {html.escape(SECTION[sec][0])}</p>'
            f'<p><span class="vk vk-{kind}">{KIND[kind]}</span>{line}</p></div>\n')


def foot_for(page):
    """The page before and the page after, in the order of the menu, inside the section."""
    ps = [p for k, _, _, q in SECTIONS if k == ENTRY[page][0] for p in q]
    i = [file_of(p[0]) for p in ps].index(page)
    side = lambda p, w: f'<span><small>{w}</small><a href="{p[0]}">{html.escape(p[1])}</a></span>'
    return ('<nav id="vnav-foot" aria-label="Neighbouring pages">' + (side(ps[i - 1], 'Before') if i else '<span></span>')
            + (side(ps[i + 1], 'Next') if i + 1 < len(ps) else side(('overview.html', 'Every page'), 'Overview')) + '</nav>\n')


def frame(page, s):
    """The menu's title in the page's header and tab; the strip as the first thing in its text; the foot as the last thing before its footer."""
    if page not in ENTRY:
        return s
    title = html.escape(ENTRY[page][2])
    s = re.sub(r'<title>.*?</title>', lambda m: f'<title>{title}</title>', s, count=1, flags=re.S)
    if page != 'frey3d.html':
        s = re.sub(r'(<header>\s*<h1>).*?(</h1>)', lambda m: m.group(1) + title + m.group(2), s, count=1, flags=re.S)
    if page == 'graph.html':                             # the graph draws its own pages inside <main>
        return s
    if page == 'frey3d.html':                            # written by hand, with bands in place of <main>; the \n* keeps a run from adding a blank line
        s = re.sub(r'(<header class="band">\s*<div class="wrap">)\n*', lambda m: m.group(1) + '\n' + top_for(page), s, count=1)
        return re.sub(r'(<footer\b[^>]*>\s*<div class="wrap">)\n*', lambda m: m.group(1) + '\n' + foot_for(page), s, count=1)
    m = re.search(r'<main\b[^>]*>\n?', s)
    s = s[:m.end()] + top_for(page) + s[m.end():]
    e = s.rindex('</main>')
    f = s.rfind('<footer', m.end(), e)
    k = f if f >= 0 else e
    return s[:k] + foot_for(page) + s[k:]


def give_menu(page, s):
    """A page with no menu gets one: at the end of its own header, or fixed on the window where PLACE says."""
    box = '<details class="vpages"><summary>Pages ▾</summary><nav aria-label="Pages"></nav></details>'
    if PLACE[page] is None:
        return s.replace('</header>', '  ' + box + '\n</header>', 1)
    return re.sub(r'(<body[^>]*>\n?)', lambda m: m.group(1) + f'<div class="vnav" style="{PLACE[page]}">{box}</div>\n', s, count=1)


def main():
    have = {os.path.basename(f) for f in glob.glob(os.path.join(VIEW, '*.html'))}
    missing = [h for h, _ in PAGES if file_of(h) not in have]
    unlisted = sorted(h for h in have - {file_of(h) for h, _ in PAGES} - {'index.html'} if not h.startswith(SKETCH))   # index.html is the site's door
    if missing or unlisted:
        sys.exit(f'viewer_nav: PAGES names missing pages {missing}; pages not in PAGES {unlisted}')
    changed = []
    for page in sorted(have - {'index.html'}):
        path = os.path.join(VIEW, page)
        s = open(path, encoding='utf-8').read()
        t = OWN.sub('', s)
        if not MENU.search(t):
            if page not in PLACE:
                sys.exit(f'viewer_nav: {page} has no Pages menu and no entry in PLACE')
            t = give_menu(page, t)
        if len(MENU.findall(t)) != 1 or '</head>' not in t or '</body>' not in t:
            sys.exit(f'viewer_nav: {page}: {len(MENU.findall(t))} menus, or no </head> or </body>')
        t = MENU.sub(lambda m: m.group(1) + ' class="vpages"' + m.group(2) + nav_for(page) + m.group(4), t)
        t = frame(page, t)
        i = t.index('</head>')
        t = t[:i] + CSS + t[i:]
        j = t.rindex('</body>')
        t = t[:j] + JS + t[j:]
        if t != s:
            open(path, 'w', encoding='utf-8').write(t)
            changed.append(page)
    print(f'viewer_nav: {len(PAGES)} pages listed, a menu on every one; {len(changed)} files written')


if __name__ == '__main__':
    main()
