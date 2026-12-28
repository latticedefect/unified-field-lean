# The Cambrian explosion of mathematics: script, version 2

The words are what the voice says, and one paragraph is one picture. Under each chapter, "On screen" is the mathematics the pictures carry. The voice never reads it out. "From the Lean" names the theorems a chapter is taken from.



---

# Part One: What fell

## 1. A Cambrian explosion

Half a billion years ago, life on Earth did something strange. For about three billion years it had stayed small and simple, single cells that grew and divided. Then, in what was geologically an instant, most of the body plans we still see today appeared together. It's called the Cambrian explosion.

Mathematics has just had one.

These are some of its most famous questions, and each line starts in the year its question was asked. They stayed open for decades. The oldest of them, about the prime numbers, waited more than a century and a half.

Until this autumn, only one of them had been answered. In nineteen oh four, Henri Poincaré asked how you could recognise a sphere from the inside. If every loop of string in a closed, three-dimensional space can be pulled in to a point, does that space have to be a sphere? Almost a hundred years later Grigori Perelman proved that it does, using a flow that slowly rounds space off. Keep that flow in mind, because it comes back.

Then, in about eight weeks, the others gave way one after another. Nearly all of them came with a proof written out so completely that a computer could check every step. One of them, about fluids, still rests on a file that isn't public, so we'll keep calling that one a claim.

We're going to ask three things about them. What do they say? How were they proved? And why do results from such different places seem to be talking about the same thing?

There's an answer to the last one, and it starts somewhere nobody would think to look for prime numbers. Take Einstein's equations for an empty universe, and ask them a question they can't answer. The primes come out, and at every prime there's a black hole. Behind them is an object that people have wanted for fifty years, and nobody had. That's where we're going.

> **On screen**
> - Riemann 1859. Poincaré 1904, answered 2003. Birch and Swinnerton-Dyer 1965. abc 1985. Beal 1993. Yang–Mills and Navier–Stokes, as prize problems, 2000.
> - 28 October to 19 December 2026: the last eight weeks, drawn large.

## 2. The Riemann hypothesis

How evenly are the prime numbers spread? To find out, walk along the numbers, and every time you pass a prime, or a power of a prime, take a step up, as tall as the logarithm of that prime.

From far away the staircase looks like a straight ramp. Take the ramp away, and what's left is the wobble, the part where the primes run a little ahead or a little behind.

Bernhard Riemann found out what the wobble is made of. There's a function whose zeros lie in this strip, and every zero is one wave. Add up the first hundred waves, and the steps of the primes appear.

Where a zero sits tells you two things about its wave. The higher up it is, the faster the wave wiggles. The further to the right it is, the faster the wave grows.

On the middle line, every wave grows exactly as fast as the square root. So if we measure in square roots, each of those waves runs along level, inside a straight corridor.

Now suppose a zero could sit somewhere else. Zeros can only leave the line in mirror pairs, one to each side. The wave on the left fades. The wave on the right grows faster than the square root, so however slightly it leans, if you go far enough it breaks through the wall.

So these are the same statement. If all the zeros are on the line, the primes are as evenly spread as they can possibly be, and if one zero is off it, they aren't. The Riemann hypothesis says they're all on the line. It's now proved.

Primes are about multiplying. What happens to them when you add?

> **On screen**
> - ψ(x) = the sum of log p over every prime power up to x.
> - ψ(x) − x = −Σ x^ρ/ρ + a small rest, one term for each zero ρ.
> - ρ = ½ + iγ: |x^ρ| = √x. The first zero: γ = 14.13.
> - ρ = ½ + δ + iγ and its partner ½ − δ + iγ: in units of √x they grow like x^δ and x^(−δ).
> - Proved: |ψ(x) − x| ≤ C √x log² x.

## 3. Adding scrambles primes

Multiply two numbers, and their primes simply join up. Add the same two numbers, and every one of those primes is gone. What you get is built from completely different ones.

That makes it hard to control a sum. You can choose two of the numbers as you like, say a prime multiplied by itself many times over. But then the third is decided for you, and it comes out made of strangers.

So can two perfect powers, cubes or higher, ever add up to another perfect power? They can, by a cheap trick. Take any sum at all, and multiply every term by the same number, chosen so that each of them fills up to a perfect power.

But the trick leaves a fingerprint, because the number you multiplied by is now sitting in all three. Beal's conjecture says that this is the only way. Whenever powers above the square add up to another one, all three share a prime.

If the three exponents are the same, you can divide that shared prime straight back out, and keep doing it until nothing is shared. Beal says that can't happen, so there was never a solution to begin with. That's Fermat's last theorem.

The abc conjecture measures the same scrambling for every sum whose numbers share no prime. Take every prime that appears, count it only once, multiply those together, and compare the result with the sum.

Here is every such sum up to ten thousand. Almost all of them fall far below the line where the two are equal. The few above it are freaks, built mostly out of repeated primes.

What abc says is that the freaks stay rare. Tilt the line up by any amount, however small, and only finitely many are ever left above it. Beal and abc are both proved now.

There's another way to look at an equation, and that's to draw it. Then its solutions are points on a curve.

> **On screen**
> - 8 × 9 = 72 = 2·2·2·3·3, and 8 + 9 = 17.
> - 1 + 8 = 9, times 3³: 3³ + 6³ = 3⁵.
> - Beal: aˣ + bʸ = c^z with x, y, z ≥ 3 forces a common prime.
> - rad(abc) = each prime once. abc: for every ε, only finitely many c > rad(abc)^(1+ε).
> - The steepest known: 2 + 3¹⁰·109 = 23⁵.

## 4. Points on a curve

Here's an equation, drawn as a curve. Most of its points have messy coordinates. How many of them have fractions for coordinates?

If you know two, you can find a third. Draw the line through them, and it meets the curve once more. Two fractions leave the third no choice, so the new point is a fraction too. Flip it over and go again.

On some curves you run out after a handful. On others, one starting point leads to all the rest, or you need two starting points, or three, or more. That number is called the rank, and there's no simple way to read it off the equation.

In the nineteen sixties Bryan Birch and Peter Swinnerton-Dyer tried something easier. Wrap the numbers around a clock with a prime number of hours, and count the curve's points on the clock. That only takes a moment. And every fraction point leaves a shadow there.

So a curve with many fraction points should look crowded, on one clock after another. It does, but only just. At some primes the count runs over and at others it falls short, and over all the primes together the differences almost cancel. The rank is in the little that doesn't.

To see it, divide each count by its prime and keep multiplying as you go. If the curve is crowded, the product climbs, and the more starting points it has, the faster it climbs.

Now turn that product upside down. Roughly speaking, it becomes the value of a single function at its centre. If the product climbs forever, the value there has to be zero, and the faster the product climbs, the flatter the function lies. So Birch and Swinnerton-Dyer guessed that the flatness of that function is the rank.

That is what's now proved. The rank, which is a fact about every point on the whole curve, can be read off by counting at one prime at a time.

Physics reads the world one small place at a time as well.

> **On screen**
> - y² + y = x³ − x. The line through (0, 0) and (−1, −1) meets it again at (2, 2). Flipped: (2, −3).
> - On the clock of p hours: N points. The product of N/p over p ≤ X grows like (log X)^rank.
> - Upside down, at the centre: L(E, 1) ≈ ∏ p/N. A zero there of order r.
> - Proved: the order of the zero is the rank.

## 5. Yang–Mills: a grid of twists

Take a small square of space, and carry an arrow around its edge. Each side has a rule for how far to turn the arrow. When you get home, it may not point the way it did when you left. That leftover twist is called the holonomy of the loop, and it's the field inside the square.

You might think the twist depends on which way you call up at each corner. So turn the corners however you like. Every one of the rules changes, and the leftover twist stays the same. Only the loop is real.

For light, the arrow turns in a flat circle. Turning by one angle and then another comes out the same in either order. In Yang–Mills theory the arrow turns in three dimensions, in a space of its own, and there the order matters. Try it with a book. So two routes to the same corner can disagree just because of the order, and the field becomes a source of more field. That's what makes this force so unlike light.

Now tile space and time with squares like that. This is a computer simulation of it. If you cut the squares finer, each one is calmer, because a big twist is many small ones multiplied together. The question is whether the physics settles down as the grid gets finer.

So measure something real, like how hard two charges pull on each other. Here's the answer from a coarse grid, then a finer one, then a finer one still. The points all land on one curve.

Up close, the pull is weaker than light's would be. Far apart, it never lets go. The lines of the field bunch into a tube, where the lines of an electric field spread out and fade.

For fifty years that has rested on simulation and on physicists' calculations. The new proof shows that as the grid gets finer, there really is a limit. Two things about that limit are still missing, and they're the two we'd most like to know: that the pull never lets go, and that the field's ripples have mass.

A twist measured round a loop is also how you'd catch a whirlpool.

> **On screen**
> - Round the square: U₁ U₂ U₃⁻¹ U₄⁻¹. Turn the corners by g: each U changes to g U h⁻¹, and the loop to g(loop)g⁻¹.
> - A quarter turn about x and then y, against y and then x: two different results.
> - Three grids, one curve: distance² × pull.

## 6. A whirl that pulls itself tight

Stir some water and leave it alone. Could it ever whip itself into an infinitely fast whirl, in a finite time?

Take a tube of spinning water and pull on its ends. The water has to go somewhere, so the tube gets thinner, and like a skater pulling in their arms, it spins faster.

If the flow is flat, like a soap film, that can't happen, because there's no length to pull on. Each drop keeps the spin it started with.

But in open space whirls pull on each other. Each one winds the other up and stretches it. A stretched whirl is thinner and spins faster, so right beside it the pull is even harder.

That's a loop, and what matters is how it speeds up. Ordinary growth doubles at a steady pace. It gets huge, but at any moment it's still finite. If the rate climbs along with the spin, each doubling can take half as long as the one before. Then infinitely many doublings fit in before one fixed moment.

Friction fights back. The thinner the whirl, the faster it smears out. So everything depends on who wins.

Levent Alpöge and Tristan Buckmaster claim that a perfectly smooth flow, left alone, can win that fight. In their flow the collapse repeats itself. After each beat it's the same picture again, only smaller and turned, and each beat takes less time than the last.

> **On screen**
> - radius² × length stays the same, and spin × radius² stays the same. So spin grows in proportion to length.
> - y′ = y: doubles every 0.69. y′ = y²: y = 1/(T − t), doubling after T/2, T/4, T/8, …, which add up to T.

## 7. The question

So here they are: the primes, sums, sums of powers, points on curves, the strong force, and water. Six questions, from corners of mathematics that hardly ever speak to each other, and six answers within a few weeks. Is that a coincidence?

Look at how each of them is asked. The primes come in one at a time. A sum is taken apart prime by prime. A curve's points are counted on one clock after another. The force is built from one little square at a time, and a flow is followed one parcel at a time.

What we want to know is always about the whole thing. What we can measure is always one place at a time.

So the real question is what the places owe each other. If something changes at one of them, what has to give at the others? That turns out to be what the proofs are about.

> **On screen**
> - Six pictures, each drawn as a row of places.


---

# Part Two: How they were proved

## 8. Why the seesaw is always level

Most of these proofs finish in the same way, on a balance that has to come out level. So let's first see why it does.

Take a fraction and break it into primes. Each prime is a bead, and a bigger prime is a heavier bead. The primes underneath divide, so they're balloons, and they lift. The ordinary size of the number is all of those beads in one heap.

But there's a second way to measure a number, and there's one for every prime. The prime five only sees fives, and it reads them backwards. The more fives a number has, the smaller it counts.

So put those measurements on the other arm. Every prime gets its own peg there, and takes its own beads.

Now look at the two arms. They hold the same beads. On one side they're in a heap, and on the other they're sorted. That's the whole reason it's level.

Change the number however you like, and the new bead lands on both sides at once. You can't touch one prime without something else having to give.

Here's how a proof uses that. Suppose something impossible existed, and out of it you could build a whole number that's divisible by a great many primes, and yet is small. Being divisible loads one arm. Being small means the other arm can't answer. The beam can't level, so there was no such number, and the impossible thing never existed.

All the skill is in building that number. For the Riemann hypothesis, it's built out of tables.

> **On screen**
> - 12/5: size 2.4, size at two ¼, size at three ⅓, size at five 5. 2.4 × ¼ × ⅓ × 5 = 1.
> - For every fraction: |x| × (its sizes at all the primes) = 1.
> - If N is divisible by p^m for many primes and N ≠ 0, then |N| ≥ the product of the p^m.

## 9. What agreement costs

To trap a stray zero, the proof needs something that can be weighed in two different ways. One weight should come from the primes, and the other from plain geometry. If the two weights disagree, the stray zero is impossible. So we need something made of numbers that also has a shape.

Take a table of numbers. It has rows and columns, so give it two legs, one for each, and plant the legs at two points of a plane. This table has a one wherever the row matches the column, and a zero everywhere else. So all it says is that whatever letter is at this end, the same letter is at that end. It's a wire. It makes two distant places agree.

A table that can be put together from pieces, each sitting at a single point, needs no wires, and we'll say it's free. What costs something is agreement at a distance.

But why should the cost have anything to do with real distance? Try to cheat. Here are two thick wires joining the opposite corners of a square, so they have to cross. Could you replace them with wires that only run along the sides?

Cut the square in two. Everything in the crossing has to pass through the cut, and the sides can only match that if every strand is used in that direction. But then cut it the other way, and there are no strands left. So one replacement always fails. You can add many replacements together, but as the wires get thicker, the number you need explodes.

So the crossing really is dearer than any way round. On a tree that couldn't happen, because every route would share the same trunk. The corners have to be spread out over a surface, and the cost can be taken to be ordinary distance in a flat plane.

A wire, then, costs its length. If several points all have to agree, the cost is set by a rubber band stretched around them. And a point that's already inside the band costs nothing more. Remember that last part, because the proof turns on it.

> **On screen**
> - The wire: 1 if i = j, 0 if not.
> - N strands on each diagonal, so 2N cross either cut. Round the sides, p one way and N − p the other: 2p across one cut, 2(N − p) across the other. Both can't reach 2N.
> - Copies needed: at least 2^(δN).
> - Unit square: the diagonals 1.41 + 1.41 = 2.83, two opposite sides 1 + 1 = 2.

## 10. The stray zero

Suppose there were a zero off the line. We know what it would do. Its wave breaks through the wall, so again and again there'd be a stretch of numbers with more primes than there ought to be. The proof turns that surplus of primes into a table, and then weighs the table twice.

The first weighing is geometry. Take a long list of numbers, and keep copies of it at these points, above a line. Now shuffle the list, and tell only the points below the line how it was shuffled. Then ask for the shuffled list to appear at one more point, here, inside the rubber band.

A point inside the band ought to be free. But the copies up here are still in the old order, and only the points below know how to match the old order with the new. So the new point isn't really in this plane. It hangs on a second sheet, which is joined to the first one only along the bottom, where the shuffle is known.

Swing that sheet open, and the new point is on the far side, as if you'd held a mirror along the line. The band has to stretch to reach it. So it wasn't free after all, and the stretch is charged for every entry in the list. Ask for every entry to one more digit, and it's charged again. The more digits you want, the more each entry costs, and there's no limit to it.

The second weighing uses the primes, and it rests on something Pierre de Fermat noticed. Take any whole number, multiply it by itself a prime number of times, and take away the number you started with. Whatever is left can always be divided by that prime. So every prime gives you one division for nothing.

Now put all the primes of one stretch to work on one entry of the list. Each of them hands over a free division, and together they add up to some total. On the other side is the size of the entry, because a whole number that's divisible by more than its own size can only be zero. It's the seesaw. Normally the free divisions and the size come out exactly level, and you learn nothing.

But we have a surplus. The free divisions now outweigh the size, so what's left has to be zero, and that means the entry was settled all along by what the points already knew. Its digits come free. There's a ceiling on what an entry can cost, however many digits you ask for.

The plane says there's no limit. The primes say there's a ceiling. Both can't be right, so there never was a surplus, and there's no stray zero.

The same way of charging settles abc. An endless supply of freak sums would let you hide one marked copy in an enormous pile for a small fixed fee. But three distant corners would have to agree on where it was hidden, and what the plane charges for that grows with the pile. In the end it's more than the freaks can save. And abc now holds in every number field too, with a constant that grows only like the logarithm of the field's size.

> **On screen**
> - The band before and after the sheet swings open: 4.225, then 4.778.
> - The toll on each entry, for each digit in base q: (√2 − 1)/2 · log q ≈ 0.207 log q. Digits: 1, 2, 3, … and the cost climbs with them.
> - Fermat: 2⁵ − 2 = 30 = 5 · 6, and 3⁷ − 3 = 2184 = 7 · 312. In general z^p − z = p · (something).
> - The beam, for the primes from X to qX: free divisions Σ (log p)/p ≈ log q, against the size of a digit, log q. Level without a surplus.
> - The end: cost per entry → ∞ on one side, cost per entry ≤ 5 on the other.

> **From the Lean**
> - `uniformImpl` (AlpogeP05Bridge/LogMax.lean:48): for every ε and degree d there is an A with ht x ≤ (1 + ε)·(log radical) + A(1 + log|disc F|), in every number field F of degree d, through Alpöge's project 05. `explicit_abc` (AbcEffective.lean:46): OpenAI's constant, written out.

## 11. The same price, found twice

There's a second proof, by Levent Alpöge, an anonymous collaborator and Claude. It starts from the same crossing wires, and it charges for agreement in its own way. Its price for a cluster of points is half the length of the rubber band.

The first proof used something that sounds different. Turn a straight edge all the way around the cluster, measure how far out it stands at each angle, and take the average. Why should those two be the same number?

Think of shadows. How far the cluster reaches one way, plus how far it reaches the other way, is the width of its shadow. And the rubber band throws exactly the same shadow.

Now take the band apart into its straight pieces. As the light goes round, the shadow of each piece swells and shrinks in the same rhythm. Only its length is its own. So slide all the rhythms into step, and they stack up into the band itself, laid out straight and cut in half. The two prices are one.

From there Alpöge's proof goes another way. It uses one of the oldest tricks in the subject, which is to ask for a polynomial that vanishes at far too many places. Count the polynomials you have against the conditions you've set, one prime at a time, and the count itself becomes a lattice, measured at every prime and at infinity. What it gives up at all the primes together can never be more than its ordinary size. It's the seesaw again.

So these are two different proofs, built on one crossing and one price, and both of them end on the same kind of balance. There's a third, and it has no price at all. It weighs lattices.

> **On screen**
> - The reach at the angle θ is h(θ). Shadow: h(θ) + h(θ + π).
> - A piece of length ℓ throws the shadow ℓ|cos(θ − θ₀)|.
> - ∫ h dθ = the length of the band. The average reach, scaled, 4.7688, and half the band, 4.7688.
> - The balance: Σ log ℓ · (J − Δ_ℓ) ≤ height, over all the primes ℓ.

## 12. A volume pinned from both sides

This one came first, in November. Take a square grid. Some primes are the squared length of an arrow in the grid, and we'll colour them gold. The others never are, and they're blue. Do the two kinds stay level as you count?

That race has zeros of its own. If one of its zeros were off the line, the blue primes would run up a surplus, again and again, far beyond the square root. The proof turns that surplus into a lattice that can't exist.

It rests on one simple fact. On a grid of whole numbers, any two arrows that don't line up span at least one whole tile. You can't make a smaller patch. So if a prime divides every entry you can divide it out, and the patch shrinks, but it can never shrink below one tile. Primes push a volume down, and whole numbers hold it up.

The proof does this in a vast number of dimensions, and it reaches the same lattice by two different roads.

The first road goes through round spaces, one link after another. At each link the numbers get multiplied by something like a factorial, one times two times three and so on, and a factorial contains every prime in its fair share, blue and gold alike. Then the proof divides out whatever it can. What it can divide out are the blue primes, twice over, and none of the gold.

If blue and gold are level, twice the blue is the same as all of them together, and the multiplying and dividing cancel. But if blue is ahead, each link comes out a hair too small. There are a great many links, and each one lowers the ceiling on the volume.

The second road goes through a saddle that slowly unbends, and it gives a floor. When the zeros are on their line, there's room between the floor and the ceiling. If there's a stray pair, the ceiling comes down through the floor.

No lattice can fit in there, so there's no stray pair, however you sort the primes by remainder. That's called the generalised Riemann hypothesis.

It has a plain consequence. Pick any remainder you like, on dividing by any number you like, as long as the two share no prime. Then the primes with that remainder come as evenly as the square root allows, with one constant for every choice at once. And the first of them comes early, by about the square of the number of remainders, times a logarithm. The same is true of the prime ideals of every number field, whether or not it's symmetric.

Notice how the lattice moves along the chain. From one link to the next, at any one prime, it changes by at most a single step. That step is what Part Three is about.

> **On screen**
> - 13 = 2² + 3² is gold. 7 is never m² + n², so it's blue.
> - Two arrows (a, b), (c, d) of whole numbers: ad − bc is a whole number, and if it isn't 0 it's at least 1 in size.
> - n! contains p exactly n/p + n/p² + … times. What divides out: the blue primes, 2n/p times each.
> - About √x links. Each lowers the ceiling by the surplus.
> - |ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x, with one C for every Q. The least prime ≡ a (mod Q): at most K (φ(Q) log Q)². Without the hypothesis, the best known is a power of Q.

> **From the Lean**
> - `psiAP_bound_uniform` (PrimesInAP.lean:462), `least_prime_AP_sharp` (LeastPrimeSharp.lean:609), from the tree's Dirichlet zeros on the line (`dirichletCriticalLine`, AlpogePortTargets/DirichletGRH.lean:197). `psiBoundK_all` (NFExplicit/RieszVonKoch.lean:931): von Koch for every number field, tested on ℚ(∛2).

## 13. A plane has only two directions

Suppose Beal's conjecture failed, and two powers did add up to a third with no prime in common. What would break?

Write it as a difference, and start with plain fourth powers. A difference of fourth powers splits into factors. Now plot the two numbers as a single point in a plane, and each factor says how far that point is from one particular line.

Next, look at the plane through a single prime. A prime only sees remainders, so the plane wraps up into a doughnut. If the prime divides a factor, then on that doughnut the point lies exactly on the line.

So that prime has planted a flag. The flag names a line, and it has a depth, one step for every copy of the prime. Another prime can pin the same point to a different line.

But a plane only has two directions. You can choose two of the lines freely, and after that every other line is a sum of those two. And we know what happens when you add. Adding scrambles primes.

So there's a budget. However you choose the point, the flags on all the lines together, counting only repeated primes, can't go deeper than about two lines' worth.

A counterexample to Beal would need four lines. Its numbers are high powers, so every prime in them is repeated, and on each line the proof can count a little more than half of the depth. Four times a little more than half is more than two. It breaks the budget.

That works once the numbers are large enough. Below that size there are only finitely many cases, and a computer has checked them. Sums with cubes go much the same way, on a grid of hexagons.

In this proof, being close to a line meant agreeing in more and more digits, written in that prime. The next proof is built entirely on that idea.

> **On screen**
> - a⁴ − b⁴ = (a − b)(a + b)(a − ib)(a + ib). 17⁴ − 8⁴ = 9 · 25 · 353, with 17 − 8 = 9 and 17 + 8 = 25.
> - A flag: a line, and a depth m when p^m divides the factor.
> - The budget: two lines' worth. A counterexample: 4 × 0.546 = 2.19.
> - Below 2⁷⁴: checked by computer.

## 14. Distance is agreement

Why should counting at primes know how many independent points a curve has?

Lay the curve's fraction points out as a lattice, so that a long step means a point that's hard to write down. Now take two of the points to a single prime, five. In that world, being near means sharing last digits. The more digits they share, the smaller the circle they sit in together.

Here's what's remarkable. Add up everything two points share, at every prime, and it comes to the square of the distance between them, apart from a small remainder at infinity. Distance in the lattice is agreement at the primes, added up.

So sliding from point to point has a price. Pick directions at right angles, as many as there are independent points. Each of them costs one square, and the bill comes to the rank.

What could pay a bill like that? Any formula with whole numbers sends points that agree to values that agree. So if you question two points that share digits, part of the second answer is known already, and you only pay for it once. Agreement saves money.

And every prime supplies agreement of its own. It moves the points of the curve around, and the points that it leaves in place are exactly the ones the clock counted. So the more points there are on the clock, the more is saved. Added up over all the primes, the savings come to the flatness of that one function at its centre. The bill can't be more than the savings, so the rank can't be more than the flatness.

A second proof runs the other way. A flat centre leaves less room than there should be, and each order of flatness opens up one new direction to slide in. Each direction leads to a single point, and since no prime can move that point, it has to be a fraction.

So the rank and the flatness are the same number. That's the part of Birch and Swinnerton-Dyer that's now a theorem.

It settles a question that's a thousand years old.

Which whole numbers are the area of a right triangle whose sides are all fractions? Six is, with sides three, four and five. Five is too, though its sides are three halves, twenty thirds and forty-one sixths. One isn't, and Fermat proved it. Numbers like these are called congruent.

Every such triangle is a point on a curve, y squared equals x cubed minus n squared x, and every point of that curve off the axis gives a triangle back. A few points come free, the ones on the axis, which come home when you add them to themselves. The project proves that those are the only points that ever come home. So a number is congruent exactly when its curve has infinitely many fraction points, and that means a rank of at least one.

And the rank can now be read off one function at its centre. So a number is congruent exactly when that function is zero there. The mirror of the function carries a sign, and the sign settles whole families at once. Every number with no square factor that leaves five, six or seven on dividing by eight is congruent, with nothing assumed. One, two, three and ten are not, and neither are three infinite families besides. The curve of one is an old friend. We'll count it on a clock with five hours.

In nineteen eighty-three Jerrold Tunnell found a test you can do by hand, by counting the ways to write the number with a few squares. Here it's proved for those families and for one kind of prime. In general it needs one more formula, for the value of that function at its centre, and that formula is still taken as an input.

> **On screen**
> - x = 39 and x = 1/9, on the clocks of five: 39 = …124 and 1/9 = …024. They share the last two digits.
> - |P − Q|² = Σ over primes of (shared digits × log p), plus a small rest at infinity.
> - The counted points: the ones left in place when every coordinate is raised to the p-th power.
> - rank ≤ flatness, and flatness ≤ rank.
> - 3² + 4² = 5², area 6. On y² = x³ − 36x it's the point (12, 36). Five: sides 3/2, 20/3, 41/6.
> - From a point to a triangle: sides |(x² − n²)/y|, |2nx/y|, |(x² + n²)/y|.
> - The points that come home: the point at infinity, (0, 0), (n, 0), (−n, 0), and no others.
> - n congruent ⟺ a point of infinite order ⟺ L(Eₙ, 1) = 0.
> - Congruent: every squarefree n ≡ 5, 6, 7 (mod 8), so 5, 6, 7, 13, 14, 15, 21, 22, 23, … Not congruent: 1, 2, 3, 10; primes ≡ 3 (mod 8); 2p with p ≡ 5 (mod 8); pq with p, q ≡ 3 (mod 8).
> - Tunnell, for odd n: count x² + 2y² + 8z² = n against twice the count of x² + 2y² + 32z² = n. At n = 1: 2 against 4.

> **From the Lean**
> - `isCongruent_of_eq`, `not_isCongruent_one` (CongruentNumbers/Triangle.lean:33, :263), `isCongruent_iff_exists_not_isOfFinAddOrder` (TunnellTorsion.lean:374), `isCongruent_iff_curveL_eq_zero` (Tunnell.lean:46), on OpenAI's rank theorem and Stoll's Mordell–Weil (`fg_point_of_numberField`, Stoll/MordellWeil.lean:123).
> - `isCongruent_of_mod_eight` (SixModEight.lean:138): through OpenAI's modularity, the sign of a twist, and the parity of the rank. `not_isCongruent_two`, `not_isCongruent_three`, `not_isCongruent_ten`, and Genocchi's three families.
> - `isCongruent_iff_tunnellCondition` (Tunnell.lean:156) takes Tunnell's central-value formula (`TunnellCentralValue`) as a hypothesis. Without it, proved for 5, 6, 7 mod 8 and for primes ≡ 3 mod 8 (TunnellClasses.lean:24).

## 15. Stepping back

It's easy to make a grid finer. How do you prove that the answers settle down when you do? The new proof goes backwards. It starts from a grid as fine as you like, and steps back from it.

At each step, a block of small squares becomes one big square. Each new side listens to all the fine paths running beside it and takes their average, with a little noise. So one fine picture can become many big ones, each with its own chance, and the chances add up to one. Nothing you could ask about the big grid has been lost.

What does get lost is detail. Here are three quite different rules for the smallest squares. Merge four squares into one, and then do it again, and all three rules give the same curve. Only one number survives, and that's how tightly the twists are held.

In four dimensions every scale looks almost like the next, so each step moves that number by nearly the same notch. If you start finer, you have to start further up. Aim each start correctly, and they all land on the same value at one fixed size.

The hard work is in what's left over, small corrections and rare wild spots. The proof keeps them inside an allowance that doesn't care how fine the grid is.

So the limit exists. But now follow a ripple as it dies away. Its size can only shrink, and it can't go below zero, so it has to settle. That argument never says how fast. These two ripples both die, but one of them falls at a steady rate forever, and the other keeps slowing down.

A steady rate would mean that the lightest particle has mass. The proof can't tell which of the two it has built. That's the famous mass gap, and it's still open.

Their steps do keep one thing exactly. A cube of the fine grid and the cube it steps back to have the same total weight. So it's natural to test for a mass by comparing two sizes: a cube, and the same cube twice as long in time. But the proof sets its strength separately for every size, so two sizes means two strengths, and the exact steps don't join them.

It turns out you don't need the second size. Go round one cube once in time, and look at two moments half a lap apart. If those two moments know almost nothing about each other, that one cube already has a mass. It works the other way as well: a cube that has settled keeps those two moments nearly independent.

So follow the two moments down the steps. Each step can add to what they share, but only by what that step leaks, and at the bottom the grid is coarse and its strength is the one the proof starts from.

And there the proof's own estimates run out. They describe everything the averaging reads, and nothing else. Put a coin beside the grid, the same face showing at both ends of the cube, and every estimate stays exactly as it was, while the two ends are now completely tied. So a step has to promise something about what it can't see: that whatever the averaging misses still costs a fixed energy. If it does, the steps don't add up their losses. The worst one is all that counts. That one number, and the bottom of the steps, are what's left open.

> **On screen**
> - New side = the average of the fine paths beside it, plus noise.
> - β, how tightly the twists are held, moves by nearly the same amount at every step.
> - Two ripples: e^(−mt), a straight line on the log scale, and 1/t⁸, which keeps bending. The first has mass m.
> - Every step keeps the total weight of a cube, exactly. The comparison of two sizes needs one strength for both.
> - One cube, two moments half a lap apart, within ε of independent: defect ≤ 2ε, and for ε < ¼ the step has a gap, r^L = 2ε/(1 − 2ε). Conversely the dependence is at most 2√(2 × defect).
> - Down the steps: ε at the top ≤ ε at the bottom + 3 × (each step's leak).
> - A coin shown at both ends: every estimate unchanged, the two ends fully dependent.
> - If whatever the blocked field misses costs at least a fixed energy per block, the bound is the worst level's, not the sum.

> **From the Lean**
> - `own_defect_le`, `own_period_log`, `own_torus_gap`, `gap_from_bottom` (OwnTorus/OwnTorus.lean:37, :46, :62, :93), from Seth Schultz's mid-slice identity; `dep_le_purity` (OwnTorus/Converse.lean:78). OpenAI's `History.partition_eq` keeps each cube's weight; the two volumes at one coupling is ym_gap's `PLAN.md` F6.
> - `tilts_nearly_independent`, `hidden_same_eff`, `hidden_not_mixed` (OwnTorus/Readings.lean:69, :162, :175): what the estimates bound, and the coin they can't see. `visible_or_fast`, `ladder` (OwnTorus/Visible.lean:91, :146). Open: the bottom, `ε₀ ≤ C e^(−ΔP)` uniformly in the cutoff, and the least energy of what the blocking misses.

## 16. Why the pull never lets go

There's one more thing we'd like to know about this force, which is why two charges can never be pulled apart. On a coarse grid, that's proved, and the reason is one you can see.

Remember that a square's field is whatever fails to close as you go round it. Glue two squares together, and the side they share is walked once each way, so it cancels. Fold six squares into a box, and there's no rim left at all. Whatever goes in has to come out. So a line of this field can never end.

But it can move. Change the sign of one side of the grid, and the line simply bends round it, and that costs nothing.

Now make two charges, pull them apart, and bring them back together. In the simplest version of the force, every line of field that passes through the loop they made flips a sign. If such lines were free to have, there would be nearly as many minuses as pluses, and every step apart would cost as much as the one before. The charges would never get free.

So does a line cost anything? Only if some square notices it. When the twists are loosely held, few squares notice, and the line slips between them. To catch it, you'd need a whole sheet of squares that notice, right across the grid, without a single tear.

That sheet has to have a square above every tile of the floor, because the line could come down anywhere. You can crumple the sheet, but its shadow still covers the floor, so it can never be smaller than the flat one.

There are many more crumpled sheets than flat ones, but every extra square has its price, and when the twists are loose the price wins. So catching the line gets harder and harder as the grid grows. The line goes through unnoticed, and the charges stay together.

That's proved for the strong force too, and for any number of colours. If you hold the twists tighter, more and more squares notice the line, and this argument stops working. What happens there is open.

Close the line on itself and you get a ring, held together by its tension. A ring like that can breathe, out and back again. If its action comes in whole steps, its mass, squared, climbs in equal steps of eight pi times the tension, the same for every spin and in any number of dimensions. On the grid the lightest closed orbit weighs four tensions, and for the part of the force that runs along time its sheet keeps the area law exactly. That the particles made of the force alone, the glueballs, are such rings is a reading.

> **On screen**
> - Six faces of a box: every side twice, once each way. Total 0.
> - A sheet over an L × L floor has at least L² squares.
> - Sheets with A squares: at most c^A of them, each with the weight ε^A, where ε = 1 − e^(−2β). When cε is under a half they add up to at most L²(576ε)^(L²).
> - So the loop of two charges fades like e^(−σ × area).
> - A ring of radius r and tension σ: M² = p² + (2πσr)². One breath has the action M²/4σ, so in whole steps of 2π, M² climbs by 8πσ. As operators: towers at ω(2a + 1) + 4ωn, ω = 2πσ, nothing in between.

> **From the Lean**
> - `breathing`, `tower` (ClosedLine/Breathing.lean:253, :200); `orbit_sweeps`, `orbitMass_weak` (ClosedLine/Tension.lean:52, :63). The tension with the space squares in is open (ym_gap `VortexDecay.VortexArea`); that a glueball is such a ring is not derived from the lattice.

## 17. Follow the collapse

How could anyone prove that a flow becomes infinite? A computer can follow the claimed collapse for a while, but soon the heart of the whirl is smaller than one square of its grid.

So zoom in, exactly as fast as the flow collapses. On that camera nothing runs away. Two sets of spiral waves turn against each other, and after one beat, every arm stands where its neighbour stood. The endless collapse has become one short loop of film.

A computer can find a loop like that, almost exactly. Then the authors bound every error, and claim that a perfect loop lies close beside the computed one. The file behind that step is the one that isn't public.

Next, a real flow has to fall into step with the loop. Most wobbles die away, but a few grow. If you start a little high you drift off above, and if you start a little low you drift off below. So somewhere in between is a start that stays.

The danger is that the stretching feeds the wobbles. In one place it feeds them, and in another it starves them. So average it first, all the way round and over one whole beat. What's left, they claim, is small enough for friction to absorb.

Whatever becomes of that proof, the idea has already travelled. In our grid of twists, the four sides of a square also tug in ways that have no fixed sign. When they were averaged first, for the simplest version of the force, the range where its mass is proved more than tripled.

> **On screen**
> - Lengths shrink like √(T − t), and time is counted by −log(T − t). One beat on that clock: 19 arms, each moved on by one.
> - Averaging first, for the simplest version of the force: the gap proved up to 1/8, then up to 2/5.

## 18. How the proofs end

Now put the endings side by side.

Zeros, sums, powers and ranks. These are four different proofs, and each of them turns at the same place. Something is changed at a few primes. The change is weighed at every prime, and at infinity. And the primes can never win more than infinity pays.

The project has written all four of those endings as one move, on one kind of object. It's a lattice that changes at a few primes, where whatever is lost at one place is made up at another.

The force and the fluid don't end on a balance like that. For them, everything hangs on whether something crosses a threshold. For the force, that's still open.

So take the four endings that do agree, and strip away everything they don't share. What's left is one lattice and one prime. The lattice gets sparser, then it gets denser, and the two cancel. What is that object? And why would it have anything to do with physics?

> **On screen**
> - Change at the primes + change at infinity = 0.


---

# Part Three: What they have in common

## 19. What a loop leaves behind

Carry an arrow around a loop, and keep it as straight as you can the whole way. When you get home, it may have turned. We met this on a small square in the first part. What a loop leaves behind has a name. It's called the holonomy.

The easiest place to see one is on a ball. Start at the north pole, with an arrow that points along a line of longitude. Slide it down to the equator, then a quarter of the way around, and then back up to the pole. You never once turned it, and it comes back pointing a quarter turn away from where it began. The turn didn't happen at any one place on the trip. It belongs to the loop.

That's what makes a holonomy worth measuring. People can disagree at every single point about which way is up, and they'll still agree about the loop. In the strong force, it's the only thing that's real.

There's a loop at every prime, too. It isn't a path that you can walk. On the clock of a prime, raise every number to that prime's power, and every hour of the clock comes back to where it was. So you've gone round and come home. But whatever lives above the clock can come back changed. That change is called Frobenius, and it's the holonomy of the prime.

A holonomy can be a complicated thing. It might turn many directions at once, and how you write it down depends on how you've drawn your axes. But there's one number in it that doesn't depend on anything like that. It's called the trace, and for a simple turn, it's twice the shadow of the angle.

So every loop has one honest number. Go round a square of the strong force, or once around a prime. Each time, what you can measure is the trace of a holonomy.

> **On screen**
> - The ball: an eighth of the sphere, area π/2, and the arrow comes back turned by π/2.
> - Change the axes by g: U becomes g U g⁻¹, and tr(g U g⁻¹) = tr U.
> - A turn by θ in SU(2): tr U = 2 cos θ.
> - The loop at p: z → z^p. On the clock itself z^p = z.

> **From the Lean**
> - `HasGaloisRep`, `GlobalHolonomy` (Definitions/Def_U64_GluedGenus.lean:291, :305): every eigen-system of the steps is the system of Frobenius traces of a representation whose dimension is the rank.
> - `hole_is_blind` (GluedHole.lean:155): the hole sees g·P·g⁻¹ as P.

## 20. A law that only looks nearby

Here's an empty universe that's curled up, so that in two of its directions you come back to where you started. Every point of it sits on a little doughnut.

How large is it? You'd think you could just go and measure. But now take a second universe, in which you have to go round twice before you're home, and everything you pass is there a second time. If you lived in that one, and you could only look at what's around you, you'd never know. Every patch of it is a copy of a patch of the first.

Einstein's equations are in the same position. They say how each point of space gets on with the points beside it, and they don't say anything else. So if the first universe obeys them, the second one has to obey them as well. It's called a cover of the first.

How many covers are there? Unroll the doughnut, and it's a grid, in which every point of the grid is home. To make a cover, keep some of those points, and say that only they are home. A loop that used to close doesn't close any more. It takes you to another sheet, and that's what the loop leaves behind. If you keep half of the points, there are three ways to do it. If you keep a third, there are four. For a prime, there's always one more than the prime.

Now see where the primes come in. A cover six times as large can be made in two goes, first by two, and then by three. A cover five times as large can't be split up like that. So the primes are the covers that you have to make in a single go. Nobody put them into Einstein's equations. You get them from any law that only looks nearby, as soon as space closes up on itself.

One thing does change. In a universe like this one, the doughnut grows as time goes by, so its size is the clock. A cover that's five times as large is the same universe with its clock moved on, and it's moved on by the logarithm of five. So a prime is a tick of time.

> **On screen**
> - Home is the grid of (m, n). Keep half: m even, or n even, or m + n even. 3 ways. Keep a third: 4 ways. Keep one in p: p + 1.
> - 12 = 3 × 4 covers of size six. Every one is a cover by three of a cover by two.
> - The doughnut's area is the clock: t. A cover of size n has the area n·t, so log t has moved by log n. log 6 = log 2 + log 3.
> - The universe: two directions curled into a doughnut, one more in a circle, and time (Robert Gowdy's).

> **From the Lean**
> - `cover_isGowdySolution`, `hecke_covers` (HoleCover.lean:213, :240): every cover of a solution of Einstein's vacuum equations is a solution, and at p there are p + 1 of them, with the clock moved by log p.
> - `cover_count_all` (CoverL.lean:178): the number of covers of size n is the sum of the divisors of n. `coverAll_coprime` (CoverAll.lean): covers of sizes with no common prime are made in two goes, each once.

## 21. Add up all of them

If you can't tell which cover you're living in, the fair thing is to count them all. So let's add them up.

What do we add? Take a wave, one that gives a number to every shape a doughnut can have. There are special ones that ring like the notes of a drum, and we'll come to the drum later. Take one of those, and add up its numbers over the three covers of size two. You get the wave back again, multiplied by a number. Do the same over the four covers of size three. The wave comes back once more, with another number. At every prime there's one number, and it belongs to that wave.

The simplest wave of all gives every shape the same. Then you're only counting, and at five you count six. That's the one we'll call light.

Now stay at one prime, and take covers of covers. At five there are the ones of size five, then twenty-five, then a hundred and twenty-five, and so on without end. Let the larger ones count for less, and add up the whole tower. Some of them can be reached by more than one road, and once you've allowed for that, the total is very short. It's one over a quadratic, with the wave's number in the middle, and the prime at the end.

What about the other primes? The covers by two and the covers by three don't get in each other's way. Every choice at two goes with every choice at three. So lay the twos along one edge and the threes along another, and the total is an area. Bring in the fives, and it's the volume of a box. There's one side for each prime, and they multiply. That's Euler's product. It says that the primes can't see one another.

So the sum over every cover, of every size, is the product of what each prime does alone. That sum has a name. It's called an L-function, and it's what the great questions were about. The function whose zeros Riemann asked for, and the one whose flatness gives you the rank of a curve, are both of this kind. For a wave of the doughnut, it's one universe, added up over all the universes that Einstein's equations can't tell from it. And if the wave is light, the sum just counts them, and it's Riemann's own function, twice.

There's a catch. The sum is only good on one side of Riemann's strip. Inside the strip, where the zeros are, the covers come too thick and fast to add, and you have to carry the function on from where it's good. So the product alone can't tell you where a zero is. What settled that was the balance in Part Two.

Remember that the size of a cover is its clock. So when you let the larger ones count for less, you're really listening to them go by in time, and choosing a pitch to listen for. The height of a zero is a pitch.

> **On screen**
> - At p, for a wave ψ: the sum of ψ over the p + 1 covers is λ·ψ. For light, λ = p + 1.
> - The tower at p, with xᵏ for the covers of size pᵏ: 1/(1 − λx + px²). For light at five: 1 + 6x + 31x² + 156x³ + … = 1/((1 − x)(1 − 5x)).
> - All covers of size n, weighed by n^(−w): Σ = ∏ over p. For light: ζ(w) · ζ(w − 1), with 1, 3, 4, 7, 6, 12, … covers of size 1, 2, 3, 4, 5, 6, … .
> - n^(−s) = e^(−s·log n): log n is the clock, and the height of s is the pitch. The sum itself is good for large s. The zeros are where it has been continued to.

> **From the Lean**
> - `cover_hecke` (HoleCover.lean:254): the sum over the p + 1 covers. `cover_euler` (CoverEuler.lean:73): the tower is one over the quadratic.
> - `wave_cover_sum`, `cover_product`, `vacuum_cover_sum` (CoverL.lean:125, :164, :188): the sum over all covers is the wave times its L-function, it's the product over the primes, and for light it is ζ(w) ζ(w − 1).
> - `wave_laplace` (CoverClock.lean:112): the L-function is the sum over the covers, transformed in the clock.

## 22. A number and its inverse

Every prime has left us with a quadratic, and a quadratic has two roots. Measure them against the square root of the prime, and one is always the inverse of the other. So all that a prime does comes down to a number, and one over that number, and what the two of them add up to. That sum is the trace. Everything in the rest of this film depends on it, so forget the primes for a minute, and let's look at it by itself.

Try it with two, and then with three, and then with a hundred. Then try it with one. However you choose, if you stay with positive numbers the sum never comes out below two.

There's a picture that shows why. Draw a rectangle whose sides are the number and its inverse. Its area is always one. The sum we want is half the way around it. Of all the rectangles with the same area, the square has the shortest way around. So the smallest sum is two, and you only get it when the number and its inverse are the same.

Now be stubborn, and ask for less. Ask for a number which, added to its inverse, gives one and a half. Nothing on the line will do. But there is an answer if the number is allowed to leave the line. Put it on a circle of radius one. Then its inverse is its mirror image, straight below it. When you add the two, the heights cancel, and what's left is twice the shadow on the line. A shadow on this circle can be anything up to one. So every sum that we couldn't reach before is here.

So there are two kinds of holonomy, and you can tell them apart by the trace. If the trace is more than two, the pair is on the line, one large and one small. One direction is stretched and the other is squeezed. That's a zoom. If the trace is less than two, the pair is on the circle, and everything turns. And if it's exactly two, both of them are one. Nothing grows and nothing turns, and the most it can do is slide. We'll call that the edge.

There's one thing you can do that never changes the trace, and that's to trade the number for its inverse. We'll call that the flip. On the line it swaps large for small. On the circle it's a mirror.

A square of the strong force can only turn. A prime can do either. So each time we meet a loop we'll ask the same question. Is its trace more than two, or less?

> **On screen**
> - x + 1/x = t. For x = 2, 3, 100, 1: t = 2.5, 3.33, 100.01, 2.
> - Why t ≥ 2: x + 1/x − 2 = (√x − 1/√x)², and a square is never negative.
> - t = 1.5: x = 0.75 ± 0.661 i, with |x| = 1.
> - Zoom: x = e^u, and t = 2 cosh u > 2. Turn: x = e^(iθ), and t = 2 cos θ < 2. Edge: x = 1, t = 2. The slide (1 n; 0 1) has trace 2 as well.
> - The flip: x → 1/x leaves t alone.

> **From the Lean**
> - `spin_vertex_boosts` (CascadeSpins.lean:144) uses exactly this trace, and 4 < tr² as the test.
> - `ramanujan_iff_sky_turns` (Sky.lean:373): less than two is a turn.

## 23. It's a black hole

Take a spinning black hole, and measure every distance from its centre in units of its spin. Light aimed straight outward has a hard time near a hole. Whether it gets anywhere depends on where you stand, and the rule turns out to be one we know. Take your distance, and add its inverse. Compare the sum with one fixed number, which is set by how much mass the hole has for its spin. If your sum is larger, the light gets away. If it's smaller, the light is carried in.

Where the two are equal, light hangs still. Those are the horizons. There are two of them because a number and its inverse have the same sum. The outer horizon and the inner horizon are a pair, and the flip trades one for the other.

Turn the mass down, and leave the spin alone. The fixed number falls, and the two horizons come together. When it reaches two, they meet, and the hole there is perfectly cold. Turn it down further, and there's nowhere left for a horizon to be. A distance plus its inverse is never less than two, so from everywhere light gets away. The pair hasn't vanished, though. It's gone from the line to the circle, as it always does.

Now go back to the covers. We added up everything that one prime can do to a universe, and the total was one over a quadratic. A total like that blows up in two places. Read those two places as distances, and they're the two horizons of a spinning black hole. It's the same quadratic, term for term. The wave's number is four times the mass, and the root of the prime is twice the spin.

Nobody arranged that. We started with Einstein's equations, asked about covers, and added them up. And at every prime, the answer is the function that tells you where a black hole keeps its horizons. The horizons are where the covers pile up without end.

For light, the outer horizon is as many times further out as the prime itself. At five it's five times as far. So from one horizon to the other is the prime's own tick of the clock.

An L-function has a mirror in it, and the mirror swaps its left side for its right. At a single prime, what it swaps is the two horizons. One place stays where it is, and that's the sphere halfway between them, as many times further out than the inner one as the outer one is than it. That sphere is Riemann's line. So the line he drew in eighteen fifty-nine runs inside a black hole, between its horizons, at every prime.

It's also the line that levelled the seesaw in Part Two. There, a lattice changed at a few primes had to be paid for by infinity. Give infinity the weight that a prime carries in Riemann's sum, and ask when the payment comes out exact. For the lattice in the proof about curves, for the quaternion shift at a prime, and for the flags in the proof of Beal's conjecture, the answer is the same: exactly on Riemann's line, and nowhere else. So the half that levels the seesaw, the half of the line, and the sphere between the horizons are one condition. The weight at infinity is put in by hand. Nothing yet says, from the lattices alone, why it should be that one.

It isn't only primes. Any holonomy on two directions has a hole of its own, with a quarter of the trace for its mass. If the holonomy zooms, the hole has both of its horizons. If it's at the edge, they've met. And if it turns, the hole has more spin than its mass can hold, and it has no horizon at all. The three kinds of loop and the three kinds of hole are the same list.

And once you have the hole, everything that a black hole has belongs to the prime as well.

A black hole has an entropy, which is the area of its horizon. Here there are two horizons, and their entropies are in the proportion of the two eigenvalues. A black hole has a temperature, and ours has one too. When the pair closes up, the temperature falls to nothing. A black hole keeps books, so that when it swallows something, the mass, the spin and the heat all balance. These do, all the way up the primes. Put a black hole in a box, and it has a free energy, which Einstein's own equations give you. Take its slope, and you get the quadratic of the prime.

And where is it perfectly cold? When the two horizons close up on the sphere between them, on Riemann's line. You can read each of his zeros as that cold hole, spun past its limit by just as much as the zero is high.

These are identities, and they're proved one after another. So a prime isn't just a number that can't be divided. It has a size, a temperature and an entropy, and it keeps books.

And it can be on either side of the edge, with horizons or without. So which is it?

> **On screen**
> - All the covers at p: 1/(1 − λx + px²). With x = 1/(2r) the bottom line is r² − (λ/2)r + p/4, over r². That is r² − 2Mr + a² with M = λ/4 and a = √p/2.
> - The mirror s → 1 − s is r → a²/r. It swaps α/2 and β/2, and leaves r = a = √(r₊r₋) alone. On r = a: x = p^(−½).
> - Infinity weighted by c = |N^(−s)|² = N^(−2 Re s). Level exactly when c = 1/N, which is Re s = ½, which is r = 1/(2|N^(−s)|) = √N/2 = a.
> - Light aimed outward moves with the sign of r² − 2Mr + a². With x = r/a this is a·r·(x + 1/x − t), where t = 2M/a.
> - Any holonomy on two directions, with trace t: M = t/4 and a = ½. For t > 2 there are two horizons, for t = 2 one, for t < 2 none.
> - At a prime, eigenvalues α, β with α + β = λ and αβ = p. The hole: M = λ/4, a = √p/2, horizons α/2 and β/2.
> - For light at five: 5 and 1, so horizons 2.5 and 0.5, with M = 3/2 and a = √5/2.
> - Entropies πMα and πMβ. Their product is π²M²·p.
> - dM = (κ/8π) dA + Ω dJ. Cold at α = β, which is the line ½.
> - A zero ½ + iγ: M = ½ and a² = ¼ + γ².

> **From the Lean**
> - `euler_pole_iff_horizon` (CoverEuler.lean:165): the sum over the covers at p has a pole exactly at a horizon. `vacuum_poles` (:178): for light, p/2 and ½.
> - `inversion_is_reflection`, `critical_radius`, `rung_boost` (CoverClock.lean:135, :148, :206): the mirror swaps the horizons, the line is the sphere r = a strictly between them, and their ratio is p. The three are for light's hole and any p > 1.
> - `modular_hole` (ModularHole.lean:188): every real 2 × 2 matrix of determinant one is a hole with M a quarter of its trace. Turn, edge and zoom are too much spin, cold, and two horizons.
> - `kerrDelta_hole` (HeckeHoles.lean:78): Δ(λ/4, √q/2, r) = ((2r)² − λ(2r) + q)/4.
> - `cardy_eq_area`, `entropy_product` (FabricEntropy.lean:199, :224). `first_law_high` (HawkingRungs.lean:528). `hasDerivAt_offShell` (HorizonFreeEnergy.lean:98), for the hole in a box.
> - `cold_rung_wired` (ThermoHalf.lean:183), `zero_rest_hole` (HawkingRungs.lean:809).
> - `one_half`, `quot_balanced_iff`, `cd_balanced_iff`, `flags_balanced_iff`, `radius_mirror` (HalfBalance.lean): the curves' lattice, the quaternion shift and Beal's flags balance with infinity exactly on the line, the mirror is the hole's inversion, and it swaps the horizons. The weight at infinity is put in, not derived.

## 24. A count can't be negative

Let's take a curve, and see which side its primes are on. Here it is on a clock with five hours. Try every place on the clock, and eight points fit. You'd expect about six, so the count is over by two. That difference, with its sign, is the trace.

Now for the reason behind it. The loop at five raises every coordinate to the fifth power. The hours of the clock come back to where they were. But the curve has endless further points, in larger number systems, and those get moved. So the eight points we counted are exactly the ones that the loop leaves in place.

What does the loop do to the rest? For this curve we can draw it exactly. Roll up the square grid into a doughnut. Going round the prime once multiplies the doughnut by one particular point of the grid. That turns it, stretches it, and wraps it over itself five times.

Which points stay where they are? The ones where going round and standing still come to the same place, so that the difference between the two is nothing. And that difference is a map as well. It wraps the doughnut over itself a certain number of times, and the points it sends to nothing are exactly that many. The number is an area on the grid, and it comes to eight. So the count on the clock is the size of a map.

You can do this with any mixture. Go round so many times, add standing still so many times, and you have another map with another size. Write the size as a formula in those two numbers. It's a quadratic, and the trace is in the middle of it, with the prime at the end.

Now you can see what the quadratic is not allowed to do. If it crossed the line, it would be below the line in between, and there'd be a mixture whose size was less than nothing. But the size is a count. It's how many times one surface wraps over another. A count can't be negative. So the quadratic can never cross the line.

That settles the trace. Measured against the root of the prime, it's never more than two. So the holonomy of a curve is on the circle, at every prime there is. It can turn, but it can't zoom. And we know why. Something is being counted.

For a black hole, that same quadratic is the speed of light going outward, and nothing stops it from being negative. That's what a trap is. For a curve it's a size, so there's never a trap. No curve, at any prime, has a horizon.

> **On screen**
> - y² = x³ − x on five hours: (0,0), (1,0), (2,1), (2,4), (3,2), (3,3), (4,0) and the point at infinity. 8 = 5 + 1 − a, so a = −2.
> - Once round is multiplication by F = −1 + 2i on the square doughnut. |F|² = 5, and the trace F + F̄ = −2.
> - Left in place: |1 − F|² = |2 − 2i|² = 8. Twice round, on the larger clock of 25: |1 − F²|² = 32.
> - Size of m + nF: m² + a·mn + p·n². Here m² − 2mn + 5n² = (m − n)² + 4n².
> - Never negative ⟹ a² − 4p ≤ 0 ⟹ |a|/√p ≤ 2. Here 2/√5 = 0.894.

> **From the Lean**
> - `weil_bound` (CastelnuovoSeveri.lean:56): from a size that is never negative, (N − q − 1)² ≤ 4g²q.
> - `hasse_bound`, `spin_circle` (SpinCircle.lean:113, :93). `exists_gaussian_frobenius` for this curve.

## 25. A lattice changed at one prime

A cover is a change that you make at one prime. You throw out all but a fifth of the grid, and the clock pays for it, by the logarithm of five. Could you make a change at one prime and leave the clock alone? You'd have to bring in as many points as you threw out. Start with the simplest lattice there is, the square grid.

Its points are numbers that you can multiply. Multiply all of them by this one point, and the whole grid turns, stretches, and lands on some of its own points. These are the gold ones. Inside each gold square there are five points of the old grid, so keeping only the gold costs exactly a factor of five.

If you multiply by that point's mirror image instead, you get another copy, just as sparse, but leaning the other way. We'll colour that one purple. Now pick up the whole grid, and turn it until its purple points land on the gold ones. The two copies are the same size, so no stretching is needed. It's a pure turn.

So now we have two grids, the old one and the turned one, and they share the gold points and nothing else. That's one step at the prime five. You go down to the gold points, which loses a factor of five, and then up into the new grid, which wins it back. And only the prime five can tell the two grids apart. Take any new point, repeat the hop out to it five times, and you're standing on gold.

On this grid, some primes don't have a step. For three there's no point at the right distance. But there are better lattices. Double this one, and you have one in four dimensions that takes a step at every prime but two. Double it again, and you're in eight dimensions, with E eight, and it takes a step at every prime there is.

Now count the steps. Out of E eight, at the prime two, there are a hundred and thirty-five. At three there are more than a thousand. Those aren't random numbers. The loop at a prime has a holonomy here as well, and it acts on eight directions, as many as the crystal has. Its trace is the number of steps. At every prime, the count of the ways out is the trace of the way round.

And the covers are still in there. In four dimensions, the number of steps at a prime is the number of covers, multiplied by itself. In eight dimensions it's the number of covers again, multiplied by two more numbers of the same kind. So the crystals are what you get when you take the doughnut's covers and keep doubling.

Over a different kind of number system, there's a name for an object like that. It's changed at one place, it's balanced by another, and its changes are the traces of a holonomy. It's called a shtuka, and it's what the Langlands program runs on. Over the ordinary whole numbers, nobody had one.

This is it. In two, four and eight dimensions, it's proved with nothing assumed. And we can say more than that it exists. We can say where its step comes from, and we can say what it is.

> **On screen**
> - Multiply by 2 + i: (m, n) → (2m − n, m + 2n). |2 + i|² = 5. The turn: (2 + i)/(2 − i) = (3 + 4i)/5.
> - Down by 5, up by 5, and 0 at infinity.
> - Z² → D₄ → E₈: 2, 4, 8 directions. 4, 24, 240 nearest points.
> - Steps out of E₈ at p: 1 + p + p² + p³ + p⁴ + p⁵ + p⁶ + p³. At 2: 135. At 3: 1120. At 5: 19656.
> - Covers: 1 + p. Steps out of D₄: (1 + p)(1 + p), at every odd p. Steps out of E₈: (1 + p)(1 + p²)(1 + p³), and at two 3 · 5 · 9 = 135.
> - The holonomy at p: the 8 × 8 matrix diag(1, p, p², p³, p⁴, p⁵, p⁶, p³). Its trace is that count.

> **From the Lean**
> - `AbsShtuka` (AbsoluteShtuka.lean): the definition is this project's own, because none had been published. One leg, equal indices down and up, the neighbour counted among the steps, and the counts equal to Frobenius traces. Away from p the two lattices agree (`agree_off_legs`).
> - `doubling_run` (HurwitzShtuka.lean:756): Z² → D₄ → E₈, one leg, balance 0 with infinity, Frobenius equation, no hypothesis.
> - `frob_e8_diagonal` (GlobalHoles.lean:32), `globalHolonomy_rank8` (E8Holonomy.lean:135).
> - `GaussianShtuka`: `rot_isometry`, `M_eq_map_rot`, `inf_eq`.

## 26. A step is a change of speed

Now for where the step comes from. Take a flat crystal, with two directions of space. Throw out half its points, and bring in new ones halfway between. You get a different crystal. In the first one the beads touch, and in the second they never do, so no amount of turning will make them match.

Add two more directions to both of them, one of space and one of time. We'll call that the plane of the step. It allows a new kind of move, a change of speed. Seen from a moving train, one ray of light is stretched to twice its length and the opposite ray is squeezed to half.

On its own, the change of speed misses the grid half the time. But slide the crystal a little beforehand, and slide it again afterwards, and every one of the misses is made up. So the two crystals are one lattice in space and time, seen at two different speeds.

That's proved for every lattice of this kind, and for every prime. A step at a prime is a change of speed, by exactly the logarithm of that prime. So the step isn't something we had to put in by hand. It's special relativity, in one extra plane.

And we've met that logarithm before. It's the tick between a universe and its cover, and it's the distance from one horizon to the other. The prime is doing the same thing every time. It moves you along by its own logarithm, and the direction it moves you in has time in it.

Physicists have a rule called the double copy, which says that gravity is light squared. For two bodies flying past each other, it means that gravity's kick is light's kick with the change of speed doubled. Do that to a step, and you get the step at the prime squared, less the prime. It fades faster than light's, as gravity should.

Now take the step apart into its three moves, and find the hole that belongs to each. A slide is exactly at the edge, so its hole is perfectly cold. The change of speed is a zoom, a prime and one over the prime, so its hole has two horizons, and it's one of light's. Then comes the second slide, and it's cold again. So a single step is a cold hole, a hole of light, and a cold hole.

And now you can go for a walk. Step from one lattice to another, at whatever primes you like, and in the end come home. All those changes of speed add up to one symmetry of the big lattice. That's a loop, and what it leaves behind is a holonomy.

> **On screen**
> - x² + xy + 6y² and 2x² + xy + 3y². Nearest points at 1, and at √2.
> - Add uv, one direction of space and one of time. The change of speed: (u, v) → (p·u, v/p), which leaves uv alone.
> - log p, three times: the clock of a cover, log(r₊/r₋) of light's hole, the change of speed of a step.
> - Gravity at q: λ² − 2q, the step at q² less q. For light it is 2q cosh(2η), twice the rapidity. It fades faster: 2q/(q² + 1) < 2√q/(q + 1).
> - The step at p: slide, change of speed by log p, slide. It carries L′ + plane onto L + plane.
> - The three holes: trace 2, trace p + 1/p with horizons p/2 and 1/(2p), trace 2.
> - A closed walk: one symmetry of L + plane.

> **From the Lean**
> - `map_nbrIso` (Rank18.lean:392): every even lattice, every p. `boostU_lorentz` (:180).
> - `step_holes` (HoleStep.lean:145): the two slides are cold holes, and the change of speed is light's.
> - `Walk.plane` (ShtukaStep.lean:215): a walk of steps is one isometry, and a closed walk is a symmetry of L + plane.
> - `gravity_eq_hecke`, `gravity_vacuum`, `gravity_decays_faster` (DoubleCopy.lean:49, :53, :97). On the step's side it is an identity of the Hecke recursion; the double copy of physics (Arkani-Hamed, Huang and O'Connell) is cited, not checked.

## 27. Gluing squares builds the hole

We've found a hole at every prime by adding up covers. Here's another way to make one, and it starts with the little squares of the strong force.

Look at the hole right at its horizon. It spins in a plane, and the spin comes to a certain angle. So the plane carries a turn. We know something else that's a plane with a turn on it. It's one square of the grid, with its holonomy. So read each plane of the hole as one square, and its spin as the holonomy of that square.

The black holes in our sky spin in one plane. Each of them is one square, and it lives in four dimensions. Now glue on a second square, along a shared side. There's a second plane, at right angles to the first, and it can turn by an angle of its own. That's a black hole in six dimensions. Every square that you glue on adds two dimensions, and one more way to spin. Robert Myers and Malcolm Perry found these holes in nineteen eighty-six.

And now you can read the whole hole off its squares. Every square has one honest number, its trace. Square those numbers and add them up, take away one half, and you have the heat of the hole. Multiply them together instead, and you have the area of its horizon. The heat adds up, square by square, and the area multiplies.

It works for any number of squares, with any turns you like. However you glue them, you get a solution of Einstein's equations. So the thing that the strong force is made of, and the thing that gravity makes in higher dimensions, are glued from the same pieces.

There's one thing that the hole forgets. You can spin each square about an axis of its own, and the hole doesn't notice, because it only keeps the traces. How the squares lie to each other is lost. So a black hole is the glued squares at rest. The strong force is what they do when they move.

And look at our own grid, with its three directions of space and one of time. At every side of it, three planes of squares meet. Glue three planes together, and the hole you've made is in eight dimensions.

There's one more hole in here, and it belongs to the whole grid at once. Close the grid up, so that whatever goes out at one side comes back in at the other. Now some of the force can get caught. It runs in a thin tube, out through one side and in through the other, with no end to let go of. In the simplest version of the force, two tubes can undo each other, and one can't. So there are two sorts of state, with nothing caught, and with one tube left over. Weigh up all the states of each sort, and you have two numbers. Take them as two horizons, the outer one for nothing caught and the inner one for the tube, and you have a hole.

What does it tell you? If the tube were free, the two weights would be the same, and the hole would be cold. If the tube is dear, the inner horizon shrinks away. On a coarse grid that's what happens, and you can say how fast. Every little square that the tube sweeps over shrinks it again by the same share.

And that's how the strong force holds on. To pull two charges apart you have to drag out a tube between them, and you pay for every square it sweeps. So a force that never lets go is a hole whose inner horizon has closed. It's proved on the coarse grid. On the fine grid of the world we live in, it's still open.

Glue the squares of the strong force into a whole surface, and something remarkable happens. In two dimensions everything can be worked out, so let's do it there.

Take the simplest version of the force, where the arrow turns in three dimensions, and glue its squares into a doughnut. Every way the field can sit is a mixture of notes, one for each spin, and gluing two squares along an edge just multiplies their notes. Now cut the grid finer and finer, keeping the area fixed. Each note settles into a plain fading, at a rate set by its spin.

Then do what we did with the covers. Add up the doughnut over every area, letting the larger ones count for less. What comes out is Riemann's function, at twice the point. Sew on a handle, and the function slides along by two. Shrink the area to nothing, and a surface with two handles is worth exactly ζ of two, which is pi squared over six.

That number has a second life. On a surface with two handles, a field is flat if going round any loop leaves nothing behind. Ask how much room there is close to the flat fields, against the room close to doing nothing at all. As you close in, the answer is the same ζ of two, and with g handles it's ζ of two g minus two. Edward Witten found that number in the volume of the flat fields. Here it comes as a limit. That it's a volume isn't proved.

The force with three colours does just as well. Its doughnut adds up to Riemann's function times the one that sorts primes by their remainder on dividing by three, the arithmetic of the hexagonal grid. And every prime gets a doughnut of its own, whose area is the logarithm of the prime, squared, over twenty-four.

None of this puts a zero on the line. The doughnut's zeros sit on their line because Riemann's do, and that was settled in Part Two. What it shows is that the strong force, glued into a surface, counts the way Riemann does.

> **On screen**
> - A plane with spin a at the horizon r: U = (r + i·a)/√(r² + a²), and ½ tr U = r/√(r² + a²).
> - Heat: κr + ½ = Σ (½ tr Uᵢ)². Area, against a hole with no spin: ∏ 1/(½ tr Uᵢ)².
> - Our hole at five: (½ tr U)² = 0.833, so κr = 0.333.
> - Squares 1, 2, 3, 4, … make holes in 4, 6, 8, 10, … dimensions.
> - The whole grid, closed up, with sides of m: Z is the weight of all the states, and W the weight with one sheet of squares twisted. r₊ = (Z + W)/2 with nothing caught, r₋ = (Z − W)/2 with a tube.
> - On a coarse grid r₋/r₊ ≤ X^(m²): one factor X for each of the m² squares that the tube sweeps, with X = 1152 (1 − e^(−2β)).
> - Spin k fades at the rate k(k + 2)/2. The doughnut: Σ e^(−k(k+2)t). Shifted, Σ over n ≥ 1 of e^(−n²t).
> - ∫ t^(s−1) Σ e^(−n²t) dt = Γ(s) ζ(2s). With g handles: Γ(s) ζ(2s + 2g − 2).
> - Two handles, no area: ζ(2) = π²/6 = 1.645. Three: ζ(4) = π⁴/90. With a twist of flux: times (1 − 2^(3−2g)).
> - Room near the flat fields over room near the identity → ζ(2g − 2).
> - Three colours: Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s)). The doughnut of a prime: area (log p)²/24, so 0.020, 0.050, 0.108 at 2, 3, 5.

> **From the Lean**
> - `temperature_is_plaquettes`, `area_is_plaquettes`, `glue_plane`, `every_glue_is_a_hole`, `hole_is_blind`, `drop_limit_is_hole` (GluedHole.lean:78 to :184).
> - `mpMetric_isVacuum` (MyersPerryVacuum/Vacuum.lean:250): each of them solves Einstein's equations.
> - `sheet_hole`, `sheet_levels_flux` (SheetHole.lean:274, :256): on a grid with even sides, at every strength of the force, the weights without and with the tube are the two horizons. Calling two weights horizons is a change of variables.
> - `sheet_horizon_ratio_le` (:305), the inner horizon closing with the area, and `wilson_le_sheet_spin` (:327), the loops held down by the hole, are not. The first needs a coarse grid. The second holds at every strength.
> - `mellin_ymTorus`, `area_duality`, `riemannHypothesis_iff_ymTorus` (YangMillsTheta/AreaTransform.lean:93, :180, :287), `lattice_yangMills_zeta` (LatticeZeta.lean:49), `surface_glue` (GenusGlue.lean:212), `mellin_ymGenus`, `tendsto_zero_area` (GenusZeta.lean:77, :198).
> - `zeta_from_flat_connections`, `map_hol` (FlatConnections.lean:508, :365). Witten's reading of ζ(2g − 2) as a volume, and Narasimhan–Seshadri, are not proved; `zeta_and_stable_bundles` takes Narasimhan–Seshadri as a hypothesis.
> - `mellin_su3Torus_eq` (EisensteinCount.lean:524), `tendsto_prime_torus` (HeckeLimit.lean:204).
> - The zeros of these transforms are on their line by `RH.riemann_hypothesis`, not by an argument from the gauge theory.

## 28. Counting the dimensions

We should be careful here, because there are three different kinds of dimension in this story, and they're easy to mix up.

The first belongs to the crystal. Every one of its directions counts with a plus sign. You begin with one bit and double it, and you go through one, two and four directions to eight, which is E eight. After that, crystals this perfect only come in eights. There's sixteen, twenty-four, thirty-two, and it never ends. In eight dimensions there's only one of them. In sixteen there are two, and in twenty-four there are twenty-four.

Each of them can be read off a code, a set of patterns of bits. At eight it's the code of the cube's faces that we'll meet in Part Five, with sixteen patterns, and it gives E eight. At sixteen, two copies of that code give E eight beside E eight, and a second code gives the other crystal. The two codes have exactly the same number of patterns of every weight, and still the crystals differ. At twenty-four it's Marcel Golay's code, four thousand and ninety-six patterns, no two of them closer than eight bits. Built straight, it gives one of the twenty-four crystals, the one with forty-eight short points. Built with one twist, it gives John Leech's crystal, which has none.

The second is the crystal with the plane of the step added, one more direction of space and one of time. So each of them goes up by two. Eight becomes ten, sixteen becomes eighteen, twenty-four becomes twenty-six. And here something lovely happens. In each of those there's only one lattice left, because all the ones that looked different below are the same thing at different speeds. If you've heard of string theory, you may know these numbers. Strings live in ten dimensions, and in twenty-six. At eighteen, two different string theories turn out to be one.

The third belongs to the black hole, and it's made of planes. Each plane is two dimensions. The hole can spin in every plane but one, and that one is the plane of time and of the distance out from the hole. In Part Four we'll see what it becomes in imaginary time: a disc, with the horizon at its centre, and time the angle round it. So a hole in eight dimensions is four planes, three to spin in and one for time. In sixteen it has seven to spin in, in twenty-four it has eleven, and in thirty-two it has fifteen, and each time one more for time. If you add the plane of the step, each of them gains one.

Now take the state in which every crystal counts the same. No step ever changes it, so it's light. Look at its holonomy at a prime. It acts on as many directions as the crystal has, and its eigenvalues come in pairs, and every pair is a pair of horizons. In eight dimensions there are four pairs. Three of them are warm, and one is perfectly cold. In sixteen there are eight pairs, in twenty-four there are twelve, and in thirty-two there are sixteen. Each time only one of them is cold. The warm pairs are as many as the planes that the hole can spin in. Count the cold one too, and you have the planes of the hole after the step has added its own.

Now do for light on a crystal what we did for the covers, and add it up over all the primes. What comes out is Riemann's function, once for every direction of the crystal. In eight dimensions there are eight copies, side by side. So his zeros are on the crystal eight times over. They stand on seven lines, one step apart like the rungs of a ladder, and the middle rung is there twice. Go up two dimensions, and the whole ladder moves up a step, with a new rung at the bottom and a new one at the top.

In eight dimensions there seems to be nothing but light. The crystal is alone, so every step comes back to it. At least, that's all there is if you only ask which crystal you've reached, and not which way it's facing. From sixteen on, there's more than one crystal, so there's something besides light.

In sixteen there's one new state. Go round a prime with it, and you get sixteen eigenvalues. Eight of them we know already. They're the holonomy of light in eight dimensions, three warm pairs and a cold one. The other eight are new. They come from one pair that turns, at four different sizes. The numbers in that pair are the ones Ramanujan wrote down in nineteen sixteen. Keep them in mind, because E eight will turn out to have been hiding them. So the world of sixteen keeps the whole of eight inside it, and adds a turn.

> **On screen**
>
> | Crystal, all space | Crystals like it | Its code | With the plane of the step | The hole's planes of spin | With one more | Pairs in light's holonomy |
> |---|---|---|---|---|---|---|
> | 8 | 1 | Hamming [8, 4, 4] → E₈ | 10 = 9 + 1 | 3 | 4 | 4: 3 warm, 1 cold |
> | 16 | 2 | Hamming² → E₈ ⊕ E₈, and d₁₆⁺ → D₁₆⁺, one weight count W₈² | 18 = 17 + 1 | 7 | 8 | 8: 7 warm, 1 cold |
> | 24 | 24 | Golay [24, 12, 8]: straight → 48 roots, A₁²⁴; twisted → Leech, none | 26 = 25 + 1 | 11 | 12 | 12: 11 warm, 1 cold |
> | 32 | very many | RM(2, 5), QR(31): 64 roots; glued, none | 34 = 33 + 1 | 15 | 16 | 16: 15 warm, 1 cold |
>
> - Light's holonomy in dimension n: 1, p, …, p^(n−2), and p^(n/2 − 1) once more. Proved for every one of them.
> - Light on E₈, over all primes: ζ(s) ζ(s−1) ζ(s−2) ζ(s−3)² ζ(s−4) ζ(s−5) ζ(s−6). Its zeros in the strips are on the lines ½, 1½, 2½, 3½ (twice), 4½, 5½, 6½.
> - Up the ladder: L(n + 2)(s) = ζ(s) · L(n)(s − 1) · ζ(s − n).
> - In sixteen, at the prime two: light 32895, the other 1800. The difference is 691 · 45.
> - 1800 = 16 · 135 − 15 · 24. The 135 is E₈'s number of steps at two, and −24 is Ramanujan's number there. 15 = 1 + 2 + 4 + 8, the four sizes.
> - The turn: −24/2^5.5 = −0.53, less than 2.

> **From the Lean**
> - `spin_vertex_planes` (CascadeSpins.lean:137): at 8, 16, 24, 32 the hole has n/2 − 1 planes, and n/2 with the plane added.
> - The codes: `constrA_hamGen`, `rung16`, `d16_even_unimodular`, `gleason_16`, `golay_wcount`, `golay_even_unimodular`, `golay_roots`, `gleason_24` (CodeLadder.lean:479, :549, :1188, :1205, :748, :774, :983, :1111): Golay's weights 1, 759, 2576, 759, 1, and W(Golay) = W₈³ − 42 φ₂₄, the forty-two words the twist removes. `kneserCount_golay` (RungCount.lean:225), `plane_forgets_theta32` (ThetaEveryRank/Rank32.lean).
> - `hasGaloisRep_photon` (ShtukaFamily.lean:258): light's holonomy in every dimension.
> - `photon_step` (LayerLadder.lean:211), `cycL_strip_zero_iff` (:370), `photon_zero_lines` (ShtukaFamily.lean:545): the ladder, one copy of zeta alive in each strip, and its zeros on the middle of the strip.
> - `e8_plane`, `e8e8_d16_one_lattice`, `leech_one_lattice`: 10, 18, 26.
> - `massGap_lattices_every_prime` (TwoNeighbours.lean:899): in sixteen, at every prime, light is the only state that a step leaves alone, and there's a gap above it. No hypothesis.
> - `globalHolonomy_rank16` (Rank16Reduction.lean): the new state's sixteen eigenvalues at all but finitely many primes, light's eight and four copies of the turn. It takes two inputs. One is Chenevier and Lannes' count of the steps, proved here at 2 and 3 (`countCLAt_lattices`). The other is Deligne's representation of Δ.

## 29. Where the flip lives

There's one move we've been using without looking at it, the flip that trades a number for its inverse, and one horizon for the other. Where does it come from?

Take a grid of points. Turn it and scale it until one of its steps is one unit long and lies flat. Then the tip of a second step is a single point, and that point tells you the shape of the grid.

But you could have chosen different steps. If you lean the cell over by one, it's the same grid, and its point has moved one place to the right. If you use the second step as the unit instead, everything turns and shrinks. It's still the same grid, but now a point that was high up is low down. That's the flip.

If you shift and flip in every possible way, one grid becomes a swarm of points, one in every tile of this pattern. So a single tile already contains every shape a grid can have.

Now go back to the black hole. Measure its two horizons in units of its spin, and they multiply to one. So mark each distance as a height. One horizon sits high up and the other low down, and the flip carries one onto the other. The two horizons are one shape, seen in two ways.

Spin the hole faster, and the two points come together. Past the limit, they move apart along this circle. On the circle the two steps of the grid are equally long, so trading them only gives the mirror image. The edge is where the flip becomes a mirror.

> **On screen**
> - A grid with steps 1 and τ. Lean: τ → τ + 1. Trade: τ → −1/τ.
> - The horizons at i·r₊/a and i·r₋/a: a number and its inverse, up the middle line.
> - Past the edge: |τ| = 1.

## 30. Runaway, and the flow that rounds space off

Why does a horizon trap light at all? It comes down to one law, and it's the same loop we saw in water.

Take a bundle of light that's begun to close in on itself. The faster the rays close in, the faster the closing grows. So the rays have to meet, and in empty space you can say exactly when. Ordinary matter only bends them further in, so with matter they meet even sooner.

What saves a bundle is twist. Let the rays turn a little as they go, and they slide past each other. The bundle narrows to a waist, and then it opens again.

On paper, a bundle without twist is a point sliding along a line, straight into the place where the rays meet. Twist lifts the point off the line, so it passes over. We've seen a pair leave its line before. Here, being off the line is what saves you from collapse.

The same runaway can happen to space itself.

Take a blob of curved space with three different widths, and let its curvature push on it. The more tightly a width is curved, the faster it shrinks. The longest width gives way first, the blob gets rounder as it gets smaller, and in a finite time it's gone. This is the Ricci flow.

It has to end, because of the same loop. The tighter space curves, the faster it tightens.

Poincaré's question was whether a closed space in which every loop can be pulled in has to be a sphere. On a doughnut, some loops catch on the hole, so a doughnut doesn't qualify. Richard Hamilton's idea was to let the space flow, and see whether it rounds itself off.

There's a difficulty, which is that a neck can pinch before the rest is round. Grigori Perelman showed how to cut the neck there and carry on. If every loop can be pulled in, then every piece is gone in a finite time, and each piece is a sphere as it goes. So the whole thing was a sphere from the start.

We've already met this flow. In Yang–Mills theory, all the twists that one side of the grid can have make up a sphere, and each time you step back to a coarser grid, that sphere shrinks by nearly the same amount. The notch in that proof is this flow.

For a closed universe the link is tighter still. Its three widths are pushed by walls, the walls of a billiard table we'll meet in Part Four. Under Einstein's equations that push is an acceleration. Under the flow it's a speed. It's one force, read by two laws. And in one family of these universes the flow is a system that Georges Halphen wrote down in eighteen eighty-one, whose solutions are built from Ramanujan's modular forms. The cube of one of them, less the square of another, is seventeen twenty-eight times Ramanujan's discriminant.

It has a second life as well. Stack the shrinking shapes inside one another, moment by moment, and they fill a four-dimensional world that solves Einstein's equations for empty space. For one simple shape, a sphere made of linked circles, the world you get is a kind of black hole at rest, with its time turned in a direction we haven't met yet. That's where Part Four begins.

> **On screen**
> - The closing rate ρ: ρ′ = ρ², so ρ = ρ₀/(1 − ρ₀ s), without limit at s = 1/ρ₀.
> - With twist ρ₀ = a + ib, and 1 − ρ₀ s is never 0 for a real s.
> - Each length changes at the rate −(its curvature). A round space of radius R: R² falls steadily, at 4 for each unit of time, and is gone at R²/4.
> - Stacked: the radii of the moments are the distances in the four-dimensional world.
> - In Yang–Mills the size of the sphere, squared, is β, and it falls by one notch a step.
> - Halphen: e₄³ − e₆² = 1728 Δ.

> **From the Lean**
> - `one_force_two_laws` (HalphenFlow/ClosedUniverse.lean:124), `halphen_of_force`, `e4_cube_sub` (Halphen.lean:45, :134), `flow_ricci_flat` (Instanton.lean:280), `self_dual` (Graviton.lean:438). Halphen's system is classical (arXiv:0906.4558). That the flow ends round is not proved.

## 31. How fast does a step forget?

Every step mixes things up a little. How quickly does it forget where it started? Here's a real network. Each ball is a curve, and each line is one step at the prime five.

Put a glow on one ball, and let every step share it out among the neighbours. The glow spreads, and in the end every ball is equally bright. After that, steps change nothing. That's light again, the even state. Everything else is a pattern of too much here and too little there, and it dies away.

Every pattern has a number, and we can ask our question about it. For light, the sum is the root of the prime plus its inverse, and that's more than two. Light zooms. For every other pattern in the network the sum is less than two. Those patterns belong to curves, so there's a size behind each of them, and a size can't be negative. They can only turn.

So between light and everything else there's a space that nothing can enter. It's called the gap. Because of the gap, every pattern dies at a steady rate.

There's a way to find a gap without knowing any of these numbers, and it's Poincaré's. Colour the balls however you like. Every line is strained by the difference between its two ends. Add up the strain, compare it with how uneven the colouring is, and no pattern gets away with less than a fixed share.

Now read the same thing as physics. Let each ball be a snapshot of a whole field, and each step one tick of time. Then the rate at which patterns die is the mass of the lightest particle. The mass gap is this gap.

There's a plain way to say what the gap is for. Go back to the tree, where a walk can never come home by a second road. Every wave on it turns, and the angles of the turns fall into one fixed spread, the spread that pure chance gives. That's what noise looks like. Even the cheapest of those turning waves costs a fixed energy, the root of the prime less one, squared. Light costs nothing, because its turn has been carried into time and become a zoom. So the gap is the margin between the noise and the one thing that isn't noise. To count as a particle, and not a flicker of chance, a state has to stand above that energy.

On a lattice of the strong force, that margin would become a mass. If each block's step contracted by exactly what light's zoom allows, the mass would be the logarithm of the cosh of half the prime's logarithm, for every block. That the steps really contract that much is what's still open.

On a coarse grid, the project proves that there is one. You refresh the sides of the squares one at a time, sweeping back through time, and add up how much the squares around a side can remember. Every side sits on six squares. If you charge each square at its worst, the six of them remember more than everything, and the argument fails. If you average first, which is the idea from the proof about water, the bill comes to just under the whole. Just under is enough. Every sweep loses a fixed share, however big the box is.

On a finer grid the squares pull harder, and the bill runs over. So for the world we live in, the gap is still open.

There's a quick test for any idea about the finer grid. The simplest field of this kind turns each side by a point on a circle. It has the same flips and the same sheets, and on a fine grid it has no mass at all: its light is really free. So any argument that would also work for the circle can't be the one. The project's step-back line passes the test. On one side of the four-dimensional grid, as the twists tighten, each step drains a fixed share of the twist's cost for the strong force, and none for the circle. At tight twists the project can follow that drain through the first six doublings of the grid. It can't be followed much further along the finest sides, because each of them jitters a little, and over a long enough line the jitter wipes out the direction. Whether the drain goes on at every scale is what's open.

So what does light have that the strong force doesn't? Put a wall across the grid, and turn every side that crosses it by the same angle. For light that changes nothing, whatever the angle is. For the strong force in its simplest version, it changes nothing only if you don't turn at all, or turn exactly halfway round, and anything between can cost you on every side of the wall. In physics, when the vacuum breaks a symmetry with a continuous angle, a wave with no mass comes with it, and for this symmetry the wave is light itself. The strong force has a few free turns and no continuous angle, so nothing makes its waves massless. That's why there can be a gap. It isn't yet a reason why there is one.

And there's a second test, which is harder. Add enough kinds of quarks to the strong force, with no mass of their own. The turns still don't commute, so the twist should still drain, but physicists expect no mass at all, because the quarks screen the twist faster than it can grow. So it isn't enough to show that the twist drains. A proof has to show that the drain wins.

> **On screen**
> - 26 curves, six lines from each. Light: 6 = 5 + 1, and 6/√5 = √5 + 1/√5 = 2.683.
> - The 25 other patterns: every number divided by √5 lies between −1.66 and 1.89.
> - The gap: (√p + 1/√p) − 2 cos θ, always more than nothing.
> - Strain ≥ 0.297 × spread, for every colouring of this network.
> - A turn on the tree: energy q + 1 − 2√q cos θ ≥ (√q − 1)². At five: 1.528. At two: 0.172. The turns spread by Kesten and McKay's law.
> - Light: q + 1 − 2√q cosh(½ log q) = 0. The gap is the turn at θ = 0 less light.
> - Off light the walk contracts by 2√q/(q + 1) = 1/cosh(½ log q). A block of length ℓ contracting by that gives the mass log cosh(½ log q)/ℓ.
> - The bill for one side: two squares in time at 0.1395, four in space at 0.18. Together 0.999. Charged at their worst: 1.95. Proved up to strength 2/5, for the simplest version of the force.
> - The circle's field, U(1): no gap on a fine grid. The drop of the twist's cost on one link, as β → ∞: 2/(d − 1) for SU(2), 2/3 in four dimensions; 0 for U(1).
> - Doublings, β ≥ 650000: at least 1/19 at each of the first six, 0 for light. Fine lines: a straight stretch of n sides has ⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ, so the direction is gone after about β sides.
> - The wall: turn each side that crosses it by θ. U(1): no cost at any θ. SU(2): no cost on any field exactly when sin θ = 0, and otherwise there's a flat field on which it costs 2 sin²θ for every side of the wall. SU(3): three free turns.
> - Screening, to one loop, for SU(2): the twist gives 8 and the gluons' own screening takes 2/3, so 22/3 is left. Each kind of quark takes 2/3 more. Eleven kinds leave nothing.

> **From the Lean**
> - `rotEnergy`, `gap_le_rotEnergy`, `rotEnergy_tendsto`, `wickEnergy_photon`, `gap_eq_rot_sub_wick`, `contraction_eq_sech` (YmGapNewer/LadderGap.lean:263, :274, :281, :303, :314, :322); `plancherel` (HeckeAngleLaw.lean:69). The contraction on the Wilson lattice (`ContractsAt`, ym_gap BlockContraction.lean) is the open input. Reading the tree's turning waves as noise is Tom's.
> - `tendsto_starDrop_dim` (WeakCoupling/StarLimit.lean:227); `tendsto_starDrop` for U(1), any number of squares on the link (WeakCoupling/StarGluingU1.lean:227); `cost_split` (WeakCoupling/ScaleSplit.lean). Open: a drop of a fixed size at every scale (ym_gap `ShellDropAt`). The flux bounds of `DefectClimb/WeakExcess` fail the circle test and are marked as no route.
> - `one_twist` (WallDrop/OneTwist.lean:157), `slip_first_six` (WallDrop/Fourth.lean:109), `straight_loop`, `mixed_loops` (WallDrop/ThinReach.lean:333, :342).
> - `free_iff` (Dec28/FreeTurns/Sheet.lean:165), `light_free`, `su2_free_iff`, `su2_angle_iff`, `su2_angle_cost` (Dec28/FreeTurns/LightAndGluons.lean:88, :143, :179, :248). That the massless photon is the wave of light's symmetry, and the test with quarks, are known physics and not in the Lean.

## 32. One picture

So are these proofs secretly one proof? This is the best answer the project has.

Go back to the question at the end of Part One. We can only measure one place at a time, and what we want to know is about the whole. Einstein's equations have the same trouble. They only look nearby, so they can't tell a universe from its covers. What they leave open is which cover you're in, and the covers are made of primes.

Each prime is a tick of a clock. Add up all that one prime can do, and you have a black hole. Put the primes together, and you have an L-function. Change a lattice at one prime, so that infinity owes nothing, and you have the object that was missing, with a step that's a change of speed by the same tick.

You've now seen it from three sides. Seen from number theory, the holonomy is Frobenius, and its trace is a count. Seen from the strong force, it's what's left over after going round a square. Seen from gravity, its eigenvalues are the two horizons of a black hole, and the squares are the planes that the hole spins in. And in every one of them there's the same dial. Turn it down, and at two everything happens at once. The eigenvalues meet, the horizons meet, and the hole is cold. Turn it further, and every pair leaves the line for the circle.

Now go back to where we started, to Riemann's zeros. Every zero gives a wave, and if you measure in square roots, every pair of zeros gives a number and its inverse, for each place along the staircase. If the zero is on the line, the pair is on the circle, and the sum never gets past two. The wave stays in its corridor. If the zero is off the line, the pair is on the line, and the sum grows without end. So the Riemann hypothesis is our question again. It says that the zeros can turn, but they can't zoom.

The other half of the answer is Euler's box. Every prime has a clock of its own, and no two of them ever agree. However long you wait, a whole number of ticks of one is never a whole number of ticks of another. So no prime can stand in for a different one, and still the balance has to hold across all of them and infinity. That's what the places owe each other. And it's why the great proofs all end the way they do. Zeros, sums, powers and ranks close on that balance because it's this object that's being balanced.

Nobody has yet written those four proofs as a single theorem. That's a claim, and it has many proved parts.

It leaves one question. We've only ever passed from a zoom to a turn by turning a dial. What is it that changes, when one becomes the other?

> **On screen**
>
> | | Number theory | The strong force | Gravity |
> |---|---|---|---|
> | the loop | once round the prime p | once round a square | the hole's plane at its horizon |
> | what it leaves | Frobenius | U | the turn (r + ia)/√(r² + a²) |
> | its number | λ, the count's trace | tr U | 2M/a = λ/√p |
> | the pair | α, β with αβ = p | e^(±iθ) | the two horizons |
> | the edge | λ = 2√p | U = 1 | cold, M = a |
>
> - log 2, log 3, log 5, … : no whole-number combination of them is 0, because a whole number has one factorisation.
> - A zero at ½ + δ + iγ, at the size X, measured in square roots: X^(δ + iγ) and X^(−δ − iγ). δ = 0: the sum is 2 cos(γ log X), never past 2. δ = 0.1: 2.05 at ten, 2.50 at a thousand, 4.23 at a million.

> **From the Lean**
> - The table's rows: `frob_e8_diagonal`, `temperature_is_plaquettes`, `kerrDelta_hole`, `hole_no_horizon_iff`.
> - `closed_orbit_periods_independent` (CoverClock.lean:297): the clocks of the primes have no common period.
> - The balance: `total_drop_le`, `frey_szpiro_legs`, `flagMod_degChange`, `quotMod_degChange_eq_sum`.


---

# Part Four: Time

## 33. Zoom and turn

Here's the whole sky, drawn as a ball. You're at the centre, and every star is a direction.

If you speed up, the stars crowd together toward the point ahead of you. If you turn instead, they circle round it. So there are two things that you can do to the sky.

In nineteen fifty-nine Roger Penrose noticed something odd about the first. A ball rushing past you is squeezed by its own speed, so it ought to look flattened. But its outline stays perfectly round. To see why, put a lamp at the point behind you, and let every star cast a shadow on a flat floor. The ball's outline is a circle, and it casts a circle. Speeding up does nothing except shrink the floor, and a circle that shrinks is still a circle.

So on the floor, every star is a number, and moving is multiplying. If you speed up, you multiply all of the stars by a number on the line. If you turn, you multiply them by a number on the circle. It's the pair we already know, and now you can stand inside it. With a bit of both, the stars run along spirals. The claimed collapse of water moves in just that way, smaller at every beat, and turned.

So what changes when a zoom becomes a turn? Think about how each of them grows. If you keep multiplying by a number on the line, you go further and further. If you keep multiplying by a number on the circle, you come back. One of them has an amount that never ends, and the other has an angle. And the only difference between an amount and an angle is the square root of minus one.

That sounds like a trick on paper, so let's do it to something real. A rocket that never stops pushing follows this curve through space and time. It's called a hyperbola, and as its clock ticks, the rocket moves along it and never returns. Multiply its time by the square root of minus one, and the minus sign that makes time different from space turns into a plus. The curve closes up into a circle. This is called the Wick rotation, and the new time is called imaginary time.

You can also match the two, speed by speed. A moving clock runs slow, and for every speed there's an angle whose cosine is the rate of that clock. The faster the rocket, the wider the angle, up to a quarter turn, which is light's. The angle never quite keeps up with the boost, and the faster you go, the further it falls behind. We'll use that match when we come to a cell that turns.

So a zoom is a turn made in time. A step that zooms and a step that turns are the same move, and what separates them is whether time is involved. Light's step uses time. No other step in our network does.

Zoom and turn have a famous picture, and we should look at it.

> **On screen**
> - On the floor a star w goes to x·w. Speed up: x = e^u. Turn: x = e^(iθ). Both: x = e^(u + iθ).
> - e^u + e^(−u) = 2 cosh u, and with u = iθ it becomes 2 cos θ.
> - The rocket: X² − T² = 1, with X = cosh u, T = sinh u. Put T = iτ: X² + τ² = 1, with X = cos θ, τ = sin θ.
> - The match: cos ψ = 1/cosh u, so tan ψ = sinh u. ψ < u, and ψ → 90° as u → ∞.
> - For the step at five: light has u = ½ log 5 = 0.805. A pattern with the number 2.04 has θ = 62.9°.

> **From the Lean**
> - `cos_gd`, `gd_mem` (YmGapNewer/WickAngle.lean:100, :109), `turn_lt_boost` (Dec28/CellGap/CellGap.lean:109). The match leaves the number alone and is not the Wick rotation itself.

## 34. The tip of the Mandelbrot set

Take a number, square it, add a fixed constant, and do it again and again. For some constants the numbers stay put, and for others they fly off. The constants where they stay make the Mandelbrot set.

Go to its sharp tip, at minus two. There the rule is to square, and take away two. Which starting points stay bounded? Only the stretch of the line from minus two to two. Every point there is twice the shadow of a turn, and squaring and taking away two just doubles the angle. So it turns forever and never leaves. Every other point is twice the cosh of a zoom, and each step doubles the zoom. Start at three, and you get seven, then forty-seven, then two thousand two hundred and seven, and off it goes.

So that's our question, drawn as a fractal. The band where a pair turns is exactly the set that stays bounded at the tip of the Mandelbrot set. Ramanujan's question for the waves of the billiard table asks whether every one of their numbers, measured against the root of its prime, stays bounded under this map.

The zeros are in the picture too. Change coordinates so that the mirror at one half becomes the flip of a number for its inverse. Then Riemann's line becomes the circle of radius one, and that circle lands on the edge of the main cardioid, the big heart of the set. Every zero sits on that edge. That isn't a new fact. It's the Riemann hypothesis in another coordinate. But it puts the zeros exactly where the inside of the set gives way.

And the step at a prime splits a zero the same way. Off the line, the step's number is part zoom and part turn, and the zoom part is heat. On the line there's no heat left, only the turn.

What would it be like if time itself ran round in a circle? It turns out that it would be warm.

> **On screen**
> - z → z² + c. At c = −2: z → z² − 2. Then 2cos θ → 2cos 2θ, and 2cosh u → 2cosh 2u.
> - Bounded exactly on [−2, 2]. From 3: 7, 47, 2207, the Lucas numbers L₂, L₄, L₈.
> - The band: λ² ≤ 4p, exactly when λ/√p stays bounded.
> - Li's coordinate w = 1 − 1/s. The mirror s → 1 − s is w → 1/w, and c = (1 − 1/s²)/4. At a zero |w| = 1, so c is on the edge of the main cardioid.
> - |q^ρ + q^(1−ρ)|² = 4q (sinh²((σ − ½) log q) + cos²(γ log q)): heat, and turn.

> **From the Lean**
> - `boundedOrbit_iff`, `band_iff_boundedOrbit`, `rp_iff_boundedOrbit`, `dbl_iterate_cosh`, `three_escapes` (DoublingJulia.lean:106, :145, :155, :168, :200). `rp_iff_boundedOrbit` is an equivalence, not Ramanujan's conjecture.
> - `wOf_one_sub`, `mandel_wOf`, `zeros_on_cardioid_edge` (HalfTurns.lean:302, :323, :330): the Riemann hypothesis in Li's coordinate.
> - `normSq_heckePair`, `pairWithin_iff`, `rh_iff_ramanujanAt` (BoundGivesHeat.lean:555, :583, :485).

## 35. Heat is time in a circle

Hover just outside a black hole. To stay in one place you have to keep pushing, so you're the rocket, on its hyperbola. If you hover closer in, you have to push harder. All of these paths share one corner, and that corner is the horizon.

Now use imaginary time, and every path closes into a circle around that corner. So the space outside the hole becomes a disc, with the horizon at its centre, and time is the angle that goes round it.

How long does once around take? We can work that out. Near a horizon clocks run slow, and at twice the distance they run twice as fast. So on a circle at any distance from the centre, the length once around is that distance, times the time it takes, times one number that belongs to the hole. But on a flat disc the length once around is also fixed. It's the distance times two pi. The two have to agree, or the disc would have a sharp point in the middle, and a horizon doesn't have one. Someone falling through wouldn't notice anything. So there's only one time that fits. It's two pi, divided by the hole's own number.

That time is a temperature, upside down. To see it, remember that a wave in imaginary time doesn't swing. It fades, and the higher its note, the faster it fades. Now think of a warm gas. Energetic particles are rare in it, and the more energy, the rarer they are, by exactly the same law. Compare the two, and once around the circle is one over the temperature. So a short circle is hot, and a long one is cold.

Stephen Hawking found that temperature in nineteen seventy-four, by following waves out of the hole and counting the particles that come with them. The numbers are exactly those of a warm body. The project proves it, for a free field at the horizon of a spinning hole.

Now watch the two horizons come together. The hole's own number is how steeply the light's speed crosses the line at the horizon, and as the pair closes up, the crossing gets flatter. At the edge the curve only touches the line. The number is zero, the circle is endless, and the hole is perfectly cold.

So heat is how much zoom a hole has left. At the edge, there isn't any.

String theorists give a spinning hole two more temperatures, a left one and a right one. For a prime's hole they're the cosh and the sinh of the same zoom, half the logarithm of the prime. At the edge the right one is zero.

> **On screen**
> - Near the horizon, at the distance ρ, a clock runs at the rate κρ. Once round takes the time β, so its length is κρ·β.
> - On a flat disc it is 2πρ. So κβ = 2π, and β = 2π/κ. Too short: a cone. Too long: a ruffle.
> - A wave of pitch ω after imaginary time β: e^(−βω). In a gas at temperature T: e^(−ω/T). So T = 1/β = κ/2π.
> - The number of particles at the pitch ω: 1/(e^(βω) − 1).
> - κ = (r₊ − r₋)/(2(r₊² + a²)) = (x − 1/x)/(2a(x² + 1)). The difference between the pair is on top, so at x = 1 it is 0.
> - The prime's hole: 2πT_L = cosh(½ log p), 2πT_R = sinh(½ log p). At the edge, 1 and 0.

> **From the Lean**
> - `photon_temps`, `edge_temps` (KerrCFT.lean:73, :97). The two temperatures are Castro, Maloney and Strominger's, taken as definitions.

## 36. The cold rung

Every prime has its own black hole, the one that light's trace gives it. At the prime seven, the outer horizon is seven times as far out as the inner one. At five it's five times as far, and then three, and then two. So the primes make a ladder of holes.

How much of a hole is heat, and how much is spin? Lay the inner horizon's area on top of the outer one's. The part that it covers is the spin's share. The rim that's left uncovered is the heat's share. Together they always make one. For the hole of seven, a seventh is spin and the rest is heat. For two, it's half and half.

You may have seen those numbers before. One minus one over the prime is what each prime puts into Euler's product. The heat of its hole is the prime's own factor.

Heat is also something you can count. Carry an arrow around the circle of imaginary time, turning half as fast as it travels, which is how particles of matter behave. After one lap it comes back upside down, and only after two is it right again. On a short circle that happens often, and on a long one it's rare. So a temperature tells you how often things come back upside down.

And a warm hole keeps books. Throw something in, and part of the new mass goes into spin. The rest is heat, and the growing area accounts for all of it. The project proves that from the geometry alone.

Now climb down the ladder. The inner horizon stays where it is, at one half. The outer one closes in on it, and the rim of heat gets thinner. Below two there are no more primes. At the bottom the two horizons are together at one half, and there's no rim left. The hole is perfectly cold, its circle never closes, and nothing ever comes back.

Cooling does something to a crowd as well. In a gas of bosons, below a certain temperature the particles stop spreading over many states and fall together into the lowest one. That's a Bose–Einstein condensate. The strong force on a small sphere does something like it, and the project writes it through the holonomy. Only colourless states are allowed, and the way to keep only those is to average over the holonomy round the circle of imaginary time. Then every way of winding round brings one factor, and it's a boson's factor, one over one minus its weight. Below the temperature where the first of those factors blows up, called the Hagedorn point, the product stays small. If the strong force's whole sum is held under that product, which is the step still open, then everything sits on the vacuum, and anything else is held off by a gap at least the energy of the lightest single mode.

On the grid this is now a theorem, both ways. Take one box, and let its own length in time set its temperature. The grid has a mass at a given strength exactly when one box, cooled to its own temperature, has put almost all of its weight on a single state and stopped noticing the flips of its centre in all three directions. A box of fixed size never gets there once the twists are held tight, so the box that condenses has to grow as they tighten.

For the free field the Hagedorn point has a short equation. It's where the hyperbolic tangent of half the inverse temperature is one over the root of three. Put any number in place of three, and the weight there, times that number less one, is exactly the tree's gap from Part Three, the root less one, squared.

The prime's tree has its own sudden change, at the radius of the coldest hole. Average the horizon equation over the tree's noise. Inside that radius it has one formula and outside it another, and the two agree in value, in slope and in bend, and part only in the third derivative. That radius is the one the flip leaves where it is, and it's where the coldest hole touches the top of the band of matter. So as things cool, the holonomy settles onto the vacuum, the two horizons close, and the flip comes to rest. That these are one condensation is a reading.

A whole universe can sit on that rung.

> **On screen**
> - The hole of p: horizons p/2 and ½, ratio p, and x = √p.
> - Spin's share 1/x² = 1/p, heat's share 1 − 1/x² = 1 − 1/p. For 7: 1/7 and 6/7. For 2: ½ and ½.
> - Euler: ζ(s) = ∏ 1/(1 − p^(−s)). The hole of p has the heat 1 − p^(−1).
> - After n laps the arrow is (−1)ⁿ.
> - The first law: dM = (κ/8π) dA + Ω dJ.
> - On a small sphere: Z = ∫ dU Tr(x^H U) = ∏ₙ (1 − zₙ)⁻¹, zₙ = Σ over modes of xₐⁿ, x = e^(−β). The Hagedorn point: z₁ = 1. Held under that product: every λⱼ/λ_top ≤ z₁.
> - The free gauge field: z = 2x²(3 − x)/(1 − x)³, and 1 − z = (3t² − 1)/(2t³) with t = tanh(β/2). Hagedorn at t = 1/√3, x = 2 − √3.
> - For any N: tanh(β/2) = 1/√N at x_N = (√N − 1)/(√N + 1), and x_N (N − 1) = (√N − 1)².
> - On the tree: A(ρ) = ∫ log(1 − λρ + qρ²) dμ_q. At ρ₀ = 1/√q, fixed by ρ → 1/(qρ), the two forms agree to the second derivative, and the third jumps by −8(q + 1)q^(5/2)/(q − 1)². There W = 2(1 − cos θ).
> - One box, period L₀, temperature 1/L₀. Condensed: one state carries 1 − ε of the weight. Then the defect is at most 2ε, and a defect u gives a condensate of 1 − u. The flux weight is the average over the seven flips of 1 − Z_flip/Z.
> - A box of fixed side, tight twists: the flux weight stays at least 1/8 − ε.

> **From the Lean**
> - `confined_le_exp_vendored`, `ratio_le_z_one_vendored` (Nov17/HolonomyTrace.lean:160, :327): below the Hagedorn point a trace held by the confined product has a gap. Its hypothesis `Dominated` is not proved for the Wilson theory; the paper (hexagon:2611.00175v1) states it at zero coupling on a small sphere.
> - `letter_tanh_form`, `hagedorn_root_sqrt3`, `tanh_at_sqrt3` (HagedornGibbsBias.lean:113, :119, :124); `below_hagedorn_iff`, `hagedorn_at_magic_angle` (ym_gap ProofPath.lean:2031, :2049); `tanh_rel`, `xN_rotEnergy`, `xN_three` (ym_gap DiagonalBisector.lean:138, :146, :166). The match with the tree's gap is an exact identity; why the free field sits at N = 3 is not explained there.
> - `primonAverage_eq`, `kink_smooth`, `kink_third`, `witten_reflect`, `witten_ramanujan` (PrimonAverage.lean:461, :687, :705, :107, :856). That the cooling, the condensation and the flip's fixed point are one is Tom's reading.
> - `uniformGap_of_condensed`, `condensed_of_smallBox`, `fluxFrac3_eq_seen`, `defect_le_of_condensed` (Condensation/Condensation.lean:153, :179, :128, :59); `fixed_box_fails` (YmChainJoins/FixedBox.lean:415).

## 37. The big table and the small one

How do you cool a box? On a grid you can do it by stepping back. Double every length, and the box you had becomes a small box of a coarser grid, with half as many steps round its circle of time. If stepping back is honest, the big box on the fine grid and the small box on the coarse one are one box, seen at two scales.

In two dimensions it's exactly honest. Each side of a coarse square sits on two fine squares, and gluing them is one clean operation. So the big box and the small box have the same weights, and stepping back changes nothing about how settled the box is.

In four dimensions every side sits on six squares, and the gluing isn't clean. Migdal and Kadanoff's way round it is to move the bonds first: push the pull of the squares in between onto the faces of the big squares, and then glue. After the move, the big table is the small table, exactly, with the same weight and the same defect.

The move costs something. The true big box never weighs more than the moved one, and what it loses is a free energy, the heat of the step. Now the useful part. Heat that grows in proportion to the length in time cancels out of the defect completely, because the defect compares a box with the same box twice as long. Only the heat that isn't proportional is left, and the big box is at least as settled as the small one exactly when that leftover doesn't grow.

Step back again and again, and the weight always flattens out, at every strength. A box with a flat weight is settled, provably. So at each strength the whole mass gap comes down to one inequality per step, about the heat.

That inequality is open, and the record knows one way it can't be closed. You might try to trap the true heat between two moved versions, one above and one below. But the defect is a small second difference of the heat, and the trap leaves a slack as large as the whole volume. Unless the two bounds agree almost perfectly, which would be the gap itself, the trap says nothing.

The steps run from fine to coarse, from the ultraviolet to the infrared, and they stop where the weight turns flat. The box at that size is the one that condenses, so the crossover sets a temperature. But it's a temperature of the grid, not of the world: as the grid gets finer the number of steps grows faster than the physical length, so the crossover doesn't survive the limit as it stands.

There's a second picture of the same step, through the flux. A box with flux through it and the same box without are like the two horizons of a hole, and a hole has an angle. A settled box has an angle of at least three halves, and after that every doubling doubles it. A small box with tightly held twists has an angle below one. So as the box grows its angle has to climb from below one to three halves. It's the same open step, drawn as a hole climbing.

Tom reads each box as a horizon, and so as a billiard table like the one that's coming up. That the big table and the small one are the same box is proved for the moved bonds. That the boxes are horizons is his reading.

> **On screen**
> - Two dimensions: two time steps on the side 2m with the weight ω are one step on the side m with the glued weight. The same defect.
> - Four dimensions: Z_true(big) ≤ Z_moved(big) = Z(small, blocked weight).
> - The heat of the step: loss = log Z_small − log Z_big ≥ 0, and 1 − d_big = e^(−(loss(2T) − 2 loss(T))) (1 − d_small). So d_big ≤ d_small exactly when loss(2T) ≤ 2 loss(T).
> - A weight within 1 − ε of flat: defect ≤ 6(2L)⁴ ε. At L = 2 and ε = 1/131072: 1536/131072 < 1/80.
> - The trap: G + c₂·vol ≤ log Z ≤ G + c₁·vol bounds the defect only up to 2(c₁ − c₂)·vol.
> - The crossover: the box of side 2^(K+1), K the steps to flat. 2^K lattice steps outgrow every physical length.
> - The flux as a hole: horizons Z − F and F, angle x = ½ log((Z − F)/F). Settled: x ≥ 3/2, then 2ⁿ after n doublings. A fixed small box at tight twists: x < 1.

> **From the Lean**
> - `purityStep2D` (PurityStep/PurityStep.lean:128). `moved_eq`, `big_le_small`, `fine_defect`, `purer_iff`, `defB_le_of_near`, `condenses_at_entry`, `uniformGap_of_purer` (SameTable/SameTable.lean:182, :191, :229, :245, :316, :370, :384), from the tree's `decimation` and `bondMove_le`; `mk_reaches` (WeakCoupling/BlockFlow.lean:473). The inequality at each step is ym_gap's `CompressionAt`, open; the trap is ym_gap's `D_sandwich_sharp` (BondMoving.lean:82), which it reads as the gap Ito and Seiler found in Tomboulis's 2007 interpolation.
> - `blocked_length_unbounded` (YmChainJoins/BlockedLength.lean:54).
> - `pure_box_angle`, `weak_box_angle`, `pure_box_climbs` (DefectClimb/CodeWords.lean:344, :360, :389); `flux_passes_of_heat`, `excess_is_flux_energy` (DefectClimb/TwistHeat.lean:195, :242). That the boxes are horizons and billiard tables is Tom's reading.

## 38. A universe and its mirror

What decides whether a universe lasts? Three things fill it: light, dark energy, and the curvature of space itself. As the universe grows, light thins out very quickly, because there's more room and every wave is stretched as well. Curvature thins out more slowly. Dark energy doesn't thin out at all.

Put those together, and Einstein's equations become something short. Take the square of the universe's size, and add its inverse. Compare that with one fixed number, which is set by the curvature. If the sum is larger, the universe can grow or shrink. If it's smaller, no speed will do, and a universe can't be there.

It's the same sum, and you can see where the two halves come from. When the universe is large, the size is what counts, and that's dark energy. When it's small, the inverse is what counts, and that's light. So if you trade small for large, and light for dark energy, nothing changes. That's the flip, and Latham Boyle and Neil Turok were the ones who pointed it out.

Now ask our question. If the curvature's number is more than two, there's a forbidden stretch in the middle, and there are two universes. One bursts out, slows down and falls back. The other falls in from far away and bounces. The sizes where they turn round are a number and its inverse.

If the number is exactly two, the two meet, and there's a universe that stands still, like the one that Einstein first imagined.

If it's less than two, nothing is forbidden, and nothing ever stops this universe. As far as anyone can measure, that's the kind we live in, as long as dark energy stays as it is.

Run ours back to its beginning. By an ordinary clock it starts at the foot of a cliff. But light keeps its own time, which ticks faster when the world is smaller. By light's clock the cliff is a straight line, and it runs right through zero and out the other side. On the other side the size is negative, but the equation only contains the size squared, so it doesn't notice. Boyle and Turok propose that we take that seriously. There's a second sheet behind the Big Bang, and it's our mirror image.

What gives a universe its dark energy? It's the energy of empty space.

> **On screen**
> - Light thins as 1/a⁴, curvature as 1/a², dark energy not at all. By light's clock: (a′)² = 1 − K a² + a⁴.
> - Divide by a², and write A = a²: (a′)²/a² = A + 1/A − K.
> - The coefficients 1, −K, 1 read the same both ways, so a → 1/a changes nothing.
> - K > 2: turning points A and 1/A. K = 2: A = 1, standing still. K < 2: none.
> - Our universe: the curvature is under a third of the limit.
> - Near the Bang, by light's clock, a ≈ η: a straight line through zero.

## 39. Empty space with energy in it

Every litre of empty space holds the same tiny amount of energy. As space grows there are more litres, so there's more and more of it, and that's what drives everything apart. Where could an energy like that come from?

One idea is M-theory, which has seven extra directions, curled up too small to see. Picture their size as a ball resting on a curve. Where the ball rests says how big the hidden directions are. How high it rests is the energy of empty space.

The largest forces on the ball cancel perfectly, and by themselves they would leave the energy at exactly zero. So it's decided by what's left over, which is far smaller, and that turns out to be a quadratic once more. Its middle is set mostly by the trembling of empty space.

If the trembling is strong, the curve cuts the line, and the ball comes to rest below zero. A universe like that falls back in the end. If it's weaker, the curve misses the line, its crossings go off along the line at one half, and the ball comes to rest above zero. That's a universe that stretches forever, as ours seems to.

If it's weaker still, there's no resting place at all, and the hidden directions unwind. So the window is narrow. Does anything really sit in it?

This December, Bruno De Luca, Eva Silverstein and Gonzalo Torroba wrote down a model with eleven knobs to turn. The project has checked it by machine. Put a fence around one point, in all eleven directions. Everywhere on the fence the energy is higher than at the point, so there must be a lowest place inside, and its energy is above zero.

It's a model, and whether M-theory really works this way depends on the authors' assumptions. But it shows the same thing as the black hole and the universe. What matters is whether a curve cuts a line or misses it.

> **On screen**
> - The height of the curve: x⁶(q − x + x²). It meets the line where s(1 − s) = q.
> - q < ¼: two crossings, energy below zero. q = ¼: they meet at ½. q > ¼: s = ½ ± i·something, energy above zero.
> - The window: ¼ < q < ¼ + 1/192. The model: q = 0.2507, energy 7 × 10⁻³⁵.

## 40. A universe on a billiard table

So far a universe has been a curve. What if it's a quantum thing, near its own beginning?

Run an empty universe back toward the Bang. It doesn't just shrink. One direction stretches while the other two squeeze, until curvature pushes back, and then they trade places, again and again.

If you follow only its shape, you get a ball bouncing on a table with three walls, one for each direction. For a space that's empty, closed, and the same at every point, Einstein's equations almost always settle onto exactly this. Now forget which direction is which. There are six ways to order three directions, so the big table folds up into six copies of a smaller one. And the small one we know. It's half of the tile that holds every shape of grid.

Now make the ball quantum, and it becomes a wave, held still at the walls like the skin of a drum. A drum has notes, and so does this table. The lowest one is drawn here, and it's the one we'll follow.

The walls have a deeper name. Measure the angles between them the way Einstein's equations measure them, and they're the angles of a diagram called AE three. Lay that diagram along the longest root of E eight, and it sits inside E eight with one plane of the step added, ten dimensions. That's the lattice that Thibault Damour, Marc Henneaux and Hermann Nicolai found in the billiard of M-theory. And bounce off the three walls in turn, and you've been stretched, by the golden ratio squared.

Like everything else we've seen, each note comes with a pair of numbers that add up to one. Nothing can leak out through the walls, and that leaves the pair only two places to stand. It can be on the line at one half, and then the note only turns. Or it can lie flat, between nought and one, and then the note swells. Only a very slow note could do that, and this table is too narrow to hold one. So every note is at one half, and all it can do as time goes by is turn.

How fast it turns is its energy, and that can never be less than a fixed amount. So there's a gap here too, and in that sense the wave is massive.

There's another question about these notes, which is where on the table a high one is loud. As the notes climb, do they spread evenly? There are two ways they could fail. They could slip away up the neck of the table, and the project proves that none of them does. Or they could pile up somewhere on it. Elon Lindenstrauss proved that they don't, for the notes that the covers keep, and that half isn't in the project yet.

All of this is one theorem now, from Einstein's equations to the notes. It's quantum gravity at a single point of space, near the Bang, once you've chosen how to make it quantum. For all the points of space together, it's still open.

And the covers are here too, though for another family of universes, the ones where two directions close up into a torus. The same table holds the shapes of that torus. For every one of these universes there are three twice as large, four that are three times as large, and so on, and each of them is as good a solution as the first. Add up the wave over the three, and you always get the same multiple of the wave. The same thing happens at every prime. So a note of the drum is a wave that no cover can change, apart from a number at each prime. Each of those numbers comes from a pair, so think of it as a dial with two hands.

> **On screen**
> - Three widths, on a log scale: two shrink while one grows, and at each bounce they trade.
> - A wave y^s on the half-plane has the energy s(1 − s), and so does y^(1−s). The pair: s and 1 − s.
> - The big table is six copies of the small one, one for each order of the three directions.
> - No leak: s(1 − s) is real, so s = ½ + ir, or s is real between 0 and 1 with s(1 − s) ≤ ¼. Too narrow: s(1 − s) ≥ 4π². So s = ½ + ir, with r at least 6.26. The lowest note: r = 9.5337.
> - At two: f(2z) + f(z/2) + f((z + 1)/2) = λ₂√2 · f(z), with λ₂ = −1.068.
> - The walls: 2β₁, β₂ − β₁, β₃ − β₂, with angles (2 −2 0; −2 2 −1; 0 −1 2), the Cartan matrix of AE₃. Reflections: x → −x, x → 1 − x, z → z/|z|².
> - Inside E₁₀ ≅ E₈ ⊕ U, along E₈'s highest root. Three reflections in a row stretch by φ² = 2.618.
> - Up the neck: the share of any note above the height Y is at most 2³² Y^(−1/4), for Y ≥ 1, one bound for all notes.

> **From the Lean**
> - `ae3_gram`, `ae3_walls` (AE3Walls.lean:53, :166), `ae3_in_star`, `coxAE3_eigen` (AE3Star.lean:89): the walls, their reflections, the embedding in E₁₀, and the golden stretch.
> - `table_of_bianchiNine`, `configuration_space` (GravityLaw/BianchiNine.lean:52, :69): the big table, and the small one as its six-fold quotient. `eigenvalue_ge`, `wave_on_half_line` (BilliardBound/WaveDoor.lean:90, :108): why every note is at one half.
> - `cusp_integral_le`, `noEscape` (NoEscape/Join.lean:30, :54): no note slips up the neck. Quantum unique ergodicity follows from `LimitsAreArea` alone (`que_of_limitsAreArea`), which is not proved here.
> - `cover_pow_isGowdySolution`, `cover_pow_hecke` (GravityLaw/CoverSum.lean): the covers are of universes with a symmetry torus, not of the closed one.

## 41. A gas of primes

One wave on a table gives a pair of hands at every prime. What do all those hands belong to?

Sean Hartnoll and Ming Yang read the wave as a gas. For every prime there's a pair of particles with opposite charges, and the energy of each is the logarithm of its prime. It's the tick again, read as energy.

That's a very natural gas. When you add particles, their energies add, and adding logarithms is multiplying. So a few twos and a three make twelve, and every way of filling the gas is a whole number, once each. Add up all the fillings, with the heavy ones counting for less, and you have Riemann's function.

Now try to pour in more and more of one kind of particle. If each one arrives in line with the last, they pile up without end. That's light, the even state. If each one arrives turned by an angle, the pile curls up on itself. Our wave always falls short of light, and that's proved at every prime. Whether it only ever turns is a famous question that goes back to Ramanujan. It's been true wherever anyone has looked, and it's open.

So what holds the hands together? The first guess is a clock, one thread wound past all the primes at a steady rate. You can choose the rate so that it meets the hand at two, and at three, and at as many primes as you like. So checking a few primes will never settle it. You have to ask all of them.

Follow the clock and the wave together, adding one arrow for each prime. They set out side by side. But the clock's arrows keep leaning the same way, and slowly it runs off forever, while the wave stays near home.

It has to. The wave's sum is an area, measured along the wall of the table, and the wave dies away at both ends of that wall. So the area is always finite, and a clock's sum has a place where it isn't. No clock will do, and the project proves that for every note of this kind.

What the hands belong to is the wave itself. Start with nothing but its pitch. Put in the hand at two, then the one at three, then five, then seven, and go on through the primes. The whole pattern grows back.

Let's look at those hands more closely. At each prime there are two of them, a mirror pair on a circle, and one step at that prime turns them by their angle.

If you go through ten thousand primes, the angles look random. But drop them into bins, and the crowd has a shape. Hardly any pairs are nearly closed. Most of them stand wide open.

There's a simple reason. Think of the gap between the two hands as a stick, and let it point any way it likes in space. The end of a longer stick sweeps out a bigger sphere, so there's more room for it. If every prime picked its turn blindly, the crowd would just follow the room, and the room grows as the square of the gap.

That's what we see. For curves, it's a theorem, by Richard Taylor and others. For our wave the full shape is still open.

Now remember what the two hands are. They're a number and its inverse, so they're the two horizons of a hole, after they've left the line. When two horizons touch, the hole is cold, and the further apart they are, the more heat it has. So the shape of the crowd is heat, squared. The primes behave like something that's been left to settle at random, and a cold one is rare.

All of this assumes that the hands stay on the circle. Before we ask what would go wrong if one didn't, look at the other places where zeros are held on a line.

> **On screen**
> - log 2 + log 2 + log 3 = log 12.
> - Σ over fillings of e^(−s·energy) = Σ 1/nˢ = ζ(s).
> - A pile: 1 + x + x² + … . For x = 1 it has no end. For x = e^(iθ) it curls.
> - The clock: hands at t·log p. t = 30.126 meets the first four hands to within 0.12. The sums over all primes to 10⁸: one runs off, one stays.
> - The pair e^(±iθ). The gap between the hands: 2 sin θ.
> - The turns by an angle θ, about every axis, make a sphere of radius sin θ. Its room: 4π sin² θ.
> - The crowd: (2/π) sin² θ. 9,592 primes below a hundred thousand.
> - Heat² of a hole with x = e^(iθ): |1 − e^(2iθ)|² = 4 sin² θ.

## 42. What holds a zero on its line

Physics found zeros forced onto a line before number theory did.

In nineteen fifty-two T. D. Lee and C. N. Yang took a magnet made of little arrows that point up or down, where neighbours like to agree. Its partition function, the sum over every state weighted by its energy, is a polynomial in the strength of the outside field. They proved that every zero of it lies on a circle. That's what makes a magnet's change of phase sharp.

Put those arrows on the network of Part Three, one at each curve, with the step at a prime as the coupling. The coupling is fair both ways, because the network weighs each curve's links by the curve's own symmetries, so the arrows really do like to agree. So Lee and Yang's theorem holds there, at every prime and at every temperature. And for arrows that can point anywhere on a sphere in four dimensions, which is the strong force's simplest group, the zeros all lie on a line.

There's another way to push zeros onto a line, and it's heat. Write Riemann's function as a sum of waves, and let it diffuse a little. Zeros off the line are drawn toward it, and the strip that holds them narrows. Nicolaas de Bruijn proved that after a fixed time every zero is on the line. The project proves his theorem with nothing assumed.

And here's a warning about what the line needs. You might think that any function with an Euler product and a mirror has its zeros on the line. It doesn't. There's one with an Euler product at every prime, every local number on the circle, and a mirror, built in degree twenty-five, and it has zeros off the line. So the line isn't forced by the shape of the function. It's something about these particular functions, and that's why it took a proof.

So what would go wrong if a pair of hands left the circle, or a zero left its line? The pair would then stand on either side of the mirror at one half. What's so bad about that?

Let's start with two arrows that are mirror images, and write down how much each of them overlaps the other. That little table is called a Gram matrix. It's all you need to work out the length of any mixture of the two.

Take the mixtures whose length is one, and they make an ellipse. If you increase the overlap, the ellipse gets longer, stretching across the mirror. Push the overlap past what real arrows allow, and the ellipse breaks open. There's now a direction, straight across the mirror, where the length squared is negative.

In quantum mechanics that would be a disaster. A squared length is a chance, which is Max Born's rule, and a chance can't be less than nothing. A direction like that is called a ghost. The number of them is called the Krein index.

Now do the same with the zeros. When the primes are balanced against the zeros, each zero is multiplied by its mirror partner. A zero on the line is its own partner, so it contributes a square, and a square is never negative. But a pair on either side of the line is multiplied crosswise, and what's different about the two of them counts with a minus sign. That's a ghost.

So the Riemann hypothesis says that the primes have no ghosts. If you slide the pair back onto the line, the difference between them disappears, and the minus goes with it.

Some theories of gravity have the same trouble. Sam Bateman and Neil Turok have found a simpler theory with ghosts in it, where a hidden mirror makes them harmless. Whatever you can measure looks the same in the mirror, so the chances don't come out negative, at least in the simplest processes, where it's been proved.

We've now seen what a minus sign can ruin. But there's one that we can't do without. It's the one that makes time different from space.

> **On screen**
> - The magnet: Z(z) = Σ over states of z^(number up) e^(−βE). Every zero: |z| = 1.
> - The heat flow: H_t(z) = ∫ e^(tu²) Φ(u) cos(zu) du. A strip of half-width δ narrows to √(δ² − 2t), and after δ²/2 every zero is real. Λ ≤ 1/8 in this scale, which is de Bruijn's one half.
> - Pólya: the Riemann hypothesis exactly when every Jensen polynomial of Ξ has only real roots.
> - Degree 25: P_t(X) = 1 − tX + tX²⁴ − X²⁵. Zeros near Re s = 9/16.
> - Two arrows with overlap c. The length squared of x·A + y·B is x² + 2cxy + y² = (1 + c)(x + y)²/2 + (1 − c)(x − y)²/2.
> - c < 1: an ellipse. c > 1: the second part is negative, along x = −y.
> - A zero on the line: its own partner, and it adds |A|² ≥ 0. A pair off the line adds 2·Re(A·B̄), which is negative when B = −A.

> **From the Lean**
> - `leeYang_circle`, `rank16_leeYang_two` (HeckeLeeYang.lean:58, :100). `leeYangRotors`, `hecke_rotor_zeros'` (RotorLeeYang/RotorProof.lean:409, :424): the statement and strategy are from hexagon:2612.05780v1, the proofs are the tree's own.
> - `deBruijnContraction`, `deBruijnStrip` (DeBruijnStrip/StripTheorem.lean:110, :115), `lambdaT_le_eighth` (Filled.lean:100). `jensen_hyperbolic`, `riemannHypothesis_iff_jensen_hyperbolic` (JensenHyperbolic/Polya.lean:185, :190).
> - `not_selbergGRH`, `Paper.degree25_counterexample` (SelbergZerosFull.lean:7822, :7847): a port of A. Henriksson's Lean. The paper is labelled AI-generated and not independently reviewed; the Lean is checked here.

---

# Part Five: Light

## 43. The next world

What comes after the end of the universe? Roger Penrose has an answer, and it starts with light.

Wait long enough, he says, and everything with mass will be gone. Only light will be left. But you need mass to make a clock, and you need mass to make a ruler. In a world of nothing but light, you could zoom in as far as you liked and never know that you had. Large and small would mean the same thing.

So take the endless future of one world and squash it down. Take the Big Bang of the next one, and stretch it out. Light doesn't notice either change, and it runs straight through from one to the other. He calls each world an aeon.

Do the equations allow it? Put every size that a world can have on a ball, with nothing at the bottom and endless at the top. Turok's mirror, the one behind the Bang, is half a turn of this ball. Penrose's step is another half turn, and it brings endless round to nothing, so that the climb can begin again. For a world of light, curvature and dark energy, the next aeon obeys exactly the same law.

But add a single grain of dust, and it doesn't. All of the mass really has to go, and nobody knows whether it does. So this is a proposal, and a beautiful one.

He has a second proposal, about quantum mechanics. When something heavy is in two places at once, he says, gravity can't settle where space should be, and the pair falls into one place, sooner the more the two arrangements of mass differ. The cost he gives it is a kind of energy, and it behaves like a distance. It's never negative, it's zero only when the two arrangements are the same, and its square root obeys the triangle rule. The collapse itself is his proposal, and the simplest form of a related model, Lajos Diósi's, has been ruled out by experiment.

His other discoveries about light aren't in doubt. One of them is a way of taking energy out of a black hole.

> **On screen**
> - Size a at the angle φ up the ball, a = tan(φ/2). The mirror: a → −a. Penrose: a → −1/a. Both together: a → 1/a.
> - Speed² = 1 − K a² + a⁴ (+ dust·a). With dust, a → −1/a no longer leaves it alone.
> - E_G = G ∬ (ρ − ρ′)(x)(ρ − ρ′)(y)/|x − y|. Zero only when ρ = ρ′, and √E_G is a distance. In two places, d apart: 2Gm²(1/ε − 1/√(d² + ε²)). The time to collapse: ħ/E_G.

> **From the Lean**
> - `energy_pos`, `energy_triangle`, `two_places` (PenroseCollapse/Collapse.lean:278, :288, :314). The collapse is not proved, and there is no Schrödinger equation in the file.

## 44. Paying in spin

Around a spinning hole there's a shell where space itself is dragged round. Hold a lamp still near the hole and let it flash, and the flash is carried along. Right on the shell, the lamp sits on the very edge of its own flash. Just to stand still there takes the speed of light.

Now let something fall in, and have it burst into two flashes, one going ahead and one going behind. Far from the hole, each of them carries half of what it was worth. Closer in, the thing is moving faster, so the flash ahead carries more, and the flash behind carries less.

On the shell, the flash behind is worth nothing. Deeper in, it's worth less than nothing. The hole swallows a debt, and the other flash climbs out with more energy than fell in.

So what has the hole paid? Put every hole on a map, with its spin across and its mass up. Each of these lines joins holes whose horizons have the same area. Quantum effects aside, that area can never shrink, so a hole can't drop below its own line. If it's going to lose mass, it has to leave through this thin wedge, and every way out through the wedge costs spin.

The wedge is the shell, drawn on the map. If the burst happens at the outer rim, the hole loses spin and you gain nothing. If it happens right at the horizon, the hole slides along its own line, and nothing is wasted.

Start with the fastest hole, waste nothing, and it glides down its line until it stops turning. You'll have taken a little under a third of its mass. The rest is locked in for good.

It works for the holes of the primes as well. What's locked and what can be taken are in the proportion of the two roots. The bigger the prime, the slower its hole turns, and the less there is to take. At the edge the two shares are equal, one half each.

What escapes from close to the edge leaves along a spiral. Penrose already knew that spiral. He'd drawn it as a staircase.

> **On screen**
> - The two flashes, at the distance r: ½(1 ± √(2M/r)). At the shell, r = 2M: 1 and 0. Inside: more than 1, and less than 0.
> - M² = m² + J²/(4m²), with m fixed by the horizon's area.
> - From the fastest hole to one at rest: M → M/√2, so 29.3% comes out.

## 45. The impossible staircase

Watch the light that creeps away from a spinning hole. After every turn it's further out by the same factor, so each turn is the same picture, only larger. Now draw that spiral on a cone, and bring your eye to the tip.

From there you can't tell larger from farther away. Every turn lands on the one before, and the spiral closes into a ring. Put steps on it, and you can climb forever and arrive where you started. Roger Penrose published that staircase with his father Lionel in nineteen fifty-eight.

What exactly is wrong with it? Take a simpler one, with just three beams. Look at any corner, and it's perfectly fine. It isn't a trick of the pencil, either. These are three solid beams, seen from the one place where they seem to join. Step to the side, and you can see the gap.

An eye sees directions, but not distances. So you can slide a beam along your line of sight, letting it grow as it goes, and the drawing doesn't change. That way you can mend any one corner. But the gap only moves on to the next corner, and if you mend that one, it moves on again.

This is Penrose's own explanation. Go once round, and multiply all the misfits together. If they come to one, you could really build it. If they don't, no choice of distances will ever help. Nothing is wrong at any corner. What's wrong is the loop.

For the black hole, the misfit is how much its light has grown after one turn. Spin the hole faster, and the misfit gets smaller. At full spin it's gone, and the staircase could be built. But full spin is where the hole is perfectly cold. So the thing that keeps the staircase from closing is the heat.

M. C. Escher hid a misfit like that inside a picture. Here's one of ours, a gallery with a black hole in the frame, and deeper in, the same gallery again, hundreds of times smaller. Unroll it and it becomes wallpaper, with zoom running one way and turn the other. Now tilt the wallpaper and roll it back up. If you walk round once, you're one gallery deeper, and nowhere does the picture jump.

The misfit hasn't gone away. It's been spread so evenly that nobody can point to it. So here's the opposite question. Is there anything where everything fits?

> **On screen**
> - The three misfits multiplied: 1.36. To build it: 1.
> - For a hole: e^(2πκ/Ω) after one turn. κ = 0 gives 1.
> - The gallery: 256 times smaller each time. Tilt: 2πi/(2πi + log 256), a turn of 41.4° and a shrink to ¾.

## 46. A crystal from one bit

There is, and you can build it with a single rule. Write whole numbers on the eight corners of a cube, and ask that the four numbers on every face add up to something even.

One odd corner spoils three faces, so a few odd corners will never do. It takes at least four. That means that whatever passes the rule is far apart from everything else that passes. These points in eight dimensions make a lattice, and it's E eight.

Because its points are so far apart, you can put large balls on them, and nothing in eight dimensions packs balls more tightly. That's a theorem.

The rule about even faces is a code. Exactly sixteen patterns of odd corners pass it, and if one corner gets smudged, you can tell which. And the code never leaves the crystal. If you're handed E eight with no cube and no rule, choose eight of its arrows at right angles, and ask of every point only whether each reading is odd or even. The sixteen patterns come back.

If you take remainders by three instead of two, a different code appears. Look at E eight through four windows. In each window there's a flat crystal with three kinds of place, which we can colour. The colours in any two of the windows decide the other two.

Why are there codes in it at all? It's because of the flip from Part Three. Every lattice has a mirror lattice, and the flip trades the two of them. Warm a lattice up, and it behaves like its mirror cooled down. For most lattices, those are different things. E eight is its own mirror, so it can't tell. And in each window by itself the flip makes a mess, but put the colours together by the code, and the mess cancels. The code is exactly what makes everything fit.

> **On screen**
> - Eight whole numbers on a cube, every face even. 16 patterns of odd corners: 1 + 14 + 1, with 0, 4 and 8 odd.
> - The 240 shortest: 16 with a single ±2, and 224 with four ±1. (1 pattern × 16) + (14 patterns × 16).
> - By threes: nine words, any two letters fixing the other two.
> - Heat and cold: Σ e^(−πy|v|²) at y equals y⁻⁴ times the same sum at 1/y.

## 47. Thirty steps home

Here are the two hundred and forty nearest points of E eight, seen from one side. They lie on eight rings, with thirty points on each ring. Turn the picture by one notch, and nothing seems to have happened.

But watch a single point. It's moved one place along its ring, and it will take thirty steps to come home.

This is only one flat view, and eight dimensions have room for four of them. The same turn moves the first view by one notch in thirty, and the others by seven notches, by eleven, and by thirteen. Why those numbers?

Go round a circle of thirty in strides of seven, and you touch every point before you get home. In strides of five, you miss most of them. The strides that miss nothing are one, seven, eleven and thirteen, and the same four going backwards. That makes eight. The turn is made of whole numbers, so if it contains one of these it has to contain them all, and eight directions are exactly full. Everything fits.

There's something to notice about this crystal. Every direction in it counts as a plus. If there's time in it, it's imaginary time, the kind in which a zoom has become a turn. So every symmetry it has is a turn. It has no way to zoom, because a zoom needs a direction of real time.

We can see the difference between the two in one picture. Take a number, and keep multiplying by it, laying the results end to end as arrows. If the number is a zoom, every arrow points the same way, and the chain runs off forever. That's light. If the number is a turn, the chain curls, and for some turns it comes back exactly to where it began. So the height of this landscape is how far the chain gets. There's one straight road that climbs forever, and one ring road that comes down to touch the ground. The corner where they meet is the Wick rotation, and on the ring, at a cut into thirty, are the eight angles of E eight.

> **On screen**
> - 240 = 8 × 30.
> - Strides that touch all thirty: 1, 7, 11, 13, 17, 19, 23, 29.
> - 1 + x + x² + … + x^(n−1) = (xⁿ − 1)/(x − 1). On the line, x > 1: only grows. On the circle: 0 exactly when xⁿ = 1 and x ≠ 1.

## 48. Folding it into gold

The eight angles fall into two groups of four, and each group is the mirror image of the other. So E eight has a crease down the middle, and we can fold it. Put four directions out of sight, and look at the four that are left.

Not one of the two hundred and forty points is lost, and no two of them land on top of each other. They land on the corners of a solid in four dimensions, twice over, once large and once small. And the large one is bigger than the small one by the golden ratio.

Why the golden ratio? Look at any pentagon of these points. In a lattice, the sum of two points is always a point. So take the two neighbours of this corner and add them. The sum points the same way as the corner, but it's shorter by the golden ratio.

You could do that again and again, and the points would crowd in toward the centre. A lattice doesn't allow that. So something has to be growing in the four directions we folded away, and it is. Over there, the same sum comes out longer every time. What one view loses, the other gains.

That's a recipe for order that never repeats. Take a plain grid, and draw a line across it at the golden slope. Keep the points that are close to the line, and drop them onto it. You get long steps and short steps, perfectly ordered, but you can never slide the pattern along until it matches itself. To do that you'd need a grid point exactly on the line, and after the first one there isn't any.

In two dimensions, the same recipe makes Penrose's tiles. Walk along their edges, and you only ever take the five steps of a pentagon. Every corner in the pattern is the shadow of a point of E eight.

What are the hundred and twenty corners of that solid in four dimensions? Put twelve pentagons together, three at every corner, and they close up into a ball. That ball is the answer.

There are sixty ways to turn it so that it looks the same. You can turn it about a face by fifths, about a corner by thirds, or about an edge by halves, or leave it alone. A spinning particle can tell a full turn from none at all, so for a particle each of these counts twice. That's a hundred and twenty. They're called the icosians, and they're the corners of our solid.

The good thing about turns is that you can multiply them. Do one and then another, and you've done a third. And E eight's own turn, the one that takes thirty steps to come home, is just such a multiplication. Multiply by an icosian that's home in five on one side, and by one that's home in three on the other, and change the sign. That's a fifth of a turn, and a third, and a half. Together they make once round and one thirtieth over. That thirtieth is the notch.

These turns also build a space. Take the ball with its twelve faces, and make a rule. If you walk out through one face, you come back in through the opposite one, a tenth of a turn round. It's a closed room with no outside. Poincaré found it.

He'd first guessed that you could recognise a sphere just by checking that every loop is the edge of some surface. In this room every loop is, and still it isn't a sphere. There are loops in it that can't be pulled in. That's what made him ask the better question, the one that took a hundred years.

And if you shrink this room down to a point, and then smooth the point out, eight bubbles appear, touching each other in a pattern. The pattern is E eight.

> **On screen**
> - In a pentagon, v₁ + v₄ = 2cos 72° · v₀ = 0.618 v₀. In the other view, 2cos 144° = −1.618.
> - For every point the two shadows satisfy |a|² + |b|² = 2.
> - Long → long long short, short → long short: the matrix (2 1; 1 1), which stretches by 2.618 and squeezes by 0.382.
> - 24 by fifths, 20 by thirds, 15 by halves, 1 at rest: 60, and twice that is 120.
> - 1/2 + 1/3 + 1/5 = 31/30.
> - T² + H³ = 1728 f⁵, the shape of the sharp point.

## 49. Glued at every scale

So far, E eight has come from a rule about a cube. You can also build it out of flat pieces.

Take four copies of a plain square grid, and put one at each corner of a square. Choose one arrow in each of them, and ask for two things. Any two of the arrows have to match, up to an even step. And all four together have to add up to something even. The choices that pass make E eight.

Now do it again with bigger pieces. Take four copies of E eight, put one at each corner of a square, and use the same rule. You get a new lattice in thirty-two dimensions, and nothing in it is short. Take four copies of that, and use the rule again. It never runs out. The same way of gluing works at every scale, like a fractal.

Glue three copies instead of four, and something famous appears.

In twenty-four dimensions there's a crystal found by John Leech. Every ball in it touches a hundred and ninety-six thousand, five hundred and sixty others, and nothing in twenty-four dimensions packs balls more tightly. You can glue it out of E eight.

Make a second copy of E eight, turned by four mirrors. The two copies share exactly the points that are twice a point of E eight, and nothing more. Now put three blocks of eight side by side. Take two points from the first copy and one from the second, call them a, b and x, and fill the blocks with a plus x, b plus x, and a plus b plus x. That's the whole rule. What comes out is even, it's its own mirror, and it has no short points at all. It's Leech's crystal, and the project lays it onto Leech's, point for point.

The same rule works one level down, on the cube's code from Part Five. Glue three copies of it this way, and you get a code with plenty of short words, nothing special. But first relabel the corners of one copy, by sending each of the eight to its inverse in the number system with eight elements. That was Robert Turyn's idea, in nineteen sixty-seven. Then the same glue gives Marcel Golay's code, the one that brought Voyager's pictures home. That twist is as far from straight as a twist of eight points can be, and without it the gluing fails.

The three blocks can also be moved round, the first into the second, the second into the third, and the third back to the first. The crystal comes back to itself, with every length kept. It's another third of a turn, this time on three copies of E eight. Leech's full symmetry group, John Conway's, is far larger, and here it's only cited.

Leech's crystal wears Ramanujan's numbers openly. Count its points at each distance, and the count is a smooth part, less Ramanujan's number, all times sixty-five thousand five hundred and twenty over six hundred and ninety-one. We met six ninety-one in sixteen dimensions.

There's a stranger story here, and the project has made it a theorem. The largest of the simple symmetry groups is called the Monster, and its size has fifteen primes in it, from two up to seventy-one. In nineteen seventy-five Andrew Ogg noticed that these are exactly the primes at which something happens to curves. On the clock of a prime there are a few special curves, the supersingular ones. For the fifteen primes, and for no others, every one of them can be written with numbers from the clock itself. Ogg offered a bottle of Jack Daniel's to anyone who could explain it.

In our object that condition is about the loop at the prime. Where the special curves live, going round the prime changes nothing. So the theorem reads like this. Going round the prime leaves every supersingular place where it was exactly when that prime divides the Monster's size. The Monster itself isn't in the Lean, only the number. Why that number should know is still the mystery. What it knows about is our holonomy.

All of these pieces are standing still. There's another way to glue up to E eight, and in that one the pieces turn.

> **On screen**
> - Four arrows a, b, c, d: every difference even, and a + b + c + d even by the same measure. 240 of the shortest pass.
> - 8, 32, 128, 512, …: four times as many dimensions each time, and nothing short in any of them.
> - 196560 nearest points. The glue: (a + x, b + x, a + b + x), with A ∩ B = 2E₈.
> - Shells of Leech: (65520/691)(σ₁₁(m) − τ(m)) at m ≥ 1. 196560, 16773120, 398034000.
> - Golay's code: weights 0, 8, 12, 16, 24, counted 1, 759, 2576, 759, 1. Glued without the twist: 42 words of weight 4. The twist: x → x⁻¹ on the eight elements of 𝔽₈.
> - The Monster: 2⁴⁶·3²⁰·5⁹·7⁶·11²·13³·17·19·23·29·31·41·47·59·71.
> - At 71 the supersingular j are 0, 17, 24, 40, 41, 48, 66, all on the clock of 71.
> - The slot cycle: (a + x, b + x, a + b + x) → (b + x, a + b + x, a + x), which is the vector of a′ = −b, b′ = a − b, x′ = x + 2b.

> **From the Lean**
> - `leech_from_three_E8`, `golay_from_tensor` (Turyn.lean:1257, :1237); `turyn_isometry`, `leechT_min_ncard` (LeechIsometry/Isometry.lean:260, :419); `leechT_shell_sigma` (LeechIsometry/Shells.lean:90). No hypothesis; Conway's classification is not used.
> - `ogg` (OggTheorem/OggJoins.lean:47): at level one, Frobenius fixes every supersingular place exactly when p is one of the fifteen. `primeFactors_monsterOrder` (OggShtuka.lean:213). `oggCurves` (DeuringEichler.lean:240): kernel certificates up to 34000 and a class-number bound above.
> - `cyc3_mem_leechT_iff`, `cyc3_cube`, `dot_cyc3` (SlotCycle.lean:70, :38, :43): the slot cycle is a symmetry of order 3.
> - Not in the Lean: the Monster group itself, the genus of X₀(p)⁺, moonshine, |Aut Λ| = |Co₀| (cited in LeechLattice.lean), Nebe's lattice in seventy-two dimensions (its code is in DeltaStep.lean), and the packing record in twenty-four dimensions (Cohn, Kumar, Miller, Radchenko and Viazovska).

## 50. A cell that turns

Here's a cell with six axes. It starts as an octahedron, with every corner doubled. Let it twist, and it opens. It goes through an icosahedron, stands wide open as the shape where a ball touches twelve others, and then folds shut again, through a second icosahedron, to an octahedron. Buckminster Fuller called it the jitterbug.

In three dimensions it's a complicated thing to watch. Everything seems to turn and stretch at once. So let's watch it from somewhere else. Write the six axes side by side, three numbers for each, and you have a table with three rows and six columns. Now read the table the other way. It's three arrows in six dimensions, and three arrows span a flat piece of that space. All the ways that a flat piece can lie in there make up a space of their own. It's called a Grassmannian, and people who study how particles scatter work in it every day.

From in there, the whole jitterbug is one turn. The six dimensions pair up into three circles, and the cell goes round all three at the same steady rate. Nothing stretches at all. And when it stands wide open, the formula for six particles scattering blows up. So the cell at rest is a resonance.

Now take the cell and point it some other way in space. In the Grassmannian, nothing moves. The way it lies in space isn't real in there, just as the choice of up wasn't real in the strong force. All that's left of the cell is one angle.

One angle at every place is something we know. It's light. Put a cell at every place along a row, and let each one hold on to the next by how much the two overlap. Work the overlap out, and it's the cosine of the angle between them, and nothing else. That's exactly the rule for putting light on a grid. So nobody has to add light to this. Cells that turn, glued by their overlap, are light. Close the row into a ring, and it's light on a doughnut.

And the primes are in the cell too. A doughnut has four covers of size three, and this cell has four long diagonals. A step at three is a half turn about one of them. Flip about one, then another, and keep going without undoing the last flip, and the cell never comes back to where it was. So the prime three never closes up. It's a tree. And light doesn't feel it, because a flip only changes how the cell lies in space. The prime two does the opposite. It leaves the cell in its place, takes it through its own mirror, and runs the angle backwards.

There's one stage that this mirror doesn't move, and it's the cell standing wide open. That stage is also where the gap closes. Remember the space from Part Three that keeps light apart from everything that only turns. Read the root of the step as how far the cell has opened, and the gap measures how far the cell has gone past wide open. When it stands wide open, the turning waves have caught up with light and there's no gap at all. Turn it any further, and the gap opens.

At the step of two, the cell stands at the magic angle, the one between the edge of a cube and its long diagonal. A few degrees on it's the golden icosahedron. No prime stops there, but the gap would be one over the square of the golden ratio. The boost of each step fits too. Match it with an angle, as we did for the rocket's clock, and it's exactly twice the turn past wide open. So the magic angle and the golden one are two stages on the way out from the place where the gap closes.

This is the gap of a step at a prime. That the strong force opens one in the same way is still the open question.

> **On screen**
> - The six axes as a table: (0, 0, t, −t, 1, 1), (1, 1, 0, 0, t, −t), (t, −t, 1, 1, 0, 0).
> - With t = tan θ the table is A cos θ + B sin θ = A·e^(θJ), where J² = −1. The rows of A and of B are all perpendicular.
> - The stages: θ = 0° octahedron, 31.7° icosahedron, 45° wide open, 58.3° icosahedron, 90° octahedron.
> - Under the fraction for six particles, in the order of the cell's two triangles: (1 − t⁶)³. It is 0 at t = 1 only.
> - The overlap of two cells: 3/2 + (3/2) cos(2θ − 2η). Glued with strength K, the weight is e^(b cos(difference)), b = 3K/2, which is Wilson's weight for light.
> - The prime three: the four quaternions ±i ± j ± k up to sign, of length squared 3. For two different ones, aba = 2a + 3b. The prime two: θ → 90° − θ.
> - The gap of the step q with √q = tan θ: (√q − 1)² = (tan θ − 1)². Closed at θ = 45° only. At two: θ = 54.7°, gap 3 − 2√2 = 0.172. At q = φ²: θ = 58.3°, gap 1/φ² = 0.382.
> - The boost ½ log q, matched with an angle: 2(θ − 45°), so 19.5° and 26.6°. A wave keeps at most sin 2θ of light at each step.
> - The two angles: tan² = 2 and tan² = φ², and φ² − 2 = 1/φ.

> **From the Lean**
> - `turn_phase`, `all_shear`, `one_frequency` (JitterbugPhase.lean:121, :127, :163): the jitterbug is multiplication by a phase, it never stretches the cell inside its own three dimensions, and it has one frequency.
> - `frame_proj`, `flips_miss_light` (SpaceIsGauge.lean:45, :58): a turn of space doesn't move the point of the Grassmannian, so the prime three does nothing to light.
> - `overlap`, `glue_is_wilson`, `ring_is_light` (LightRung.lean:40, :51, :87): the glue is light's, and a ring of cells is light on a torus. The strength of the glue is put in.
> - `hurwitz_covers` (CoverQuaternion.lean:264): at every odd prime, these steps are the covers of the doughnut, one for one, once a labelling is chosen.
> - `way_is_flip`, `flips_free` (FourFlips.lean:52, :180), `two_turns_phase_back` (PrimeTwo.lean:139), `resonance` (Resonance.lean:94).
> - `gap_on_cell`, `closed_iff`, `turn_past_open`, `magic_and_golden`, `open_is_fixed` (Dec28/CellGap/CellGap.lean:32, :42, :51, :68, :117). The golden stage is the stretch φ² and belongs to no prime.

## 51. A third of a turn

There's one move that everything in this part has been making without our saying so. It's called triality, and it's a third of a turn.

Take the cell, and look straight down one of its long diagonals. Turn it by a third. It looks just as it did before, and that's true at every stage of the jitterbug. But the six axes have changed places. Each of them has moved along by two.

Now look at the diagram that goes with six arrows. It's a centre with three legs. The turn leaves the centre where it is, and carries the three legs round, each onto the next. Two things that can trade places are common. That's just a mirror. Three things that all play the same part, and go round, are rare. Of all the diagrams of this kind, there's only one that can do it, and it's this one.

What are the three legs? Ask the prime three. It has four ways to divide, and they're the four long diagonals. One of them is the diagonal you're looking down. The turn leaves that one alone, and it carries the other three round. Those are the legs. So the diagram is one place on the tree of the prime three. It has three roads onward, and the road back has been left out. And why should it be three, and not some other prime? Because the diagonal that you turn about has a length whose square is three.

Look down the same diagonal at a stack of balls. The layers sit in three positions, and then they repeat. Every ball has twelve neighbours. Six are in its own layer, three are in the layer above, and three are in the layer below. The turn carries the three above round, each onto the next. They count just as the three colours of a quark do. Climb by one of them, and you've picked up a colour. Climb by all three, once each, and you're straight above the place you started from, with no colour at all. That's the rule by which three quarks make a proton.

Read the diagonal as time, and it gets better. A single coloured step is a step at the speed of light. All three together are slower than light. So none of them has a mass by itself, and the three together do. And if a colour is left over, a fault runs through the crystal from the place where it sits. The longer the fault, the more it costs, so a colour can't get away on its own. This is a crystal, and nobody has shown that it's a proton. But the rules are the same rules.

Now go up to E eight. Take two of those diagrams and stitch them together with three links. You're allowed to rearrange a diagram by certain moves, and after six of them, you have the diagram of E eight. You can find the seam in the crystal. Forty-eight of its two hundred and forty points belong to the two halves. All the rest are glue, in three packets of sixty-four. Give both halves their third of a turn, and the packets go round too, each onto the next. So the pieces turn, and the glue turns with them.

And look at what that does. A crystal isn't perfectly round. Take one shell of E eight, and compare it with a ball. At the first level where it can fail to be round at all, the plain symmetries, swapping two directions or flipping two signs, would still allow five different ways to fail. The third of a turn rules out four of them. There's only one way left, so each shell is out of round by a single number. The numbers are Ramanujan's. They're the ones we met in sixteen dimensions, in the pair that turns.

So the cell, the prime three, the three colours and E eight all hang on the same third of a turn. And it's just told us something. If E eight can only be out of round in one way, then that one way must mean something.

> **On screen**
> - The turn: x → y → z → x, about (1, 1, 1). Columns 1 2 3 4 5 6 go to 3 4 5 6 1 2. In 3 × 3 minors Δ₁₃₅ stays, and Δ₁₂₅ → Δ₁₃₄ → Δ₃₅₆ → Δ₁₂₅.
> - The prime three: n = i + j + k, with |n|² = 3. The four ways are n, and n turned by i, by j and by k. 96 = 24 × 4.
> - The stack: whole numbers (x, y, z) with an even sum. Up: (1,1,0), (1,0,1), (0,1,1), and together (2,2,2). The colour is minus the layer, counted in threes.
> - With the speed of light chosen so that one step up is light: (x + y + z)² − 2(x² + y² + z²) is 0 for a step, 12 for the three together, and 0 again for one step taken three times.
> - 240 = 48 + 64 + 64 + 64. The glue is two bits, and the turn sends (a, b) to (a + b, a): 01 → 10 → 11 → 01.
> - Out of round, shell by shell: the sum of x₁⁸, less its value on a ball, is −(3/2)·τ(n). For n = 1, 2, 3: −1.5, +36, −378, with τ = 1, −24, 252.

> **From the Lean**
> - `turn_is_triality`, `phase_keeps_triality` (LightRung.lean:126, :130), `starVar_rot2`, `lisi_tri_eq_rot2` (Triality.lean:137, :185): a third of a turn of the cell is the shift by two, at every stage, and it is the same turn on both halves of E₈.
> - `four_ways`, `turn_ways`, `turn_star`, `four_only_three` (ThreeLegs.lean:177, :210, :129, :216): the four ways of the prime three are the three legs and the axis, and the turn carries both round together.
> - `twelve_neighbours`, `up_states`, `baryon_steps`, `step_null`, `baryon_mass`, `confinement` (ColourStack.lean:143, :147, :153, :212, :227, :262): the layers are colours. The cost of a fault is put in, and there are no quarks of physics in it. `recon_act` (ym_gap, E8ColourMatch.lean): in E₈ the turn through red, green and blue is a third of a turn about (1, 1, 1).
> - `seam`, `A38_E8`, `halves_D4`, `glueClass_tri`, `glue_root_counts` (Seam.lean:42, :59, :66, :121, :162), `gr38_typeE8`, `gr38_lattice` (GrassmannE8.lean:110, :143): two halves and a seam make E₈, and triality turns the glue.
> - `tri_tri_tri`, `tri_leaves_D8`, `d8Form_tri_fixed_iff` (Triality.lean:181, :213, :298), `e8_defect_eq_tau_all` (DefectAll.lean:857): the turn leaves one way to be out of round, and on every shell its size is Ramanujan's number.
> - That only this diagram has a turn of three is a classical fact, not taken from the Lean.

## 52. Which way it's facing

So what is matter? All this time we've had a name for light, and no name for everything else. Now we can say what the rest is.

Go back to the cell. When we pointed it some other way in space, nothing moved in the Grassmannian. So what light sees is the cell with its direction forgotten. Take a step at the prime three, and flip the cell about a diagonal. Light keeps all of itself.

But suppose you don't forget. Paint a pattern on the cell, so that you can tell which way it's facing. Now a flip makes a difference. Average the pattern over the four flips, and only a part of it is left. So a pattern thins out as it goes along the tree, and light never does.

Now do the same thing with E eight. There's only one E eight, and every step from it comes back to E eight. That's why it seemed there was nothing in eight dimensions but light. But it doesn't come back facing the same way. If it were perfectly round, you couldn't tell. It isn't quite round, and we've just found the one way in which it isn't. So use that as the pattern. Take every step there is at a prime, and add up what comes back.

For light there were four pairs, three that zoom and one that's cold. For the pattern there are four pairs too. Two are zooms that light has as well. One is cold. But the largest of light's zooms is gone, and in its place there's a new pair, made from Ramanujan's numbers. If those numbers are small enough, the pair turns, at twice Ramanujan's angle. Pierre Deligne proved that they always are, in nineteen seventy-four. The crystal doesn't prove it by itself. It tells you where the turn has to be, and the same sum would hold if the pair zoomed instead. In this project it's checked prime by prime below fifty.

There's an older question about the same numbers. In nineteen forty-seven Derrick Lehmer asked whether Ramanujan's number is ever zero at a prime. Then the pair would stand at exactly a quarter turn. Congruences of Ramanujan's own kind push any such prime into a handful of remainders, and the project uses them to show it never happens below about four hundred trillion. Past that, it's open.

So that's what matter is here. Light is the crystal with its direction forgotten, and matter is the direction. Nothing was added to the crystal. The turn was in there from the start, and all you had to do was ask which way it was facing. And because of that third of a turn, there's only one thing to be found when you first ask.

The strong force makes the same division. Go round a loop, and it doesn't matter how you chose up at each corner. A quark does feel that choice.

So does the Higgs field. Put one on a doughnut, and split any other field into its part along the Higgs direction and its part across it. The part along goes straight through, unchanged. That's light. The part across turns, by twice the Higgs angle, and it has a mass, four times the square of that angle's sine. That's the W. It's heaviest exactly where the doughnut's twist acts as minus one, and that's where a vortex can sit.

As you climb, the turn comes nearer to the surface. In eight dimensions you have to look as far as the eighth power before you see it. In sixteen the fourth power is enough, and there are two crystals instead of one to carry it. In twenty-four you don't have to look for a direction at all. Just count the points in a shell, and Ramanujan's numbers are in the count.

Light just goes. Matter turns.

> **On screen**
> - Patterns on the cell, averaged over the four flips: a constant keeps 1. x·y·z keeps 1/9. The cubic one of the fourth power keeps −13/27.
> - Steps of E₈ at p, for light: p³ · [(p³ + 1/p³) + (p² + 1/p²) + (p + 1/p) + 2].
> - The pattern, added over all the steps, comes back multiplied by p⁵ + p⁴ + p² + p + τ(p)²/p⁸ = p³ · [(p² + 1/p²) + (p + 1/p) + 2 + 2 cos 2θ], where τ(p) = 2 p^(11/2) cos θ.
> - At three: τ = 252, θ = 72.6°. Light 27 · 41.48 = 1120, the pattern 27 · 12.80 = 345.7.
> - Where Ramanujan's numbers first appear: half the dimension plus the power is 12. 8: 4 + 8. 16: 8 + 4. 24: 12 + 0.
> - Lehmer: τ(p) = 0 forces p ≡ 1865699, 2798549 or 3264974 (mod 3264975 = 3³·5²·7·691). τ(3) = 252, τ(5) = 4830, τ(7) = −16744. Proved: τ(p) ≠ 0 for every prime below 396,156,469,247,999.
> - The Higgs torus: along the Higgs, unchanged; across, turned by 2a, with m² = 4 sin² a, at most 4.

> **From the Lean**
> - `flips_miss_light`, `light_keeps_all` (SpaceIsGauge.lean:58, :61), `photon_keeps`, `shape3_keeps`, `shape4_keeps`, `matter_spreads` (FourFlips.lean:78, :91, :95, :237): at three, light keeps all of itself and a pattern doesn't.
> - `jitter_eq` (E8Jitterbug.lean:535), `jitter_eq_sym2` (HeckeTauWire.lean:46): the pattern on E₈, summed over every step at an odd prime, with no hypothesis. The four pairs are this formula divided by p³.
> - That the last pair turns, |τ(p)| ≤ 2 p^(11/2) at every prime, is Pierre Deligne's theorem, not proved here. `deligne_at_lt_fifty` (SpectralRungs.lean:78): checked at every prime below 50. `ramanujan_iff_cancellation` (TowerCancellation.lean:193), `ramanujan_iff_uniformError` (RankinPower.lean:270): the same bound restated as cancellation, with the missing input named.
> - Counting the 240 roots of each neighbour gives only |τ(p)| ≤ about 6 p⁷ (worked out here, not in the Lean). Ramanujan needs 2 p^5.5.
> - `e8_defect_eq_tau_all` (DefectAll.lean:857), `lattice_count`, `theta_leechQ` (LeechTheta.lean:155, :334): 8 and 24, on every shell. `milnor_pair_degree_four` (E8Anisotropy.lean:560): 16, measured on the first shell only.
> - `tau_zero_classes`, `lehmerTau_iff_classes` (LehmerClasses/Classes.lean:126, :168), `lehmer_lt_396156469247999` (ClassesKolberg.lean:109). Published computer searches go further; this is the bound proved here.
> - `ad_cartan`, `massSq_eq`, `centre_iff_heaviest`, `vortex_iff_heaviest` (HiggsTorus.lean:88, :102, :203, :242): classical masses at a fixed Higgs value, not the gap of pure Yang–Mills.

## 53. Up the ladder

Let's go back to the Grassmannian and climb. Two cells and a seam gave us eight arrows. What about the rungs in between? Five arrows, six, seven, eight. Each new arrow glues on one more piece, by the same rule.

Let a wave be handed from corner to corner of the diagram, and ask our question. How large is its sum? It's always less than two, so it's a turn, and you can read off the angle. With five arrows it's sixty degrees. With six it's thirty, with seven it's fifteen, and with eight, at E eight, it's six. The angle closes as you climb. With nine arrows there's nothing left of it. The sum is exactly two, and a wave is handed on whole, the way light is. So the ladder climbs from a turn to the edge.

It doesn't end there. Put on six more arrows, from any rung you like, and you get back what you had, with one more E eight beside it, and two more planes. Each of those planes has one direction of space and one of time. We've met that plane. It's the one that a step needs. So nobody has to put time into this by hand. Keep gluing, and it comes out of the ladder.

There's one thing we don't have yet. The two cells inside E eight each have an angle of their own, and nobody has worked out how the seam ties the two angles together.

So E eight is what you get when you glue turning pieces together by one rule. A black hole can be put together like that too.

Let's count the steps out of E eight for ourselves, because the count shows how the crystal and the black hole are built.

E eight has eight directions, and all of them are space. At a prime, it comes apart into four planes. A step is chosen by picking out one ray of light in there, a direction whose length comes to nothing at that prime. So to count steps, we count rays, and we can do that one plane at a time.

A single plane has two rays. So the count starts at two.

Now add a plane, with two new rays of its own. How many rays are there altogether? There are only three ways to get one. It could be the first of the new rays, and that's one. It could be an old ray with some of the first new ray mixed in, and since there's a prime number of ways to mix, every old ray gives you a prime's worth. Or it could use the second of the new rays. Then you're free to choose everything in the old part, and the new part adjusts itself to make it light. That's as many as there are places in the old part.

So every time you add a plane, all of the old counts are multiplied by the prime, and there are two new ones, one at the bottom and one at the top. Do that three times, and you have eight counts. Those eight are the eigenvalues of the holonomy, one for each direction of E eight, and their sum is the number of steps.

Now fold the list in half, and the eight make four pairs. Each pair is a number and its inverse, once you measure it from the middle, so the number of steps out of E eight is four of our sums added together. And you can see where each of them was born. The plane that we began with gave two counts that are equal, and they've stayed equal all the way up. Its sum is exactly two, so that's the cold pair. Each plane that we added gave a small one and a large one, and a sum that's more than two. Those are the three warm ones.

Now build the black hole the same way. Its first plane is the plane of time, the one that becomes a disc in imaginary time. Then glue on three squares, and you're in eight dimensions, with three planes that spin and one for time. You begin with one plane, and you glue on three more.

E eight has four planes like that, and for E eight it's a theorem. Remember that it holds two copies of the diagram with three legs, stitched together. Call one copy plus and the other minus. In each copy the three legs are three colours, and the centre, moved along its legs, is time. Those are eight roots of E eight, all at right angles to one another. So the eight directions are three colours and time, and each of them comes with a plus and a minus. Put each colour's plus with its minus, and you have a plane. Do the same for time. The third of a turn carries each colour plane onto the next, and it leaves the time plane exactly where it was.

The centre of the diagram is half of time and half of colour. Its shadow on the three colours points along the line where they're all equal, and that's the line that the stack of balls called time.

Now average over the third of a turn. Whatever you start with, four directions are left, the centre's time and the stack's time, each with its plus and its minus. Every colour lands a third of the way along the stack's line. What the average throws away is colour charge, and on that the third of a turn is a turn by exactly a hundred and twenty degrees. And the shells of E eight can't tell the colours apart. Whatever you measure along one colour, summed over a shell, comes out the same along the other two.

Every direction of E eight counts as a plus, so this time is imaginary time. Turn it back to real time, and the time plane is the one plane where a zoom can live. That last step is a reading. What's proved is the frame of eight, the turn, the average, and the colour-blind shells.

That's why it's three and one in both. It goes on in the same way for sixteen, twenty-four and thirty-two, and as far up as you care to go. And the pieces match one by one. Each pair of the step is a hole by itself, and so is each of the moves that a step is made of. What we don't have is one map that carries the whole hole onto the whole step, or the hole's three planes of spin onto E eight's three colours.

> **On screen**
> - Arrows 5, 6, 7, 8, 9: the diagrams A₂, D₄, E₆, E₈, and E₈ with two directions of length nothing. The largest sum, 2 cos of 60°, 30°, 15°, 6°, 0°: 1, 1.732, 1.932, 1.989, 2. It's read at the drawing where the diagram shows itself.
> - Six more arrows: + E₈ + U + U, where U = (0 1; 1 0) has one length +2 and one −2. Determinants along the ladder: 3, 4, 3, 1, 0, 1, and round again.
> - One plane: rays xy = 0, two of them. N = 2.
> - Add a plane with rays e and f to n old directions: N → 1 + p·N + pⁿ. (1: the ray e. p·N: an old ray plus a multiple of e. pⁿ: f, plus any of the pⁿ places v, corrected by −q(v) e.)
> - 1, 1 → 1, p, p, p² → 1, p, p², p², p³, p⁴ → 1, p, p², p³, p³, p⁴, p⁵, p⁶.
> - At p = 2: 2, 9, 35, 135. E₈ has 135 steps at two, 1120 at three, 19656 at five.
> - The pairs: (p³, p³), (p², p⁴), (p, p⁵), (1, p⁶). So the count is p³ · [(1 + 1) + (p + 1/p) + (p² + 1/p²) + (p³ + 1/p³)].
> - At two: 135 = 8 · (2 + 2½ + 4¼ + 8⅛). Exactly three of the four are more than 2.
> - The hole in eight dimensions: one plane of time and radius, three planes of spin.
> - E₈ ⊃ D₄ ⊕ D₄, plus and minus. In each: three legs, the colours, and time = 2·centre + the three legs. Eight roots at right angles: colour₁ ±, colour₂ ±, colour₃ ±, time ±.
> - The turn: colourᶜ → colourᶜ⁺¹, time → time. The centre = (time − (1,1,1))/2.
> - The average (x + tx + t²x)/3: onto time ± and (1,1,1) ±. Each colour → (1,1,1)/3. On what's thrown away, ⟨x, tx⟩ = −½|x|²: 120°.
> - 240 roots: 48 with one sign, 192 with both, in three packets of 64 that the turn carries round.

> **From the Lean**
> - `rung_edges`, `nine_is_vacuum` (RungEdge.lean:189, :217), `ladder_step`, `ladder_base` (LadderLattice.lean:279, :284): the angles, the ninth rung, and six more arrows.
> - Not in these files: eight arrows with both cells' phases turning at once.
> - `isotropic_count` (ShtukaFamily.lean:139) and `photon_step` (LayerLadder.lean:211): the count, one plane at a time.
> - `spin_vertex_boosts` (CascadeSpins.lean:144): the count is p^spins times a sum of traces, and as many of them are more than two as the hole has spins.
> - `pairing_dual`, `pairing_product` (GlobalHoles.lean:51, :55).
> - `modular_hole`, `step_holes`: each pair, and each move of a step, is a hole. After searching the tree: no map from the whole Myers–Perry hole to the whole step.
> - `eight`, `node_eq`, `star_basis`, `four_of_time`, `charge_turn`, `colour_blind`, `glue_signs`, `colour_cycle_is_column_shift` (ColourTime.lean): three colours and time with their signs, as eight orthogonal roots; the average onto four time directions; the shells colour-blind. That this time is ours after the Wick rotation is a reading.

## 54. One shape, and nothing to add up

Penrose thought that rays of light were more basic than places. The best sign that he was right came much later, from the way particles scatter.

Send in five particles, and work out everything that could happen. You draw a pentagon with one particle coming in through each side. Every way of cutting the pentagon into triangles is a way for the five to interact, and the rule is to add all of them up. For five particles there are only five ways. For more particles the number explodes.

So look for something that doesn't care how you cut. Give a triangle a glow. Inside it's bright, along the sides it burns without limit, and just beyond each side it's negative.

Now put the next triangle beside it. On the wall between them, one glow runs up to infinity and the other runs down to minus infinity, at the same rate. When you add them, the wall goes out.

Add the third triangle, and only the outside still burns. Cut the pentagon in some other way, and you get exactly the same glow. The inner walls were never part of the answer. Only the shape is.

That's the idea of the amplituhedron, from Nima Arkani-Hamed and Jaroslav Trnka. There's one shape, and there's nothing to add up. They propose that its glow is how gluons scatter. For the polygon it's proved here, and so is the fact that inside the bigger shapes no wall is ever crossed.

So what is a wall? In space and time, it's a ray of light. Each corner of the picture stands for a ray, and two neighbouring rays meet in an event. Deep inside the shape, two distant events have no ray in common. On a wall, they do. The answer blows up exactly where light can get from one to the other.

> **On screen**
> - The glow of the triangle abc at Y: ⟨abc⟩² / (⟨Yab⟩⟨Ybc⟩⟨Yca⟩).
> - Two triangles that share ac: +1/⟨Yac⟩ and −1/⟨Yac⟩ on the wall. They cancel.
> - The five cuts: five sums, one value.
> - A wall between two events: the interval between them is 0.

## 55. Light first

So forget about places, and keep only the rays. What's a place now? It's wherever rays meet, one from every direction. So a place is a whole sphere of rays. Two places are two spheres, and they touch, in a single ray, exactly when light can get from one to the other. This is Penrose's twistor space.

Now let's put something into it. Pick a centre, and for every ray write down by how much it misses that centre. That's our function. It's one number for each ray.

Stand somewhere, and look at your own sphere of rays. Two of them don't miss at all, the one that goes straight in to the centre and the one that comes straight out. So the function is zero at two places. Tilt one of those rays a little, and it misses. If you're close to the centre, it misses by a little, and if you're far away, it misses by a lot. So how fast the function grows from its zero tells you how far away you are.

So the distance was never put in. You can read it off the light. There's a neat way to do it. Take one over the function, and add it up around a loop that runs between the two zeros. You can bend the loop however you like and the total stays the same. It's one over your distance.

If you use the square instead, you get one over the distance squared, which is how an electric field falls off. If you use the cube, you get the way a tide falls off, the stretching that gravity does. And if you let each ray bring its own direction into the sum, the total obeys Paul Dirac's equation for a particle with no mass. It's all in the one function.

Then where's the spin? Move the centre. Don't move it along any direction you could walk in, but in an imaginary one, by the amount of the spin. The two zeros lean toward each other, the distance becomes a complex number, and what comes out is the field of a spinning black hole. The spin of the hole is how far its centre has moved into imaginary space.

So light came first, and places, particles and gravity were read off it. All the rays through one point make a cone. Inside the cone is time, and outside it is space.

> **On screen**
> - From the distance d, a ray tilted by θ misses the centre by d·sin θ. Near θ = 0 that's d·θ, so the slope is d.
> - (1/2πi)∮ dz/f(z) = 1/f′(z₀) = 1/d, for any loop round that zero.
> - 1/f² gives 1/d². 1/f³ gives 1/d³.
> - The centre moved by i·a: d becomes r − i·a·cos θ.

## 56. One minus sign

What makes time different from space? It's a single sign. A step through space counts as a plus, and a step through time counts as a minus. Light is where the two cancel.

That minus is what makes a zoom possible. To stretch one ray and squeeze the other, you need one direction of space and one of time. If every direction counts as a plus, then a move that keeps all the lengths can only turn things. We saw that in E eight. And if there's only one minus, there's room for only one zoom. Everything at right angles to it is all plus, and it has to turn.

Now we can say what was really going on with the curves. We had a move on a doughnut, and a formula for its size, and the size could never be negative. André Weil found the same thing for every curve, however complicated. Multiply the curve by itself, so that you get a surface, and draw the graph of the move on it. Graphs on a surface cross each other, and counting the crossings gives you something like lengths and angles. On that surface, exactly one direction has the odd sign, and all the rest are alike.

The move does zoom, in the plane that holds the odd direction. That's light. It's the part of the count that everyone expects, one more than the prime. But that uses up the only odd sign there is. In every other direction the lengths all have one sign, so the move has no choice. It has to turn. That's why the count is only ever off by a little.

So the size that can't be negative, and the single minus sign, are the same fact. That's the reason the primes stay on their side of the edge, for every curve there is.

Is it the reason for Riemann's zeros too? It would have to look like this. Take waves instead of curves, and let the primes say how much two waves overlap. That gives lengths and angles again. The Riemann hypothesis turns out to say precisely that there's one odd sign, and never a second. A zero off the line would be a second one. That's our ghost.

So we know that it's true. But it was proved by another road, with the tables and the free divisions, and that proof doesn't tell you what's being counted. For a curve we can point to it. It's on the surface that you get by multiplying the curve by itself. So what's the surface here?

It's the whole numbers, multiplied by themselves, with infinity put in as one more place. You can glue it together one prime at a time. Going round a prime is a move on it, a slide by the logarithm of that prime. And the move has a graph, just as it has for a curve.

On any surface there's an old way of counting, and it carries Riemann's own name, with that of his student Gustav Roch. Here you put in a wave, and you get three numbers, a first, a middle and a last. The first and the last come from the two edges of the strip, and they're easy. All of the zeros are in the middle one. In November this project wrote down what the middle number has to be, and proved that the Riemann hypothesis says exactly that it's never negative. But it was only a number. There was nothing for it to be the size of.

Now there is, and it was OpenAI that built it. Set the edges so that they cancel, and only the middle is left. What's there is a space, and it has a size, and the size is half of a sum over all the zeros. Every zero puts in the square of what the wave weighs there, and nothing else puts in anything. A size can't be negative. So the reason is the same as it was for a curve.

There's one thing to be careful about. To build that space, they had to know already that the zeros are on the line. So this isn't another proof. It tells you what the proof was about.

And it tells you more. Going round a prime is a move on this space, a slide by the logarithm of that prime. Slide a wave, and every zero's share gets multiplied by a number. On the line that number only turns, so the size of the space doesn't change. The reverse is proved with nothing assumed. If sliding never changes the size, every zero is on the line.

That's an old dream of David Hilbert and George Pólya, that the zeros are the notes of something that keeps lengths. Here it is. Fill the space in, and multiplying each zero's part by its height is a fair operator, the kind that quantum mechanics uses for energy. Its notes are the heights of the zeros, and it's what does the sliding. Any list of heights would make a fair operator. What the line buys is that this one is the prime's own slide.

The step at a prime is two slides, one each way, and it multiplies each zero's share by the pair from Part Three. On the line that pair is a real number, and it's never more than twice the root of the prime. That's Ramanujan's bound, on this space.

And copies of the space can be glued, one to the next, along the diagram of a crystal. Glue eight of them along the diagram of E eight, and the count of Riemann and Roch comes out to one, the size of E eight's own cell. Glue four along the star with three legs, and it comes out to four, the size of each half of the Grassmannian. It's the gluing of Part Five, done on the space of the zeros. All of this sits on OpenAI's space, so none of it is a new proof either.

And for the notes of the billiard, we don't even know that it's true. All of them fall short of light, and every one that's been computed is on the circle. Whether they always are is Ramanujan's question, and it's still open.

> **On screen**
> - Lengths: x² + y² + … − t². A zoom needs both signs: (x, t) → (x cosh u + t sinh u, x sinh u + t cosh u).
> - On the surface C × C: the two rulings f₁, f₂ with f₁·f₂ = 1 and f₁² = f₂² = 0, one plus and one minus. The move scales them by 1 and p.
> - Square to both, every length has one sign. For D = 2gΓ + (N − p − 1)Δ this gives (N − p − 1)² ≤ 4g²p.
> - For our curve, g = 1: 2² ≤ 4 · 5.
> - For waves: the table of overlaps has one bar down, zeta's own wave at −½. Riemann's hypothesis: never a second.
> - A wave weighs P(s) at the point s. First − middle + last = (a − P(0))(b − P(1)) − ½ Σ |P(ρ)|², over the zeros ρ. Set a = P(0), and all that's left is the middle, of size ½ Σ |P(ρ)|².
> - Glue the wave to itself, moved round the prime q: each zero ½ + iγ is counted 1 + cos(γ log q) times. γ log q is the angle of its turn.
> - The slide by u: P(ρ) → e^((ρ − ½)u) P(ρ). At ρ = ½ + iγ that is e^(iγu), a turn. If every slide keeps every zero sum, every ρ is on the line.
> - The operator: (f_ρ) → (γ_ρ f_ρ). Self-adjoint, and its eigenvalues are the γ.
> - The step at q: q^ρ + q^(1−ρ) = 2√q cos(γ log q), at most 2√q. So ℓH¹(T_q v) ≤ 4q · ℓH¹(v).
> - Glued along the E₈ tree, widths 2, unit seams: χ = det E₈ = 1. Along the D₄ star: χ = 4.

> **From the Lean**
> - `weil_bound` (CastelnuovoSeveri.lean:56), for the curve. `graphPositive_iff` (FrobeniusGraphs.lean:110): the graphs of a move are positive exactly when its trace lies between −2 and 2.
> - `chiW_eq`, `h1_nonneg_iff_rh` (Nov01/RiemannRoch.lean): the three numbers for a wave, and the Riemann hypothesis as the sign of the middle one.
> - `h1W_eq_two_len` (WeilLength.lean:187): that middle number is twice the size of OpenAI's space. `riemannRoch_window` (:169), `weilForm_nonneg_of_zeta` (:221), `h1_echo_graph` (:277).
> - OpenAI's proof of its formula (`Spectral.Zeta`) compiles here, all of its cone, so these hold with no hypothesis: `exists_cohomology`, `riemannRoch_window_unconditional`, `h1W_eq_two_len_unconditional`, `h1_echo_graph_unconditional` (Unconditional.lean). `Spectral.Zeta` has Re ρ = ½ as a field, and their cone proves the Riemann hypothesis for Artin L-functions first and builds on it.
> - `laplace_flow`, `h1_flow_isometry`, `riemannHypothesis_of_flowInvariant`, `ramanujan_zero`, `ramanujan_h1` (HeckeFlow.lean:87, :128, :245, :352, :386). `riemannHypothesis_of_flowInvariant` uses no RH; that the slide keeps the sums (`flowInvariant`) comes from OpenAI's formula.
> - `generator_isSelfAdjoint`, `isEigenvalue_iff`, `hasDerivAt_flowOp`, `zeros_iff_eigenvalue` (HilbertPolya.lean:133, :152, :269, :172). Self-adjoint for any heights; the line is what makes it generate the slide. `h1Span_dense_sac` (Density.lean:159): ℓ² over the zeros is the completion.
> - `chi_treeDivisor`, `chi_E8_tree`, `chi_D4_star`, `det_A38`, `det_half_A38` (TreeCartan.lean:256, :340, :357, :375, :383). The Gr(3, 8) seed has cycles, where OpenAI's Lean gives no formula.

## 57. One tree

We began with an autumn when six famous questions seemed to give way together, and we asked if it was a coincidence.

It wasn't. Every one of them was about what can't be seen from one place. Primes, sums, powers and ranks all came down to the same fact, that you can't change something at one place without paying for it at another. And there's an object that this is a fact about. It's a lattice, changed at one prime. Going round that prime leaves a holonomy, and the changes are its trace.

And the primes didn't have to be put in. Ask Einstein's equations how large the universe is, and they can't say, because they only look nearby. All the universes that they can't tell apart are covers of one another, and the covers are built out of primes.

People had known for fifty years what such an object would do, over other kinds of numbers. Over the ordinary ones, nobody had it. Now we do, and it turned out to be something we'd already met somewhere else. Its step is a change of speed. Its eigenvalues are horizons. It has an entropy, a temperature, and a point where it's perfectly cold, and that point is Riemann's line. And it's glued together from the same little squares as the strong force.

So the primes, gravity and the force that holds matter together were asking the same question about a loop. When you've gone all the way round, have you turned, or have you grown? Light grows. Matter turns, and matter is only light's crystal with its direction remembered.

For the points on a curve, we've known the reason for a long time. Something is being counted, and a count can't be negative. For Riemann's zeros the answer came first. Now we can see what's being counted there too. It's the size of a space, on the surface that all the primes are glued into. So far it can only be built by using the answer. If somebody builds it without, then the reason will be the proof.

That's where this has got to. The strong force still needs its gap in the world we actually live in. The claim about water still has to be checked, though its best idea has already been put to use. The wave on the billiard table still has its question. And the object itself is proved in the first dimensions, and climbing.

When life exploded, half a billion years ago, it must have looked like a dozen separate beginnings. It was one tree.

This one has a trunk.

> **On screen**
> - A loop, and what it leaves behind, three times: round a prime, round a square, round a horizon.
> - The branches of the first chapter, and the trunk.
