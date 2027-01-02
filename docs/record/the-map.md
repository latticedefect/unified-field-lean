# The map between two geometries of the integers

constantterm/gln build the integers as a space that flows. The tree builds a shtuka: lattices, changed at one prime at a time. The map takes the loops of the first to a flow on groups of numbers, and gives every lattice a place on each loop. A leg of the shtuka is one turn.

[The record](README.md) · [Meet the integers](integers.md) · [The front page](../../README.md)

Drawn on the site: [The map between two geometries](https://latticedefect.github.io/unified-field-lean/themap.html)

**On this page**

- [In one paragraph](#in-one-paragraph)
- [A flow whose loops are the primes](#a-flow-whose-loops-are-the-primes)
- [The map](#the-map)
- [Where a lattice sits](#where-a-lattice-sits)
- [A leg is one turn](#a-leg-is-one-turn)
- [The points on no loop](#the-points-on-no-loop)
- [Where the zeros are](#where-the-zeros-are)
- [The zeros as notes](#the-zeros-as-notes)
- [One space for both sides](#one-space-for-both-sides)
- [The zeros as eigenvalues](#the-zeros-as-eigenvalues)
- [The windows are dense](#the-windows-are-dense)
- [The flow is the translation](#the-flow-is-the-translation)
- [The geometric side for every test function](#the-geometric-side-for-every-test-function)
- [One space carrying both sides](#one-space-carrying-both-sides)
- [What it connects](#what-it-connects)
- [What is assumed, and what is missing](#what-is-assumed-and-what-is-missing)

## In one paragraph

Take the numbers whose denominators are powers of `p`, the group `ℤ[1/p]`, and stretch it steadily. After the time `log p` it has been multiplied by `p`, and it is the same group again: it has gone round a loop of length `log p`. The groups of this kind, stretched like this, are a flow, and its closed loops are exactly the
primes. constantterm/gln's flow has loops of the same lengths, so their loops go into this flow, and there is only one way to do it. A lattice in `ℝⁿ` has a volume, and the volume, seen modulo powers of `p`, is a place on the loop of `p`. When the shtuka makes a leg at `p`, the lattice the two sides share has `p` times the volume: the
place goes once round the loop, and comes back.

## A flow whose loops are the primes

**Proved, no hypothesis** (`Vendor/Whole/Dec31/MeetIntegers/Scaling.lean`). A point is a subgroup `x R` of `ℝ`, `x ≠ 0`, with `R` any subring of `ℚ`; time `t` multiplies by `e^t`. No prime is mentioned.

- `mem_per`: the times at which `x R` returns are the logarithms of the positive units of `R`.
- **`closed_iff`**: it returns after a shortest time `ℓ > 0`, and at the multiples of `ℓ` only, exactly when `R = ℤ[1/p]` and `ℓ = log p` for a prime `p`.
- **`scaling_product`** (`Map.lean`): the product over the closed loops, `∏ (1 − e^{−sℓ})⁻¹`, is `ζ(s)` for `Re s > 1`. Every prime is there.

`ℤ` itself never returns: nothing but `1` is a positive unit. `ℤ[1/6]` returns at `log 2` and at `log 3`, which have no common measure, so it comes back as close as you like at arbitrarily small times and has no loop. One prime is what it takes to close.

The picture is Connes and Consani's: these are the points of their scaling site. What is here is its closed orbits, in Lean.

## The map

**Proved** (`Map.lean`), with constantterm/gln's loops as the hypothesis `OrbitSystem`:

- **`map`**: the point at time `t` on their loop of `p` goes to `e^t ℤ[1/p]`.
- `map_flow`: it keeps time. `map_injective`: it is one to one. `mem_range_map`: it reaches every point whose loop has the length of one of theirs. `finite_missed`: only finitely many loops are missed, those of the primes below their `p₀`.
- **`map_unique`**: any other one-to-one map that keeps time is this one, but for where each loop starts.

## Where a lattice sits

`seat`: a lattice `L ⊂ ℝⁿ`, of any rank, sits on the loop of `p` at `covol(L) ℤ[1/p]`. `map_seat`: on their loop that is the time `log covol L`. So one lattice has a place on every loop at once.

## A leg is one turn

**Proved** at every rank `8(k + 1)`, for the tree's shtuka (`RH.EveryLeg.rungAll`):

- `common_seat`: from `L` to what `L` and `L'` share, the seat moves by the time `log [L : L ∩ L']`, on every loop.
- **`leg_is_one_turn`**: with one leg, at the prime of a loop, that is once round: the seat is back where it was, and it is there at no earlier time.
- **`legs_turn`**: with several legs, the seat on the loop of `p` makes its own full turn, and is moved by the lengths of the others.

- `balanced_seat`: from `L ∩ L'` up to `L'` the seat goes back by the same time, so `L` and `L'` have the same seat on every loop: that is the balance at `∞`.

The degree of a leg was known here to be `log p`, the length of the loop (`degree_eq_length`). An equality of two numbers is now a motion: the leg goes round.

## The points on no loop

**Proved, no hypothesis** (`Free.lean`). A subring of `ℚ` is the set of primes it lets you divide by (`subringEquiv`). So there is one kind of point for each set of primes, and its set decides what its orbit does:

| primes inverted | example | the orbit | Lean |
|---|---|---|---|
| none | `ℤ` | a line: it never returns | `free_iff` |
| one | `ℤ[1/p]` | a loop of length `log p` | `loop_iff` |
| two or more | `ℤ[1/6]` | returns at a dense set of times, and never closes | `dense_iff` |

**The line joins the loops** (`line_to_loop`). Take the point of the line at time `t`, allow division by `p`, and you are at time `t` on the loop of `p`. So the one line of `ℤ` lies over the loops of all the primes at once, going round each at its own rate: `t / log p` turns.

A lattice sits on the line too, at `covol(L) ℤ`, and its seat on each loop is the shadow of that (`line_seat_to_loop`). On the line a leg at `p` is a step of `log p` and is not undone by waiting (`leg_on_line`). It is a turn on the loop because it is a step on the line.

**Where is it on several loops at once?** (`Winding.lean`.) Anywhere, and evenly so.

- `two_loops`, no hypothesis: on the loops of two primes the line spends equal time in equal areas.
- **`all_loops`**: the same on the loops of any finite set of primes, on OpenAI's theorem that the logarithms of the primes are algebraically independent (`OAIPiPrimeLogs`).

The second needs more than the first. To lie unevenly the line would need a relation `Σ nᵢ / log pᵢ = 0` with whole numbers `nᵢ`. For two primes that says `log p / log q` is rational, which unique factorisation forbids. For three it says `n₁ log q log r + n₂ log p log r + n₃ log p log q = 0`: quadratic in the logarithms, out of reach of linear
independence and of Baker's theorem. It is a case of Schanuel's conjecture. So the loops of the primes being free of each other, all together, is a statement of that depth.

## Where the zeros are

On the loop of `p` the line is back where it was at the times `log p, 2 log p, 3 log p, …` (`returns_are`). Give each return the length of its loop, and take all the loops together.

- **`primeMeasure_eq_returns`**, no hypothesis: that is the prime part of constantterm/gln's measure, the one that said how two pieces of the integers meet.
- **`zeros_from_returns`**, no hypothesis: for a test function `A` on `ξ > 0`, the sum over the zeros `Σ_ρ m_ρ ∫ A e^{ρξ}` is the two poles, `∫ A + ∫ e^ξ A`, less the infinite place, `∫ A/(1 − e^{−2ξ})`, less `A` summed over the returns.

So the zeros are not on any one loop, and not on the line by itself. They are what is heard when the line's returns to all the loops are taken together. This is the explicit formula; what is new is that its prime side is a count of returns in a flow.

## The zeros as notes

**Proved, on constantterm/gln's accepted flow** (`Notes.lean`). Their flow (`PointsFlow`, one of the 29 accepted statements) is unitary, gives each of its elements a time, and has eigenspaces whose dimensions are the orders of the zeros of the completed `ζ`.

- **`flowLine`, `flowLine_mul`**: each element of their flow is a time on the line of `ℤ`, and composing elements is moving along the line. Their time is the line's time.
- **`note_on_line`**: an eigenvector for the zero `½ + iγ` turns by `e^{iγξ}` when the line moves by `ξ`. It is a note of frequency `γ`.
- **`count_eq`**: in the strip the dimension of its eigenspace is the multiplicity of the zero of `ζ` (`Zeta23.WeilEF.completedZeta_zeros_strip`, in the tree). `notes_are_zeros`: there are no other notes.
- **`flow_trace`**: **the trace formula of the line.** The notes of the flow, each counted by the dimension of its eigenspace and played against a test function, are the two poles, less the infinite place, less the returns of the line to all the loops.

One side is the spectrum of a flow and the other is its closed orbits, as in Selberg's trace formula for a surface. As mathematics it is the explicit formula. What is added is that the counts agree and that the two sides share one clock.

**Where it stops.** The notes live on the points of constantterm/gln's curve, and the returns on subgroups of `ℝ`. They share the time and nothing else. One space carrying both is in the next section, in the form of absorbed notes.

## One space for both sides

**Proved, no hypothesis** (`OneSpace.lean`). The space is the one already here: the points `x R` of the scaling flow. A test function `A` on `(0, ∞)` gives a function on its points. At the point `xℤ` of the line it is the sum of `A` over the positive elements of the point, which are `x, 2x, 3x, …` (`mem_line_pos`): `lineSum A x = Σ A(nx)`. The notes of the flow are its eigenfunctionals, `g ↦ ∫ g(x) x^{s−1} dx`; moving `g` by the flow multiplies its note by `e^{−ts}` (`note_flow`).

- **The returns.** For `Re s > 1` the note of the line's function is `ζ(s)` times the note of `A`, and `ζ(s)` is the product over the closed orbits of the same flow (`note_lineSum`, `scaling_product`). Each loop is one Euler factor of the function on the line.
- **Poisson.** If `A` has mean zero, the line's function is smaller than every power of `x` near `0`, by Poisson's formula (`lineSum_poisson`, `lineSum_small`), and it vanishes for large `x`. So every note of it is defined, and equals `ζ(s)` times the note of `A` for every `s ≠ 1` (`note_lineSum_all`).
- **The zeros.** For `Re s < 1`, a note kills the line's function of every test function of mean zero if and only if `ζ(s) = 0` (**`notes_kill_iff`**), the trivial zeros `−2, −4, …` included. The zeros are the notes that the points of the line lose.
- **`one_space`**: both in one statement.

So both sides are on one space. The returns are the closed orbits of the flow, and they enter as the Euler factors of the line's function. The zeros are the notes that function lacks. This is Connes' spectral realisation of the zeros (1999) in its simplest form, built on the points of the scaling flow instead of on the whole adèle class space. It does not use constantterm/gln's flow.

**Where it stops.** The zeros are *absorbed*: they are where a functional vanishes on a space of functions. They are not eigenvalues of an operator with a positive inner product, which is what would give the Riemann hypothesis from the construction. The hypothesis is proved here anyway, by other means. Functions on the loops `ℤ[1/p]` themselves, and on `ℤ[1/6]`, are not used: the loops enter only through the function on the line.

## The zeros as eigenvalues

**Proved, from the proved Riemann hypothesis** (`Eigen.lean`). The absorbed notes become emitted ones.

- **The space.** `ℓ²` over the zeros of `ξ`. A window `g` of the Weil form goes to the family of its values at the zeros, `√m_ρ ĝ(γ_ρ)` (`toH`).
- **The inner product is the Weil form.** The squared norm of `toH g` is `W_x(g)`, the geometric side of the explicit formula: poles, less the infinite place, less the primes (**`norm_sq_toH`**). It is positive definite on windows: `W_x(g) = 0` only when `∫ g² = 0` (**`weilForm_definite`**), from the tree's count of distinct ordinates and the injectivity of the cosine transform.
- **The flow.** It turns the coordinate of the zero `½ + iγ` by `e^{iγt}`. It is unitary and a group in `t` (`norm_turn`, `turn_add`).
- **Its eigenvalues are exactly the zeros** (**`eigen_iff`**): `flow t v = e^{iλt} v` for every `t`, with `v ≠ 0`, if and only if `½ + iλ` is a zero of `ξ`. The eigenvector is the coordinate of the zero (`eigen_single`), and a window's weight on it is `√m_ρ` times its value there.

**Where RH enters.** Every zero is `½ + iγ` with `γ` real. That makes each term of the Weil form a square, so the form positive, so `toH` an isometry. Weil's criterion runs the other way, from positivity to RH; here RH is proved, and the Hilbert space is its consequence.

**Where it stops.** The flow is defined here on the side of the zeros; that it is the translation of the line is the section after next. The windows are dense in its mirror-symmetric part, and with the flow in all of it: see the next section. The space is built from the zeros. That the Weil form, which is defined from the primes, is its norm is the content.

## The windows are dense

**Proved** (`Dense.lean`), from the same proved RH as `Eigen.lean`.

- **Not in the whole space** (**`not_dense`**). A window is even, so its value at `γ` and at `−γ` are the same, and a zero `½ + iγ` and its mirror `½ − iγ` have the same multiplicity (`toH_reflect`). So `e_ρ − e_ρ̄` is orthogonal to every window. The Weil form sees only even functions.
- **In the mirror-symmetric part** (**`dense_even`**). The closure of the span of the windows is exactly the vectors with the same coordinate at each zero and at its mirror. The pair `e_ρ + e_ρ̄` is the limit of the wide windows `ψ(w/L) cos(γw)/L` as `L → ∞`, whose transforms are two peaks of width `1/L` at `±γ` (`cos_wide`, `pair_mem`). The limit is by dominated convergence, with the decay of a window's transform (`RH.ConnectWeil.cosTransform_decay`) and `Σ m_ρ/|ρ|² < ∞` (`xiZeros_summable_divisor_inv_sq`).
- **With the flow, in everything** (**`cyclic`**). The flow takes `e_ρ + e_ρ̄` to `e^{iγt} e_ρ + e^{−iγt} e_ρ̄`, and at `t = π/(2γ)` the two separate the zero from its mirror. So the windows and their images under the flow are dense in the whole space.

So the Hilbert space of `Eigen.lean` is the flow-invariant completion of the Weil form on windows: nothing in it is put there by hand.

## The flow is the translation

**Proved** (`Translate.lean`), from the same proved RH.

The flow was defined on the side of the zeros, because windows are even and their translates are not. Drop the evenness. A *test function* is any smooth function of compact support on the line. It goes to the family of its Fourier values at the zeros, `√m_ρ ∫ f(w) e^{iγ_ρ w} dw` (`toF`). These are square-summable, by the decay of a Schwartz function's transform and `Σ m_ρ/|ρ|² < ∞`.

- **`toF_translate`**: translating a test function by `t` along the line is the flow for the time `t`: `toF(f(· − t)) = flow t (toF f)`.
- **`toF_window`**: on windows `toF` is `toH`, so its squared norm there is the Weil form (`norm_sq_toF_window`).
- **`norm_toF_translate`**: the extended form does not see where on the line a function sits.
- **`translates_dense`**: the translates of the windows are dense in the Hilbert space of the zeros.

So the flow whose eigenvalues are the zeros (`eigen_iff`) is the translation of the line of `ℤ` (`line_flow`), acting on functions on it. The Hilbert space is the completion of the windows under those translations.

## The geometric side for every test function

**Proved** (`GeoSide.lean`), from the tree's two-sided explicit formula (`ConnesRZ.explicit_formula`, accepted on Prove2me and vendored) and the proved RH.

For a test function `f`, even or not, let `g(t) = ∫ f(s) f(s − t) ds`: how much `f` overlaps its own translate by `t` (`overlap`, `overlap_eq`). It is a test function and it is even.

- **`geometric_side`**: `‖toF f‖² = W(g)`, the Weil distribution of the overlap: `ĝ(0) + ĝ(1)`, less `Σ Λ(n) n^{−½} (g(log n) + g(−log n))`, plus the infinite place (`geometric_side_explicit`). At the prime power `n` the form reads how much `f` overlaps itself moved by `log n`, the length of a return of the line to the loop of `p`.
- **`overlap_translate`**: moving `f` does not change `g`, so the geometric side is translation invariant, as the zero side is (`norm_toF_translate`).
- **`mult_eq_zeroMult`**: the multiplicity of the Hilbert space, the divisor of `ξ`, is the order of the zero of `ζ` in the strip; `ξ(s) = s(s − 1)/2 · Λ(s)`.

For windows this is the old Weil form. For any `f` it says the Hilbert space's length is a count of how `f` overlaps itself at the returns of the line, corrected by the poles and the infinite place.

## One space carrying both sides

**Proved** (`Both.lean`), from the proved RH, the tree's explicit formula and the closed orbits of the scaling flow.

- **The space**: the test functions on the line of `ℤ`, the orbit of `ℤ` under the scaling flow, completed for one length `‖toF f‖`. The translates of the windows are dense in it (`translates_dense`).
- **The flow** is the translation of the line (`toF_translate`), and its eigenvalues are exactly the zeros (`eigen_iff`).
- **The zero side** (`zero_side`): `‖toF f‖² = Σ_ρ m_ρ |f̂(γ_ρ)|²`.
- **The returns side** (`returns_side`): `‖toF f‖² = ĝ(0) + ĝ(1) − Σ_{returns} ℓ e^{−τ/2} (g(τ) + g(−τ)) + arch(g)`, with `g` the overlap of `f` with itself. The sum runs over every return of the line to every loop: the loop of `p` has length `ℓ = log p`, and the line is back on it at `τ = kℓ`. The prime sum is exactly this (**`primeSum_eq_returns`**).
- **`one_space_both`**: all of it in one statement.

So one length on one space is computed from the notes of the translation and from the times the line comes back to its loops. It is the trace formula of the scaling flow, in the form the tree can prove. In `OneSpace.lean` the zeros were notes the space lacked; here they are notes it has.

**Where it stops.** The space is built with RH, which the tree proves; Connes' adèle class space carries both sides without it. The returns enter through the overlap evaluated at the return times; the loops `ℤ[1/p]` are not given functions of their own.

## constantterm/gln's shtuka, read by hand

This is a reading of their `ShtukaTheory`, lines 27598–28832 of `Challenge.lean`, and of the accepted statement `shtukas_definition` (line 37755) that uses it. Nothing here is ported or built.

**What the statement is.** `AbelianMotives.Shtukas` (line 37222) says that there is a *world*: a `HeightedPlaceSystem W`, sitting over a `Base` (which carries their `Flow Z` and their curve) at its sites (`W.In S`). It also says that four things hold in that world:

1. `Scaling.TheoremC W`: scaling at a prime is Frobenius.
2. `Statement.RepresentationHasShtuka W`: every Galois representation with bounded traces has a shtuka.
3. `LangTheoremOverIntegers W`: a lattice fixed by Frobenius is spanned by finitely many vectors.
4. `∀ m : Positive.Motive, m.IsPositive W`: positivity.

So a shtuka there is not a new kind of geometry. It is a structure inside this world, and the world is asserted to exist.

**The world.** `Preworld`, then `HeightedPlaceSystem`, lines 27960–28044.
- For every finite set `Ω`, a complete lattice `L Ω` with a rank `rk`, and *flags*: functions `ℝ → L Ω`, built from partitions of `Ω` (`chart`) and weighted by Gaussian measures.
- A **height** `ht` on `L Ω`. It is zero at `⊥` and `⊤`, submodular, lower semicontinuous, and zero on charts.
- A measure space of **places** `ω`. Each place has a characteristic `char ω`, which is a prime or 0, and an anchor in `Gal(ℚ̄/ℚ)`. Under `(char, anchor)` the places are distributed as counting measure on the primes times Haar measure (`law`).
- At each place, for each `Δ`, a **reduction** `red ω Δ`, a map of systems. It obeys a product formula: `liouville` bounds the integral over places of `Δ·(meet − rk)` by `ht X + ht Y`.
- A **Harder–Narasimhan** operator `hn`. It averages a family of flags indexed by the algebraic primes. It is additive, monotone and shift-equivariant, and its height is bounded by `4(∫b)²`.

This is an Arakelov-style setting. A place of characteristic 0 is the archimedean one, and heights are degrees.

**The index.** `Index`, line 27732: a type with an ultrafilter `𝒰` and a size `U ≥ 1` that tends to infinity. Its filters say when quantities are equal, moderate or negligible:
- `SizeLE m a`: `|m| ≤ e^{bU}` for every `b > a`;
- `HasSize m a`: `log m / U → a`;
- `Modulus n`: `n ≤ C U`.

Every statement is asymptotic along `𝒰`, so it is a statement about an ultraproduct. Their shtuka is a *nonstandard* object: a sequence of finite objects, compared only up to negligible error.

**Residues.** `Adic R`: a ring complete at a squarefree `L > 1`, for example `ℤ_ℓ`. `Res R M n = M / Lⁿ M`. A family of **boxes**, `Boxes R M`, gives one flag on `Res R M n` for each depth `n` and each level `t`. The basic box on `R` itself is `β`. It reads a residue by its digits: the part below `Lᵗ` weighs `−1`, the part above weighs `0`.

**The shtuka of a representation.** `GalRep.shtuka`, line 28282, builds the shtuka from `ρ`. For each box it takes the Harder–Narasimhan average of the Frobenius matrices `ρ(Frob_v)` acting on `β`, over the primes in the window `[x, e^{1/2} x]` (`Galois.window`), weighted by `log p / p` (`raw`), at `x = e^{(log n)²}`. It is a prime sum with Mertens' weights.

**What a shtuka must satisfy.** `ShtukaOf`, line 28665, has seven clauses:
- `low`: it is a lattice of height at most `s/m` for every `m` of size zero.
- `scale`: changing `s` by a factor of size zero changes nothing.
- `value`: at every Frobenius place it is a lattice in the fibre.
- **`frobenius`**: at a place over `p`, the shtuka at scale `pʲ s` and the shtuka at scale `s` are carried into each other by conjugation by `Fʲ`, with bound 0 both ways.
- `short`: each Frobenius matrix is a vector of size `θ·a`, where `p` has size `a`. This is the trace bound `|tr ρ(Frob_u)| ≤ C N(u)^θ`, read as a size.
- `unique`: any other low lattice in which the Frobenius matrices are short is the same one.
- `algebra`: the vectors form a filtered algebra, and `x` is a vector exactly when `y ↦ tr(xy)` is bounded.

`RepresentationHasShtuka`, line 28684, then says the following. Take a semisimple `ℓ`-adic representation `ρ` of a number field's Galois group with `|tr ρ(Frob_u)| ≤ C N(u)^θ`. There is a trace `tr` on the `ℤ_ℓ`-algebra spanned by the image of `ρ`, equal to the matrix trace, and a family `Z(s)`, such that `ShtukaOf W ρ θ tr Z I s` holds for every index `I` and every positive scale `s`.

**`TheoremC`**, line 28577, is the same clause for the Harder–Narasimhan averages. At a place `ω` of characteristic `p`, the average at scale `p·s`, moved by `Frob_ω⁻¹`, reduces at `ω` to the average at scale `s`.

**Positivity.** `Positive.Motive`, line 28596, is a `ℤ₂`-algebra `O` with:
- a Galois representation `ρ`;
- an involution `d` that reverses products, with `ρ(Frob_v)·d(ρ(Frob_v)) = p²`;
- integer traces bounded by `Cp`.

`IsPositive` says that the norm `tr(d(x)·x)` of a vector fixed by a Frobenius is at least 0. This is Rosati positivity. It is the positivity Weil used to prove the Riemann hypothesis for curves over finite fields.

### Where it meets the map

- **Their `frobenius` clause is our `legs_turn`.** Scaling is multiplicative: in the flow's time, `log(pʲ s) = log s + j·log p`. So "scale by `pʲ` at a place over `p`" is "`j` turns round the loop of length `log p`". By `closed_iff`, the loop of `ℤ[1/p]` is the only loop of that length, and by `leg_is_one_turn` the leg at `p` is exactly one turn. Their clause puts `Fʲ` in the same place. **The Frobenius at `p` is one turn of the scaling flow round the loop of `p`.** That is the one identity the two sides share.
- **Their own Base says it.** `ModelOverPrimes.Tied.frob` (line 28896), a field of their `Base`, says the following. For `p ≥ 5` and almost every place `v` over `p`, every element `z` of the stabiliser of `v` with `Z.pos z = log p` is sent by `γ : Z → Gal(ℚ̄/ℚ)` to a Frobenius at `p`, up to inertia. So in constantterm/gln itself, the element at time `log p` in a place's stabiliser is the Frobenius. Their curve `Theta` is built the same way (`congruent`, line 11768): shifting `t` by `j·log p` hardly moves `A(t)` at the divisor of `p`. Their `LangTheoremOverIntegers` assumes, among other things, that the part of the shtuka killed by `g` does not change as `s` runs from `1` to `p = char ω`, that is, over one turn.
- **Their lengths are our lengths, proved** (`RH.MeetIntegers.GLnFlow`, `Dec31/MeetIntegers/Lengths.lean`). Their `Flow`, `Flow.line` and `Flow.HasLength` are copied word for word, and none of their statements is assumed. `hasLength_iff`: on their line flow, the periods of `H` have length `ℓ` in their sense exactly when our orbit of `H` is `Closed` with period `ℓ`. `hasLength_point_iff`: so, with `closed_iff`, the periods of `x R` have a length exactly when `R = ℤ[1/p]`, and then the length is `log p`. Their clause in `Curve.Arithmetic.primes`, `log p = kℓ`, holds with `k = 1`. Standard axioms only.
- **Their rational primes need no hypothesis** (`RH.MeetIntegers.GLnPrimes`, `Dec31/MeetIntegers/PrimeNumbers.lean`, join 739). gln makes the rational primes the primes of their line flow, `ratPrimes : Primes Flow.line` (line 15075), at the times `log p`. What that needs is the class `PrimeNumbers` (line 13727): `Σ_p (log p/p)·f(log p − t) → ∫ f` for continuous compactly supported `f`, the prime number theorem in smoothed form. In their file its instance is a `sorry` (line 15194). Here `primeNumbers : PrimeNumbers` is proved, with the class copied word for word, from `θ(x) = x + o(x)`, which the tree has from RH (`RH.PrimeErrors.theta_sharp`). Standard axioms. The loops of our flow, weighted by their length over `e^{length}`, converge to Lebesgue measure as time runs.
- **The space of the zeros is quaternionic** (`RH.MeetIntegers.Quaternion`, `Dec31/MeetIntegers/Quaternions.lean`). gln's Hilbert space of rational points `H1` (line 18879) carries a cup form `ω u v = ⟪J u, v⟫`. Its `J` is antilinear, commutes with the flow, and has `J² = −1` (`RationalPointsDuality.star`, `ZerosArePoints₂.quaternions`), and the form is alternating. On `ℓ²(zeros of ξ)` with `turn`, the same structure is `J a (ρ) = sign(γ_ρ) · conj (a (1 − ρ))`. It is an antiunitary with `J² = −1` (`quat_quat`) that commutes with the flow (`quat_turn`), pairs `½ + iγ` with `½ − iγ` (`quat_eigen`), and gives an alternating form that the flow keeps (`cup_alternating`, `cup_turn`). It comes from the functional equation and from no zero being real. The sign is what makes `J²` equal `−1`. Standard axioms. gln's statement is that the points' flow carries this quaternion; here it is on the zeros' side, proved.
- **Every Dirichlet `L`-function, and `χ` paired with `χ̄`** (`RH.MeetIntegers.DirichletZeros`, `Dec31/MeetIntegers/DirichletZeros.lean`). gln's `H1` splits over the irreps of the flow's compact part, which are Dirichlet characters in the idèle class group (`Irrep`, `HasOrder`: the order of `L(π)` at `½ − it`, with `TheoremB`, `ZerosArePoints₂.eq` and the conjugate pair in `star`). For every `χ ≠ 1`:
  - `ℓ²` over the zeros of `L(χ)` carries a unitary flow whose eigenvalues are exactly the zeros on the line (`eigen_iff`, by grh-compact's `New.grh`);
  - an antiunitary isometry to the space of `χ̄` takes one flow to the other and `½ + il` to `½ − il` (`conjc_turnc`, `conjc_eigen`).

  Standard axioms. Still to do: multiplicities. The coordinates are one per zero, not one per order.
- **One space at level `N` for all its characters** (`RH.MeetIntegers.LevelSpace`, `Dec31/MeetIntegers/LevelSpace.lean`). gln's flow has a compact part, and their `H1` splits over its irreps with a height `t`. On the zeros' side at level `N`: `ℓ²` over the pairs (character mod `N`, zero of its `L`), with the flow of `ℝ × (ℤ/N)ˣ` acting by `χ(u) e^{iγt}`. It is unitary and an action, and its joint eigenvalues are exactly the pairs `(χ, l)` with `L(χ, ½ + il) = 0` (`joint_eigen_iff`). The character is read in the compact part and the zero in the time, as in gln's `Irrep.matrix`. Standard axioms.
- **The levels fit together** (`RH.MeetIntegers.LevelMaps`, `Dec31/MeetIntegers/LevelMaps.lean`). In the strip, lifting `χ` from level `M` to level `N` does not change the zeros: the new Euler factors vanish only on `Re s = 0` (`factor_ne_zero`, `zero_changeLevel_iff`). So the level-`M` space embeds isometrically in the level-`N` space (`norm_emb`), and the flow of `ℝ × (ℤ/N)ˣ` restricts to that of `ℝ × (ℤ/M)ˣ` through `(ℤ/N)ˣ → (ℤ/M)ˣ` (`act_emb`). The level spaces form a directed system of unitary flows, as gln's compact part `Ẑ^×` is the limit of the `(ℤ/N)ˣ`. Standard axioms.
- **The level spaces glued into one, with the flow of `ℝ × Ẑ^×`** (`RH.MeetIntegers.LimitSpace`, `Dec31/MeetIntegers/LimitSpace.lean`, Tom: "glued"). The levels are glued along `LevelMaps.emb`: a point of level `N` is identified with its image at every level above (`incl_emb`). Ẑ^× is OpenAI's `UnitHat = ∏_p ℤ_pˣ`, with its reductions `res N` and their surjectivity. It acts through each level's characters, and with time this is a unitary action of `ℝ × Ẑ^×` that restricts to each level's flow (`actAll_incl`). Its joint eigencharacters are exactly `u ↦ χ(res N u) e^{ilt}` for the zeros `½ + il` of every Dirichlet `L(χ)`, at every level (`joint_eigen_iff`). So every Dirichlet `L`-function is read off one unitary flow of `ℝ × Ẑ^×`, gln's flow with its compact part, on the zeros' side. Standard axioms.
- **Their positivity and ours are the same kind of positivity.** `weilForm_definite` is the Weil form as a squared norm `‖toH f‖²`. `IsPositive` is the Rosati form as a norm. In Weil's proof for curves, the second gives the first. Here no theorem joins them yet.
- **Their prime sum and ours.** The shtuka is built from `Σ (log p/p)·ρ(Frob_p)` over windows. Our returns carry `log p` at times `k·log p` (`primeSum_eq_returns`). These are the same primes with different normalisations: Mertens' weights there, the explicit formula's here.
- **The word "shtuka" names two objects.** In the tree, the shtuka is the rung: two lattices `Lz`, `L'z` and the seat between them (`rungAll`). In gln it is a Harder–Narasimhan–averaged family of flags on residues. The two meet only at the `frobenius` clause above. Nothing yet carries one into the other.

### Arakelov: the time of the flow is the degree

gln's world is Arakelov geometry done with lattices, and the tree already has two pieces of it.

- **The time of the scaling flow is minus the Arakelov degree** (`RH.MeetIntegers.ArakelovTime`, `Dec31/MeetIntegers/Arakelov.lean`, standard axioms). An Arakelov divisor of degree `d` on `Spec ℤ̄` is the lattice `cℤ`, `c = e^{−d}`, with `h⁰ = log θ(c²)`. Riemann–Roch on `Spec ℤ̄` is `arakelov_rr` (Nov01). The point `cℤ[1/p]` of our flow is the union of the divisors `(c/pᵏ)ℤ`, of degrees `−log c + k log p`, and its renormalised degree is `−log c` (`Nov08/ThetaOrbits`, `renormalized_moves`). That file also found that this degree is *not* a function of the point, because `c` and `pc` give the same subgroup. Two theorems here:
  - `degree_mod_period`: with `closed_iff`'s period, two representatives differ by a whole multiple of `log p`. So the degree is a function of the point with values in `ℝ/(log p)ℤ`, the circle of the loop.
  - `degree_is_time`: the point at time `t` on the loop of `p` has degree `−t`, modulo `log p`.
  So one turn round the loop is a change of degree by `log p`, the Arakelov degree of the prime `p`. The rung's version of this was already here: `Legs.degree_eq_length`, where the log index of the modification is the sum of its loops' lengths.
- **The seat keeps the degree, and each leg lowers it by one turn** (same file). The Arakelov degree of a lattice `L ⊂ ℝⁿ` with the standard metric is `arDeg L = −log covol L`.
  - `seat_degree`: the seat of `L` on the loop of `p`, `covol(L) ℤ[1/p]`, has renormalised degree `arDeg L` modulo `log p`.
  - `rung_degree`: the tree's shtuka with legs at the loops `V` has `arDeg (L ∩ L') = arDeg L − Σ_{v ∈ V} ℓ(v)`.
  So the map from lattices to the loops keeps the Arakelov degree, and a leg at `p` lowers it by `log p`, the degree of `p`.
- **The leg at `∞` is the scaling flow, and the product formula keeps the seat in place** (same file). The tree's shtuka with `∞` as a leg (`RH.CdBalance.InfModification`) scales the form on `L'` by `c`, and `degChangeInf = log [L' : M] − log [L : M] − (n/2) log c`.
  - `seat_scale`: scaling a lattice by `s` moves its seat by the time `n log |s|`.
  - `seat_inf`: the seat of `√c·L'` is the seat of `L` moved by the time `−degChangeInf`, on every loop at once. The change of Arakelov degree with `∞` as a leg is minus the time the seat moves.
  - `balancedInf_seat`: a modification balanced with `∞`, which is the product formula, leaves the seat where it was. The finite legs' turns are undone by the flow at `∞`. This widens `balanced_seat`, which needed `c = 1`, to every scale.

  Connes's scaling action belongs to the archimedean place. Here that is a theorem about the tree's own shtuka.
- **gln's degrees are the Arakelov theory of hermitian bundles** (`Degrees`, line 10603):
  - `deg D X = vol D X − ht X`;
  - `vol_add`: twisting by `E` adds `rk · deg E`;
  - `exact`: the degree along a short exact sequence;
  - `SlopesLe`: the slope condition of Stuhler and Grayson;
  - `Places.integral_order`: the orders of a divisor at the places integrate to its degree, the product formula;
  - `PrimeDivisors`: each prime's divisor has degree `1`. Their `log p` enters through the flow (`Code.congruent`) and the prime number theorem with weight `log p/p` (`equidistributed`, line 10790).

  The tree has the degree of lattices (`CdBalance`, `arDeg`) and Riemann–Roch on `Spec ℤ̄` (`arakelov_rr`). It has no slope filtration of its own: that is only in Alpöge's port (`P/Framework/ArakelovDegreeBounds`, `PrimePowerFiltrations`).

- **gln's rules hold for the tree's degree** (`RH.MeetIntegers.ArakelovDegrees`, `Dec31/MeetIntegers/Degrees.lean`, standard axioms, no hypothesis). Each is one of their `Degrees` or `Places` fields, read by hand, proved for `arDeg L = −log covol L`:
  - `arDeg_twist` (their `vol_add`): scaling `L ⊂ ℝⁿ` by `s` is twisting by the divisor `E = −log |s|` at `∞`, and `arDeg (s·L) = arDeg L + n·E`. `slope_twist`: the slope `arDeg/n` moves by `E`.
  - `arDeg_sub` (their `exact`, with a quotient of rank 0): a sublattice of the same rank has `arDeg M = arDeg L − log [L : M]`, the degree `log #(L/M)` of the torsion quotient. `slopesLe_sub` is their `SlopesLe` in equal rank. It says no more than `arDeg M ≤ arDeg L`, because no rank drops.
  - `integral_order_nat` (their `integral_order` for the divisor of an integer): `Σ_{d∣n} Λ(d) − log n = 0`. The orders at the finite places, each weighted by `log p`, cancel the place at `∞`: the product formula. `principal_twist`: so `arDeg (n·L) = arDeg L − n_rk · Σ_{d∣n} Λ(d)`, the same von Mangoldt weights the explicit formula puts at the returns (`primeSum_eq_returns`).
  - `degree_cocycle`: `arDeg A − arDeg B = log [A : D] − log [B : D]` for `D ≤ A, B`, Alpöge's relative degree `rel A B − rel B A` (below). `arDeg_modification`: for the tree's shtuka `E` (`InfModification`), `arDeg L' − arDeg L = degChange E`. **The `degChange` of `RH.AbsoluteShtuka`, defined in December as `log [L' : M] − log [L : M]`, is the change of Arakelov degree.**
  - `seat_prime_pow`: the seat of `pᵏ·L` on the loop of `p` is the seat of `L`. Scaling by `pᵏ` is `k·n` whole turns, which is gln's `frobenius` clause seen on the seat.
- **Riemann–Roch along the flow** (same file). `rr_flow`: at time `t` the lattice `e^t ℤ` and its dual `e^{−t} ℤ` have `h⁰ − h⁰(dual) = −t`. That is `arakelov_rr` with `K = 0`, read at every time of the scaling flow, so the time of the flow is minus the Euler characteristic. `rr_seat`: the rank-one lattice `covol(L) ℤ` that carries the seat of `L` has `h⁰ − h⁰(dual) = arDeg L`. `rr_chain` (Nov08) is the same along the chain `(pᵏ/c)ℤ`: one turn adds `log p` to both sides.
- **Alpöge's slope machinery, read by hand** (`Ports/AlpogeP05/AlpogeP05/P`, the readable paths in each file's header).
  - `LatticeSystemsAndDegrees/LatticeSystem` (`M24585`, `w738040`): for every finite `ι`, a lattice `L ι` of sub-objects. It has a unit `o` (the trivial line bundle), a relative volume `rel A B ∈ [0, ∞]`, and a degree `w907786 A = rel A oᶥ − rel oᶥ A`. A shift `shift s` is an order isomorphism of `L ι` that keeps `rel`, with `rel (shift s oᶥ) oᶥ = s·#ι`. The shift is twisting at `∞`, and that field is gln's `vol_add` and `arDeg_twist` here.
  - `ClosedSubmoduleSystem` (`M52314`, `v556251`): the same over `ℤ`, with closed sub-objects `C ι` and a shift `w857491 t` on them that decreases for `t ≥ 0`. Its condition at `ℓ` (`v001542 ℓ`) says that multiplying by `q ≠ 0` is the shift by `v_ℓ(q)`. **At the place `ℓ`, scaling by `q` is `v_ℓ(q)` steps.** That is `seat_prime_pow` and gln's `frobenius` clause, in his terms.
  - `FiltrationHeights` (45 files): on `v556251`, `v857391 S = rel S (shift 1 oᶥ)` is the rank, `v498322 S S' = rel S S' − rel S' S` is the relative degree, and `w605439 S n` is the height of `S` against a line `n`, the limit of `v498322 (nᶥ ⊓ shift(−φ) S) S` as `φ → ∞`. It is `0` against `o` and at `⊥`, and `#ι · deg n` at `oᶥ` (`w362334`, `w753899`, `w034898`). `degree_cocycle` is his `w790545` for lattices.
  - `BoundedStepFiltrations`, `MapDegreeDefects`: the degree defect of a matrix `t`, `v918804 t S = Σ_ℓ log ℓ · rel(S.map t, (S at ℓ).map t)`. It is the finite half of the product formula, the same sum as `integral_order_nat`.
  - `PrimePowerFiltrations` (`StableGLAndDigitModels`, `GoodRuleTowers`, `LiftingModels`, `EquivariantRules`, `AsymptoticGeometry`, 179 files): the local systems `pl ℓ` built from `ℤ/ℓᵏ` and their digit models. This is the analogue of gln's `Adic R`, `Res R M n = M/Lⁿ M` and the digit box `β`.
  - The rung lattices `Lz`, `L'z` sit in this as follows: `arDeg_modification` is `v498322 L' L` with `rel X D = log [X : D]` through `D = L ∩ L'`, and the legs are the primes `ℓ` where `v_ℓ` of the two indices is not zero (`down_legs`, `up_legs`).
- **Alpöge's geometry against gln's world, field by field.** `v746865` (`M32461`, `P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry`) against `Preworld`/`HeightedPlaceSystem` (`Challenge.lean` 27960–28044):
  | gln | Alpöge | |
  |---|---|---|
  | `L Ω`, a complete lattice with rank `rk` | `M.Sub ι`, with rank `w553964` of total mass 1 (`mass`) | same |
  | places `ω`, measure: counting on primes × Haar on `Gal(ℚ̄/ℚ)` | `pl : Nat.Primes → local system`; the sum `Σ_ℓ log ℓ · …` | his carry no Galois anchor |
  | `char ω` | the prime `ℓ` itself | same, finite places only |
  | `red ω Δ`, a map of systems | `w199037 ℓ` into `pl ℓ`, keeping rank, products, `⊓ comap` (`w087250`, `w789482`, `w373948`); and `red P` into the residue geometry over `𝔽̄_P`, keeping rank (`w884336`) | his has two maps: local at `ℓ`, and residue at `P` |
  | `liouville`: `∫ Δ·(meet − rk) ≤ ht X + ht Y` | `w626813`: `Σ_ℓ log ℓ · Σ_i rel(…) ≤` the archimedean term `w082968` | both are product-formula inequalities |
  | `ht`, zero at `⊥`, `⊤`, submodular | none as a field; `w605439` is a height relative to a line | gln adds it |
  | `hn`, Harder–Narasimhan averages | none | gln adds it |
  | Frobenius at a place (`TheoremC`) | `w282760`: `q·S = shift (v_ℓ q) S` at `ℓ`; an action `w167406` of the group of `act`, compatible with `w199037` (`w378212`) | his Frobenius is the shift |

  Existence is proved on his side (`w811547 : Nonempty v746865`). No Lean map carries a `v746865` into a `Preworld`, because gln's `ht` and `hn` have nothing to be built from in his fields.
- **Three of the four closing steps are changes of Arakelov degree** (`RH.MeetIntegers.IntegerLegs`, `Dec31/MeetIntegers/IntegerLegs.lean`, standard axioms). `degChange_eq_arDeg`: a modification of `ℤⁿ` sent into `ℝⁿ` has `arDeg (L' ⊗ ℝ) − arDeg (L ⊗ ℝ) = degChange`. So Beal's flag (`flag_arakelov`: `k log p` below `ℤ²`), the rank's common quotient (`quot_arakelov`: `Σ v_p(N) log p` below `ℤ²`) and abc's Frey lattice (`frey_arakelov`: Szpiro, at most `(6 + ε) Σ_{p∣ABC} log p + log K`) are Arakelov degrees of lattices. The zeros' product formula (`ColdPrice.ProductFormulaAt`) is joined over `ℚ` since 1 January (`RH.ZerosBalance.zeros_arakelov`, join 925): its bound is minus the Arakelov degree of the line through the tensor; over every number field too (`RH.ZerosBalance.Fields.zeros_arakelov_field`, join 929), with the line `𝓞_K · T` a lattice of the mixed space.
- **gln's Harder–Narasimhan lattice, in equal rank** (`RH.MeetIntegers.HNLattice.fullSubHN`, standard axioms). The sublattices of finite index of `L ⊂ ℝⁿ`, with rank `n` and degree `arDeg`, are an instance of their `HarderNarasimhanLattice` (line 12298, copied word for word). Supermodularity holds with equality by the second isomorphism theorem, and torsion is `arDeg_sub`. Lower rank, the case where slopes differ, needs a Gram-determinant covolume and is not here.
- **gln's Harder–Narasimhan lattice, in every rank** (`RH.MeetIntegers.HNAllRanks`, `Dec31/MeetIntegers/HNAllRanks.lean`, join 797, standard axioms). The obstacle above was that lower rank needs a Gram-determinant covolume and supermodularity. Both are proved in Alpöge's row0b port (`Formalism.F.covol`, `degree_supermodular`). So `allSubHN`: the sublattices of every rank of a lattice in a Euclidean space, with rank and degree `−log covol`, form gln's `HarderNarasimhanLattice`. The torsion condition is strict (`deg_lt_of_lt`), and the degree is bounded by `μ_max` (`deg_bounded`). On `ℝⁿ` this degree is the tree's `arDeg` (`allSubHN_full`). gln's `h0`, `h1` and Harder–Narasimhan step are therefore defined on the tree's lattices in every rank, with Stuhler and Grayson's filtration given by Alpöge's `hnStep`.
- **The tree's shtuka moves between semistable lattices of one slope** (`RH.MeetIntegers.Semistable`, `Dec31/MeetIntegers/Semistable.lean`, standard axioms). An even lattice, with every `x·y` even, has every rank-`r` sublattice of degree at most `−(r/2) log 2`, because its Gram matrix is twice an integer matrix of determinant at least 1 (`deg_le_of_even`). If it is also self-dual for `½ x·y`, its covolume is exactly `2^{n/2}` (`covol_eq_of_evenUnimodular`), so it is semistable of slope `−½ log 2` (`semistable_of_evenUnimodular`). By the tree's `real_evenUnimodular`, `E8^{k+1}` and the lattice with any legs put on are both such lattices (`rungAll_semistable`). So the shtuka is a modification between two semistable lattices of the same slope, and its Harder–Narasimhan filtration is trivial at both ends. Every leg stays in the semistable locus.
- **gln's `h⁰` is the Legendre transform of Alpöge's polygon** (`RH.MeetIntegers.HZero`, `Dec31/MeetIntegers/HZero.lean`, join 816, standard axioms). gln define `h0 = sup (deg x + w rk x)` and `h1 = h0 − (deg + w rk)`, with Riemann–Roch holding by definition (copied word for word). Alpöge's row0b polygon was already in the tree (`hnPoly`, `HNSlopes`), so gln's `h⁰` is its Legendre transform, for every lattice. `h0_eq` gives `h⁰(w) = Σ_j max 0 (s_j + w)` over the Harder–Narasimhan slopes, attained at `hnStep(−w)`, and `h1_eq` gives `h¹(w) = Σ_j max 0 (−(s_j + w))`. A semistable lattice has all its slopes equal (`slopeList_of_semistable`). So at both ends of the shtuka, for every set of legs, `h⁰(w) = max 0 (n (w − ½ log 2))` and `h¹(w) = max 0 (n (½ log 2 − w))` with `n = 8(k+1)` (`rung_h0`, `rung_h1`). This is not the theta `h⁰` of `arakelov_rr`.
- **Alpöge's abc runs on the same kind of world, and he proves it exists.** Project 05 (`Ports/AlpogeP05`, all 2,254 modules compiled, `RH.AlpogeP05Bridge.uniformImpl`) is built on an *arithmetic Gaussian geometry* (`P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry`, `AlpogeP05.w357961.v746865`). It has:
  - lattices of subspaces `M.Sub ι` with a rank of total mass 1, as in gln's `System.total_eq`;
  - a place `pl ℓ` for every prime;
  - a residue geometry over `𝔽̄_P` with a reduction `red P` that keeps rank, as gln's `red ω Δ` does;
  - a product-formula inequality: `Σ_ℓ log ℓ · (local defect at ℓ) ≤` an archimedean bound. This is the counterpart of gln's `liouville`, which bounds `∫ Δ·(meet − rk)` over the places by `ht X + ht Y`.

  Its existence is proved with no hypothesis (`P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel`, `w148654`, then `w811547 : Nonempty v746865`). gln's `Shtukas` asserts the existence of such a world, with Galois anchors, heights and Harder–Narasimhan added. **Not done:** carrying Alpöge's geometry into gln's `Preworld` field by field. His places are indexed by primes, theirs by primes and Galois anchors. He has no height `ht` and no `hn`.

### The other accepted statements that touch this

- `weight_monodromy_theorem`: the weight and monodromy filtrations agree at every prime. This is the local form of purity that `short` assumes through `θ`.
- `riemannForMotives`: purity and the Riemann hypothesis for motives, with Hasse–Weil for smooth proper varieties. It is the global statement whose local engine is positivity.
- `weights_zero_one_iff_abelian_varieties`: weights 0 and 1 are exactly the abelian varieties. These are the motives `Positive.Motive` is built to model, with `ρ d(ρ) = p²`.
- `hasse_weil_smooth_proper`, `section_conjecture_theorem`, `p_curvature_theorem` and `eigenvalue_one_quarter_implies_artin` do not use the shtuka world.

## What it connects

| | what the prime `p` is there | where `log p` appears | Lean |
|---|---|---|---|
| the flow | a closed loop | its length | `closed_iff` |
| the zeta function | one factor | `e^{−s log p}` | `scaling_product` |
| two pieces of the integers | a distance at which they meet | the distance, and the weight | `turn_weight`, `primeMeasure_at_prime` |
| the shtuka | a leg | its degree, now a turn | `leg_is_one_turn` |
| lattices | what the volume does not see | the period of the seat | `seat_closed` |
| the tones of the modular surface | nothing of its own: the tones are the other reading of the flow | | `orbits_and_tones` |
| a wave of the billiard | an element of `SU(2)`, up to conjugation: one plaquette | | `distinct_waves_independent` |

The last two rows are readings, not consequences of the map. The theorems named there are proved, but none of them uses the map.

## What is assumed, and what is missing

- **Assumed:** that the closed loops of constantterm/gln's flow are the primes (`OrbitSystem`). It is a theorem of their repository (`fieldOfIntegers`) and not one of the 29 statements that were checked. Everything about the scaling flow, the seats and the turns holds without it, with the primes themselves as the loops.
- **Easy, given the lengths:** two loops of the same length always have a map that keeps time. What had to be proved is that the scaling flow has these loops and no others, that the map is forced, and that a leg is a turn.
- **Missing: the rest of their curve.** Their `A(t)` lives in a continuous geometry and has more in it than its loops. The map starts from the loops, and says nothing of the rest.
- **Missing: what `x ℤ[1/6]` is on the other side.** The orbits that come back without closing have no counterpart named in constantterm/gln's curve.
- **Missing: the waves.** The map does not carry a wave from the surface to the loops.
- It says nothing about the mass gap.
