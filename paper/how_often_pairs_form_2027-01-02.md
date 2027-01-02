# How often a field makes a pair (2027-01-02)

*An electric field can pull an electron and a positron out of empty space. The energy says whether it can: two rest masses. A wave says how often: it crosses the
gap between the electron's two levels with an exact chance, read off at the moment the levels are nearest. And the waves in a box are counted by Riemann and Roch's
theorem on the whole numbers.*

What a pair is, is Tom's, in §2.3.9 of [`docs/DERIVATION_CHAIN_CLEAN.md`](../docs/DERIVATION_CHAIN_CLEAN.md): the electron goes with time and the positron against it,
their charges add to zero, light must bring two rest masses, 1.022 MeV, and a nucleus must take the momentum. This note proves each of these, and then the rate.

Each statement is marked **Lean** (a theorem here, on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`) or **reading**
(an interpretation no proof checks). §10 says what was known before, §11 what is put in. Lean `v4.33.1`, Mathlib `0df444a`. Units `ħ = c = 1`.

---

## 1. The statement

A uniform field pulls an electron of mass `m` with the force `ε`. Take a box of side `L` for a time `T`, and count the pairs made in it: two for each momentum that
passes the gap in that time, each with its chance (§5).

**Theorem 1** (Lean, `how_often`). For every `T > 0`, as the box grows,

```
pairs / (L³ T)  →  ε²/(4π³) · e^(−πm²/ε).
```

For a finite box the number is known exactly too (Lean, `made_eq`).

## 2. What a pair costs

**Backward is anti** (Lean, `backward_is_anti`). In every metric and every field, a path of a charge `e` run backward in time is a path of the charge `−e`, and only so.
Its energy changes sign. The reason is one line: the push of a field is odd in the velocity, and that of the metric is even.

**No path turns round** (Lean, `never_turns`, `two_bands`). Paths that go with time and paths that go against it are parted by a gap of energy. Far from everything it is
`2m`. Near bodies at rest it is less, by the rate of the clock there. So a path of an electron never becomes a path of a positron.

**What light must bring** (Lean, `light_pays_iff`). A ray of energy `E` can make a pair at a nucleus of mass `M` at rest if and only if

```
E ≥ 2m + 2m²/M.
```

*Proof.* Energy and momentum together have a length, and lengths of this kind only grow when they are added. The ray and the nucleus have the length `√(M² + 2ME)`, and the
pair and the nucleus at least `2m + M`. At equality all three move as one. ∎

| the ray meets | least energy |
|---|---|
| a lead nucleus | 1.022001 MeV |
| a carbon nucleus | 1.022045 MeV |
| another electron | 2.043996 MeV, which is `4m` |

So 1.022 MeV is never quite enough, and it is the limit for a heavy nucleus (Lean, `more_than_two`, `heavy_nucleus`). What the ray brings above `2m` is the motion of the
three, to the last bit (`excess_is_motion`). One ray alone never makes a pair (`light_needs_a_partner`); two rays need `E E′ ≥ m²` (`two_rays`). On the way back, a pair at rest
that turns into two rays gives each the energy `m`, in opposite directions (`rest_gives_two`).

## 3. One wave crosses the gap

A path cannot cross. A wave can. Take a wave with two parts whose levels of energy come together and part again:

```
i a′ = x a + κ b,      i b′ = κ a − x b.
```

The levels are `±√(x² + κ²)`, never nearer than `2κ`. Long before, `a` is the lower one; long after, it is the upper one. The whole `|a|² + |b|²` does not change.

**Theorem 2** (Lean, `chance`). Let a solution start wholly in the lower level: `b → 0` as `x → −∞`. Then as `x → +∞` its share in the upper level goes to `e^(−πκ²)`, and the rest is in the
lower. Nothing is approximated, and nothing else is asked of the solution.

*Proof.* **One solution.** Let `s = 1 + iκ²/2` and

```
F_s(x) = ∫₀^∞ t^(s−1) e^(−(1+i)xt − t²/2) dt.
```

Then `F_s′ = −(1+i) F_(s+1)`, and by parts `s F_s = (1+i) x F_(s+1) + F_(s+2)`. So

```
B = e^(−ix²/2) F_s,      A = ((1−i)/κ) e^(−ix²/2) ((1+i) x F_s + F_(s+1))
```

solve the two equations. Since `Re s = 1`, we have `|F_s(x)| ≤ 1/x` for `x > 0`. So `B → 0` at `+∞`, and `|A|² → N`, where `N = |A|² + |B|²` is the whole.

**Turned round.** The law is the same when `x` becomes `−x`: `R(x) = (A(−x), −B(−x))` is a solution too, and it starts in the lower level. Any two solutions keep their determinant. For `R` and a
solution that starts below, it goes to zero at `−∞`, so it is zero, and the solution is a multiple of `R`. It is enough to follow `R`.

**Read off in the middle.** Two solutions also keep their product `ā a′ + b̄ b′`. For `(A, B)` and `R` it is `|A(0)|² − |B(0)|²` at `x = 0`. At `+∞` the second term dies and `|A|² → N`, so
`|A(−x)|² → (|A(0)|² − |B(0)|²)²/N`. The share of `R` above is therefore

```
( (|A(0)|² − |B(0)|²) / (|A(0)|² + |B(0)|²) )².
```

**The middle is `Γ`.** `F_s(0) = 2^(s/2 − 1) Γ(s/2)`. With `y = πκ²/4`, Euler's `Γ(z) Γ(1 − z) = π/sin πz` gives

```
|A(0)|² = π/(2 sinh y),      |B(0)|² = π/(2 cosh y).
```

The quotient is `(cosh y − sinh y)/(cosh y + sinh y) = e^(−2y)`, and its square is `e^(−πκ²)`. ∎

**What it says.** Whether the wave has crossed is settled by what it is when the levels are nearest. The number there, `|Γ(1 + iν)|² = πν/sinh πν`, is the one behind Hawking's radiation in
this tree (Lean, `gammaSq_eq`).

## 4. Dirac's electron

**Theorem 3** (Lean, `dirac_plane`, `electron_chance`). For a wave of momentum `p`, Dirac's equation in the field is

```
i ψ′ = ((p₃ + εt) α₃ + M) ψ,      M = p₁α₁ + p₂α₂ + mβ,      M² = m² + p₁² + p₂².
```

Every solution that starts wholly in the lower level is in the upper one at the end with the share `e^(−π(m² + p₁² + p₂²)/ε)`.

*Proof.* `α₃² = 1` and `α₃M = −Mα₃`. Split `ψ` by `α₃ = ±1`, and let `μ² = M²`. Each component of the two parts is a wave of Theorem 2, with `x = √ε (t + p₃/ε)` and `κ² = μ²/ε`. Add them up. ∎

The two levels are `±√((p₃ + εt)² + μ²)` (Lean, `levels`), so they are never nearer than two rest masses: the price of §2 stands in the law as the width of the gap. The field sets how fast they pass.

**The sea is full** (Lean). If electrons could share a state, their energy would have no floor; as they cannot, the least energy is that of every lower level filled once (`RH.Pauli.electron_is_anti`), and only one state has it (`one_sea`). An electron that comes up leaves an empty place behind, which is the positron. For each momentum there are two lower levels, the two turns of the
electron (Lean, `two_turns`).

**Theorem 3′** (Lean, `lifted`, `places_left`, `none_lifted`; join 1004). Take the full sea at any finite list of momenta as one wave of all its electrons, and let the field act. Long after, the mean number of electrons above is the sum over the list of `2 e^(−π(m² + p₁² + p₂²)/ε)`, as many places are empty below, and
the chance that none is above is the product of `(1 − e^(−π(m² + p₁² + p₂²)/ε))²`.

*Proof.* The wave is a determinant of one-electron waves. Overlaps of determinants are determinants of overlaps, and these waves have nothing in common at any time. So the mean is the sum of their chances, and the chance of none the product of what they miss. ∎

## 5. Counting the waves is Riemann and Roch's theorem

In a box of side `L` the momenta are `2πn/L`. Three sums are needed.

- **Along the field.** A wave is at the gap when `p₃ + εt = 0`. In the time `T` that happens to `⌈εTL/2π⌉` of them (Lean, `passes_iff`, `passes_count`).
- **Across it, twice:** `Σₙ e^(−π(2πn/L)²/ε)`.

The sum across is `Σₙ e^(−π(cn)²)` with `c = 2π/(L√ε)`. In this tree that is `e^(h⁰(D))`, where `D` is the Arakelov divisor on the whole numbers of degree

```
deg D = log (L√ε / 2π),
```

the number of lengths of the field that fit in the side of the box, in logarithms. Riemann and Roch's theorem there says `h⁰(D) − h⁰(−D) = deg D`.

**Theorem 4** (Lean, `across_sum`). The sum across is `(L√ε/2π) · e^(h⁰(−D))`, and `h⁰(−D) → 0` as the box grows.

So the theorem splits the count into the size of the box and a remainder that dies:

```
pairs = ⌈εTL/2π⌉ · 2 e^(−πm²/ε) · (L√ε/2π)² · e^(2h⁰(−D)).
```

Divide by `L³T` and let `L → ∞`: `(ε/2π) · 2 · (ε/4π²) · e^(−πm²/ε)`, which is Theorem 1. ∎

This is Poisson's summation, the identity from which Riemann drew the functional equation of `ζ`. It is not a likeness: the sum over an electron's momenta and the sum over the sections of `D` are the same sum.

## 6. The chance that there is none

**Theorem 5** (Lean, `none_at_all`). Let each wave be for itself. The chance that no pair is made falls as `e^(−w L³ T)`, with

```
w = ε²/(4π³) · Σ_(j ≥ 1) e^(−jπm²/ε)/j².
```

The rate of pairs in Theorem 1 is the first term of this sum, and the two are often taken for one another. `w` is the larger. A level holds one electron, so a wave brings one pair or none, and the
chance of none is the product of the `1 − e^(−πμ²/ε)`, less than it would be for free counts. Without mass the sum is `ζ(2)`, and `w = ε²/(24π)` (Lean, `no_mass`).

## 7. Near a charged hole

Two numbers rule a charged hole. Write its radius `r₊`, its charge `q`, and its potential at the edge `Φ = q/r₊`. In the boost `α` that turns mass into charge, `Φ = tanh (α/2)` (Lean, `edge_potential`, `edge_tanh`).
For a particle let `e` be its charge for each unit of mass.

- **Whether.** A pair costs nothing somewhere outside the hole if and only if `eΦ > 1` (Lean, `free_somewhere_iff`). That is exactly where the gas of charged pairs of this tree stops to exist (`gas_rests_iff`).
  Then one partner goes free and the other never leaves (`partner_stays`).
- **How often.** With the field at the edge in Theorem 1, the exponent is `π (m r₊)/(eΦ)` (Lean, `edge_exponent`), with `m r₊` the radius in lengths of the particle's wave.

So free is not often. At a fixed `eΦ > 1`, the chance goes to zero as the hole grows (Lean, `free_not_often`). The field of a hole is not uniform, so the second line is a good approximation only for holes that are large
against the wave, and that step is a **reading**. For one kind of hole the exact law is known:

**Theorem 6** (Lean, `hole_makes`, `throat_wave`; join 989). Near the edge of a hole with as much charge as mass the metric and the field are those of `V = M/r`, which is an exact solution by itself (`throat_exact`). Let a particle without spin have
the charge `q` and the mass `m`, turn `n` times, and let

```
u² = (qM)² − (mM)² − (n + 1/2)² > 0.
```

Then of every wave below zero energy that only falls in at the edge, `1 + N` times as much comes back from the hole as was sent, with

```
N = (e^(−2π(qM − u)) − e^(−2π(qM + u))) / (1 + e^(−2π(qM + u))).
```

*Proof.* The wave equation in this metric is `φ″ + (1 − 2qM/x + (1/4 + u²)/x²) φ = 0`, `x` large at the edge and small far out. One solution is an integral, `W(ζ) = e^(−ζ/2) ζ^(1/2 − iu) ∫ s^(a−1) e^(−s) (ζ + s)^c ds`, for a complex distance `ζ` in the half-plane to the right.
On `ζ = −2ix` it is the wave for one sign of the charge, and on `ζ = 2ix` the wave for the other. At the edge each is simple, and what flows there is `e^(πl)` and `−e^(−πl)`, up to one factor, `l = ∓qM`. Far out `W` is made of `ζ^(1/2 + iu)` and `ζ^(1/2 − iu)`, and the two amounts are the same at both ends of a small half-circle, up to
something that dies with its radius (`HalfTurn.arc`). But the powers themselves turn by `e^(±πu)`. What flows is what goes in less what goes out, so there are two equations for two amounts. ∎

**`N` is the number of pairs** (Lean, `forced`, `extra_is_pairs`; join 1004). In the quantised field let `a` be the quantum that is sent, and let what comes out of the edge, which has the other charge, be made by `c†`. What returns is then `A a + B c†`. It is a quantum like the one sent, with the same exchange rule, exactly if `|A|² − |B|² = 1`. For one sent `|A|² = 1 + N` come
back, so with nothing sent `|B|² = N` do. Nothing is left to choose. So pairs need more charge than mass (`border`), and a wave that fits: the border of `free_somewhere_iff`, with the wave's own size in it. And as the hole grows with the force `ε` at its edge held, `N → e^(−π(m² + p²)/ε)` (Lean, `flat_limit`): the uniform field is the face of this law for a large hole.

Charge equal to mass, `e = 1`, is the border. Bodies with no more charge than that are never free in pairs (Lean, `no_own_kind`), and they are the ones that can rest beside each other or fall together. An electron has `2.04 · 10²¹` times more.

### One law behind the numbers

Hawking's number, the hole's and the uniform field's come from one sentence. Each of these waves lives between two ends. At one, the edge, it only turns, as `x^(il)`. At the other it is a sum of powers `x^p`.

**Theorem 6′** (Lean, `one_law`, `half_is_full`; join 1013). *Seen from the edge, one full turn about the other end multiplies the wave by `e^(−2πl)`:*

```
⟨w, M w⟩ = e^(−2πl) ⟨w, w⟩,
```

*where `⟨ , ⟩` is what flows and `M` the full turn.*

*Proof.* Half a turn multiplies `x^p` by `e^(iπp)`. Two powers `p`, `p′` flow together with a weight that half a turn multiplies by `e^(iπ(p̄ + p′))`. So what flows after half a turn has the factor `e^(−iπp̄) e^(iπ(p̄ + p′)) e^(iπp′) = e^(2πip′)` for each pair, and that is what the wave shares with itself after
a full turn. At the edge the wave is `x^(il)`, and half a turn lowers its square by `e^(−2πl)`. That it stays as simple there through the half-turn is proved for each of the waves below (Lean, `hole_why`, `electron_after`, `spinless_after`). ∎

| | `l` | the number | |
|---|---|---|---|
| Hawking's radiation, frequency `ω`, surface gravity `κ` | `ω/κ` | `N/(1 + N) = e^(−2πl)` | `hawking_number` |
| a charged hole, charge `L = qM` | `−L` | `N = (e^(2πu) − e^(−2πu))/(e^(2πL) + e^(−2πu))` | `hole_number`, `hole_closed` |
| an electron at a charged hole, charge `L = qM` | `−L` | `N = (e^(2πu) − e^(−2πu))/(e^(2πL) − e^(−2πu))` | `spin_number` |
| an electron in a uniform field, `κ² = (m² + p²)/ε` | `κ²/4` | `N = (e^(−2πl))² = e^(−πκ²)` | `electron_number` |
| a particle without spin there, `b = (m² + p²)/ε` | `b/4` | `N = (e^(−2πl))² = e^(−πb)` | `spinless_number` |

At the hole the number is read at the far end: the law and what flows are two equations for what goes in and what comes out. In a uniform field the far end is the middle of the time, `x²` is the distance, and a full turn of `x²` takes `x` to `−x`, from one edge to the other. So there the number is a square. For the electron this is a second
proof of Theorem 2, with no value of `Γ` in it.

**Theorem 6″** (Lean, `no_spin`, `without_spin`; join 1013). A particle without spin in a uniform field obeys `φ″ + (b + x²) φ = 0`. Of every wave that goes only forward in time at first, `e^(−πb)` comes to go backward, and `1 + e^(−πb)` goes on.

The number is the electron's. But of the electron `1 − N` goes on, since no two can share a state, and here `1 + N`.

### An electron at the hole

**Theorem 8** (Lean, `hole_makes_electrons`, `hole_dirac`, `dirac_rest_iff`; join 1017). Take Dirac's equation for the charge `q` and the mass `m` in the metric and the field of Theorem 6. Let the electron's wave turn with `k = j + 1/2 = 1, 2, 3, …`, and let `u² = (qM)² − (mM)² − k² > 0`. Then of every wave below zero energy that only falls in at the
edge, `1 − N` of what was sent comes back, with

```
N = (e^(2πu) − e^(−2πu)) / (e^(2πqM) − e^(−2πu)),      0 < N < 1.
```

*Proof.* Among bodies at rest, each with as much charge as mass, clocks and rods at rest turn only by the slope of `log V`, and all that this adds to Dirac's operator is half of it (Lean, `spin_still`, `dirac_still`). Divide the wave by `√V`, and Dirac's equation for one frequency is an equation on flat space. With a turning wave of an electron (Lean, `spun_up`, `spun_down`) it
becomes two equations in `x = M²w/r`, `a′ = −i(1 − qM/x) a − (ν/x) b` and `b′ = i(1 − qM/x) b − (ν̄/x) a`, `ν = k ± imM`. `a` falls in and `b` comes out. One solution is an integral again, for a complex distance, and half a turn leads from the wave for `qM` to the wave for `−qM`, each simple at the edge. Far out the powers are `x^(±iu)`. The one law and what flows
are two equations for two sizes. ∎

**`N` is the number of pairs** (Lean, `forced`, `electrons_from_nothing`). What returns is `A a + B c†`, and it is an electron exactly if `|A|² + |B|² = 1`. For one sent `1 − N` comes back, so with nothing sent there are `N`. Without spin the pairs are what comes back too much, and with it they are what is missing. The sign is in the powers: `1/2 ± iu` without spin and
`±iu` with it, and a full turn of `x^(1/2)` is `−1`.

**Theorem 9** (Lean, `same_rate`, `all_ways`; join 1017). Add `N` over all the ways an electron's wave can turn, `4k` for each `k`. For a hole that grows with the force `ε` at its edge held, the pairs for each time from within `r₀`, over the volume `4πM² r₀` of space and time there, go to

```
ε²/(4π³) · e^(−πm²/ε),
```

the rate of Theorem 1. So the momenta in a box, counted in §5 by Riemann and Roch, and the ways to turn round a hole are one count.

## 8. At the big bang

The law of §4 asks only for two matrices that exchange with a minus. Let the mass grow as `γt`, with no field. Then mass and momentum change places:

**Theorem 7** (Lean, `bang_chance`). For `i ψ′ = (γt β + p·α) ψ` the share is `e^(−πp²/γ)`.

That is a neutrino of momentum `p` in a universe of radiation that goes through its bang: equation (125) of Boyle, Finn and Turok, for spin ½. A charge in a field and a mass in a growing universe are one law.

## 9. In numbers

These follow from Theorem 1 and the constants of nature; they are arithmetic, not Lean. The exponent is one at `π m²c³/(eħ) = 4.16 · 10¹⁸` V/m.

| field | pairs for each m³ and second | |
|---|---|---|
| `1 · 10¹⁶` V/m | `2 · 10⁻¹²⁹` | never |
| `3 · 10¹⁶` V/m | `4 · 10⁻⁸` | about one a year in a cubic metre |
| `1 · 10¹⁷` V/m | `5.5 · 10³⁵` | five thousand in a cubic micron in 10 fs |

Between never and a flood the field grows tenfold. That is the `e^(−1/ε)`: no number of small steps in the field gives it.

## 10. What was known

- **The crossing** is of 1932: Landau, Zener, Stückelberg and Majorana. The usual proof goes through Weber's functions and their behaviour at infinity. Short proofs without it have been given, by contour
  integration (Ho and Chibotaru, 2014) and by a functional equation (Sun, 2025).
- **The rate** is Nikishov's (1969), and the series of §6 is Schwinger's (1951). That these are two rates, and which is which, is set out by Cohen and McGady (2008).
- **The positron as an electron backward in time** is Stueckelberg's and Feynman's; the crossing of the levels in a strong field, Klein's and Sauter's.
- **The least energy** `2m + 2m²/M` is in the textbooks, and the `4m` at an electron with it.
- **The neutrinos** are Boyle's, Finn's and Turok's.
- **The number at a charged hole** is that of Chen, Kim, Lin, Sun and Wu (2012), by Whittaker's functions; the space at its edge is Bertotti's and Robinson's (1959).
- **The Riemann–Roch theorem** of §5 is classical, and was in this tree.
- **Full turns.** That they settle what comes back from a hole is in Castro, Lapan, Maloney and Rodriguez (2013), and Kim (2014) has Schwinger's exponent as a loop with a number of turns, in an approximation. The number without spin is of Narozhny and Nikishov (1970).

We have not found the proof of Theorem 2 by the turn `x → −x` and the two values of `Γ`, nor the count of §5 written by `h⁰`, in the few papers looked at. That was a short search, not a survey, and no priority is claimed. We found no
formal proof of the crossing or of the rate. What is new here is the proofs in Lean, from Dirac's equation to the rate, and the joins: to the charged hole, to the gas of pairs, to the big bang and to the divisor.

## 11. What is put in, and what is not shown

**Put in.**
- The field is uniform and holds still.
- The electrons do not act on each other.
- At the charged hole, that the space at the edge stands for the whole hole; in the sum of Theorem 9, `2k` ways to lie for each `k` and hand, and the volume.
- A wave counts in the time `T` if its two levels are nearest within it.

**Not shown.**
- **That every wave with an edge and powers obeys the one law of §7.** It is shown for the four.
- **The rate for the whole hole**, and for holes with less charge than mass, which are warm. Theorems 6 and 8 are at the edge of a hole with as much.
- **That the turning waves of Theorem 8 are all there are.**
- **The sea of all momenta as one state.** Theorem 3′ is for every finite list of them, and §5 adds the lists up.
- **What the pairs do** to the field that makes them, and to each other.
- **How often light makes a pair** at a nucleus (Bethe and Heitler). §2 has only the least energy.
- **That an electron has 428 cells**, or why its mass is 0.511 MeV. §2.3.9 reads the pair as two rounds of cells; nothing here touches that.
- **A second reader.** No one has checked these files independently.

## 12. The Lean

All in `Vendor/Whole/`. Each file of `Jan01/ShrinkingPair` prints the axioms of its theorems, and all are standard.

| file | theorems used here |
|---|---|
| `Jan01/ShrinkingPair/PairMaking.lean` | `backward_is_anti`, `never_turns`, `two_bands`, `light_needs_a_partner`, `partner_stays`, `edge_potential`, `edge_tanh`, `free_somewhere_iff`, `no_own_kind`, `gas_rests_iff` |
| `Jan01/ShrinkingPair/LightPays.lean` | `light_pays_iff`, `more_than_two`, `heavy_nucleus`, `excess_is_motion`, `two_rays`, `rest_gives_two` |
| `Jan01/ShrinkingPair/OneWave.lean` | `chance`, `special`, `middle`, `of_special`, `starts_below` |
| `Jan01/ShrinkingPair/ElectronWave.lean` | `levels`, `sea_to_air`, `dirac_matrices`, `two_turns`, `dirac_plane`, `electron_chance`, `bang_chance` |
| `Jan01/ShrinkingPair/HowOften.lean` | `passes_iff`, `passes_count`, `across_sum`, `made_eq`, `how_often`, `none_at_all`, `no_mass`, `edge_exponent`, `free_not_often` |
| `Jan01/ShrinkingPair/HalfTurn.lean`, `ThroatWave.lean`, `Throat.lean` | `arc`, `W1_deriv`; `far_end`, `comes_back`; `throat_exact`, `at_rest_iff`, `throat_wave`, `hole_makes`, `waves_exist`, `border`, `large_hole`, `flat_limit`, `rate_there` |
| `Jan01/ShrinkingPair/FullSea.lean`, `CountsPairs.lean` | `one_sea`, `overlap`, `above_slater`, `none_slater`, `lifted`, `places_left`, `none_lifted`; `mix_ccr`, `mix_mean`, `forced`, `field_exists`, `extra_is_pairs` |
| `Jan01/ShrinkingPair/OneLaw.lean`, `SpinlessField.lean` | `one_law`, `half_is_full`, `hawking_number`, `hole_why`, `hole_law`, `hole_number`, `hole_closed`, `electron_after`, `electron_number`, `spinless_after`, `spinless_number`; `no_spin`, `starts`, `without_spin` |
| `Jan01/ShrinkingPair/DiracRest.lean`, `SpinWave.lean`, `ElectronHole.lean`, `HoleCount.lean` | `spin_still`, `dirac_still`, `dirac_rest_iff`; `falls_far`, `comes_back_less`, `spin_law`, `spin_number`; `spun_up`, `spun_down`, `hole_dirac`, `hole_makes_electrons`, `forced`, `field_exists`, `electrons_from_nothing`, `flat_limit`; `all_ways`, `same_rate` |
| `Dec26/DiracTwistor/DiracCurved.lean` | `dirac`, `gamma_parallel`, `spinOmega_koszul` |
| `Jan01/Pauli/Stable.lean` | `electron_is_anti` |
| `Nov08/ThetaOrbits.lean`, `Theorems/Thm_RH_RiemannRochAttack_arakelov_rr.lean` | `hasSum_lattice`, `h0_scale`; `arakelov_rr` |
| `Dec24/GravityLaw/Bogoliubov/Spectral.lean`, `Dec23/ChemicalPotential/ChargedGas.lean` | `gammaSq_eq`; `pair_summable_iff` |

The joins: 844, 944, 982, 989, 1004, 1013 and 1017 in `dag/plans/2026-12-23_missing_joins.md`.

## References

- J. Schwinger, On gauge invariance and vacuum polarization, *Phys. Rev.* 82 (1951) 664.
- A. I. Nikishov, Pair production by a constant external field, *Zh. Eksp. Teor. Fiz.* 57 (1969) 1210; *Sov. Phys. JETP* 30 (1970) 660.
- T. D. Cohen, D. A. McGady, The Schwinger mechanism revisited, *Phys. Rev. D* 78 (2008) 036008, [arXiv:0807.1117](https://arxiv.org/abs/0807.1117).
- C.-M. Chen, S. P. Kim, I-C. Lin, J.-R. Sun, M.-F. Wu, Spontaneous pair production in Reissner–Nordström black holes (2012), [arXiv:1202.3224](https://arxiv.org/abs/1202.3224): its `|β|²/|α|²` is `N/(1 + N)` here.
- C.-M. Chen, J.-R. Sun, Spinor particle creation in near extremal Reissner–Nordström black holes (2014), [arXiv:1412.6876](https://arxiv.org/abs/1412.6876).
- C.-M. Chen, J.-R. Sun, F.-Y. Tang, Pair production in near extremal charged black holes (2015), [arXiv:1510.00141](https://arxiv.org/abs/1510.00141), with spin.
- A. Castro, J. M. Lapan, A. Maloney, M. J. Rodriguez, Black hole scattering from monodromy, *Class. Quantum Grav.* 30 (2013) 165005, [arXiv:1304.3781](https://arxiv.org/abs/1304.3781).
- S. P. Kim, Geometric origin of pair production by electric field in de Sitter space (2014), [arXiv:1404.3787](https://arxiv.org/abs/1404.3787).
- N. B. Narozhny, A. I. Nikishov, The simplest processes in the pair creating electric field, *Yad. Fiz.* 11 (1970) 1072; *Sov. J. Nucl. Phys.* 11 (1970) 596.
- C. Zener, Non-adiabatic crossing of energy levels, *Proc. R. Soc. A* 137 (1932) 696.
- L. T. A. Ho, L. F. Chibotaru, A simple derivation of the Landau–Zener formula, *Phys. Chem. Chem. Phys.* 16 (2014) 6942, [doi:10.1039/C4CP00262H](https://pubs.rsc.org/en/content/articlelanding/2014/cp/c4cp00262h).
- C. Sun, Derivation of the Landau–Zener formula via functional equations, [arXiv:2504.02576](https://arxiv.org/abs/2504.02576).
- L. Boyle, K. Finn, N. Turok, The Big Bang, CPT, and neutrino dark matter, *Ann. Phys.* 438 (2022) 168767, [arXiv:1803.08930](https://arxiv.org/abs/1803.08930), eq. (125) and appendix A.
