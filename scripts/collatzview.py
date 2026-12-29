#!/usr/bin/env python3
"""scripts/collatzview.py — write dag/viewer/collatz.html: what the tree proves about the Collatz map, and what it does not.

Tom 2026-12-28: "All four, BSD first". The statement and its two halves; the loop that every pattern of steps has; the bounds on a cycle; the numbers that
fall; and what is missing, which is the conjecture. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the
repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
CO = W + 'Dec27/Collatz/'
CITED = [('Dec27/Collatz/Conjecture', ['collatz_iff']), ('Dec27/Collatz/CycleDivide', ['pat_loop']), ('Dec27/Collatz/CycleLens', ['pattern_cycle_iff', 'whole_loop_is_cycle']), ('Dec27/Collatz/LoopDen', ['cycle_iff_den_one']),
         ('Dec27/Collatz/CycleGap', ['three_pow_lt_two_pow', 'cycle_gap']), ('Dec27/Collatz/CycleRuns', ['cycle_runs']), ('Dec27/Collatz/CycleCircuit', ['circuit_run_le']), ('Dec27/Collatz/CycleTwoRuns', ['tworun_bound']),
         ('Dec27/Collatz/CycleTwoLogs', ['cycle_least_twoLogs']), ('Dec27/Collatz/CycleAbc', ['cycle_least_le_abc']), ('Dec27/Collatz/CycleGapPrimes', ['gersonides', 'nontrivial_cycle_prime']),
         ('Dec27/Collatz/CycleProduct', ['trivial_repeat_runs']), ('Dec27/Collatz/Words', ['terras', 'sum_pow_odd', 'collatz_iff_drops', 'least_not_drops', 'density_not_drops']),
         ('Dec27/Collatz/LoopPoint', ['drops_iff_loop', 'collatz_iff_loop']), ('Dec27/Collatz/Holonomy', ['holo_trace_eq_of_count']), ('Dec27/Collatz/EigenLattice', ['cycle_iff_balanced']),
         ('Dec27/Collatz/CycleBrandt', ['brandt_cycle_class_unconditional']), ('Dec27/Collatz/OneRunSteiner', ['no_leading_ones', 'steiner', 'one_run_no_cycle']),
         ('Dec27/Collatz/TwoRunSimons', ['tworun_simons', 'two_run_no_cycle', 'le_two_runs_trivial']),
         ('Dec28/CollatzTable/CollatzTable', ['convergent_era', 'cycle_convergent']), ('Dec28/CollatzTable/TwoThreeFive', ['herschfeld_five', 'gap_five_no_cycle', 'nontrivial_cycle_gap_ge_seven']),
         ('Dec27/Collatz/LoopBench', ['same_count_test']),
         ('Dec29/CollatzKnot/CollatzKnot', ['cycle_eras', 'collatz_cycle_link', 'cycle_link_floor', 'no_link_criterion', 'every_word_is_a_pattern', 'test_words']),
         ('Dec29/CollatzKnot/Length', ['loopDen_rotate', 'pair_loop', 'no_trace_dedekind_criterion']),
         ('Dec29/CollatzKnot/Minkowski', ['minkowskiEq_mink', 'mink_bkl', 'one_family_mink']),
         ('Dec29/CollatzWindow/Window', ['K_le_two_m', 'knot_zero_iff', 'least_bracket', 'window_nonempty', 'least_lower_bound']),
         ('Dec29/CollatzWindow/Twist', ['twist_nontrivial_of_negative_charge', 'twist_trivial_charge_zero', 'noNontrivialCycle_iff_chargedTwist']),
         ('Dec29/CollatzWindow/Thermal', ['second_law_least', 'charge_lower', 'reversal_uncertainty']),
         ('Dec29/CollatzWindow/Interference', ['five_pow_dvd_gap_charge', 'five_interference', 'witness_thirteen']),
         ('Dec29/CollatzWindow/Escape', ['verified', 'escape_winds', 'cycle_below_critical', 'small_cycles']),
         ('Dec29/CollatzWindow/Million', ['verified_million', 'cycles_million', 'cycle_long', 'escape_winds_million']),
         ('Dec29/CollatzWindow/TwoThree', ['loop_two_three', 'ends_of_word', 'both_readings', 'cycle_iff_readings']),
         ('Dec29/CollatzWindow/Boosts', ['oddLorentz_sky', 'step_commutator', 'patGap_swap', 'arrow_of_time', 'cycle_levels', 'escape_deficit']),
         ('Dec29/CollatzWindow/ApexSwap', ['apex_swap', 'parity_zero_two', 'parity_sends_minus_five']),
         ('Dec29/CollatzWindow/Crossing', ['future_integral_words', 'crossing_needs_length', 'no_swap_eleven']),
         ('Dec29/CollatzWindow/GapPhases', ['patGap_phase', 'cycle_iff_phases', 'phaseSum_classes', 'nullTurn_phase'])]

BODY = r'''
<style>#word{display:flex;gap:6px;flex-wrap:wrap;margin:8px 0} #word button{width:34px;height:34px;border-radius:8px;border:1px solid var(--line);background:var(--panel);color:var(--ink);font:600 13px var(--sans);cursor:pointer} #word button.o{background:var(--s2);border-color:var(--s2);color:#fff} #word button.e{background:var(--s1);border-color:var(--s1);color:#fff}</style>
<section>
  <h2>A small rule</h2>
  <p class="lede">Take a whole number. If it is even, halve it. If it is odd, multiply by 3, add 1, and halve the result. Repeat. Every number anyone has tried ends up at 1. That it always happens is the Collatz conjecture, and nobody knows how to prove it.</p>
  <p class="not"><b>It is not proved here.</b> The conjecture has two halves, and both are open. The tree has theorems about each, and this page says how far they go.</p>
</section>

<section id="stat-s">
  <h2>The statement and its two halves</h2>
  <div class="two"><div class="card"><pre class="lean">__T__</pre><pre class="lean">__CONJ__</pre><pre class="lean">__CYC__</pre><pre class="lean">__DIV__</pre></div>
    <div class="card"><dl class="f"><dt>T</dt><dd>one step. The odd step includes the halving that always follows</dd><dt>CollatzConjecture</dt><dd>every positive number reaches 1</dd><dt>NoNontrivialCycle</dt><dd>the only loop is 1 → 2 → 1</dd><dt>NoDivergence</dt><dd>no number runs off to infinity</dd></dl>
      <p class="note" style="margin:12px 0 0">The conjecture is exactly the two halves together ({{collatz_iff}}). A path that stays bounded has to repeat a value, and then it is on a loop.</p></div></div>
  <div class="controls"><label for="n0">start</label> <input id="n0" type="number" min="1" max="1000000000" value="27"> <button class="btn" type="button" data-n="7">7</button><button class="btn" type="button" data-n="27">27</button><button class="btn" type="button" data-n="97">97</button><button class="btn" type="button" data-n="703">703</button><button class="btn" type="button" data-n="837799">837,799</button></div>
  <div class="two"><div class="chart"><h4>The path, on a logarithmic scale</h4><div class="cap">Dashed: the same steps without the +1s, which only ever multiply by 3/2 or 1/2</div><div id="path"></div></div><div class="card" id="pathf"></div></div>
</section>

<section id="loop-s">
  <h2>Every pattern of steps has a loop</h2>
  <p class="lede">Forget the number and write down any pattern of odd and even steps. Apply the two rules in that order to a fraction, whether or not it is odd or even. With K steps, m of them odd, there is one fraction that comes back to where it started ({{pat_loop}}): S divided by 2<sup>K</sup> − 3<sup>m</sup>, where S is what the +1s add up to along the way.</p>
  <p class="lede">So a loop of whole numbers is a question of division. A pattern carries one exactly when 2<sup>K</sup> − 3<sup>m</sup> divides S ({{pattern_cycle_iff}}, {{cycle_iff_den_one}}), and then the parities come out right by themselves ({{whole_loop_is_cycle}}). Build a pattern:</p>
  <div class="controls"><button class="btn" id="add" type="button">longer</button><button class="btn" id="cut" type="button">shorter</button> <button class="btn" type="button" data-w="10">1 → 2 → 1</button><button class="btn" type="button" data-w="100">a loop at 1/5</button><button class="btn" type="button" data-w="110">a negative one</button><button class="btn" type="button" data-w="11110111000">another</button></div>
  <div id="word" aria-label="the pattern; click a step to change it"></div>
  <div class="card" id="wordf"></div>
  <p class="lede" id="search" style="margin-top:12px"></p>
</section>

<section id="cyc-s">
  <h2>What is known about a second loop</h2>
  <p class="lede">On a loop the multiplications by 3 and the divisions by 2 have to cancel almost exactly, because the +1s add only a little. So 3<sup>m</sup> is just below 2<sup>K</sup> ({{three_pow_lt_two_pow}}), and the closer they are, the larger the numbers on the loop can be. The smallest one, n, satisfies (3n + 1)(2<sup>K</sup> − 3<sup>m</sup>) ≤ m 2<sup>K</sup>
  ({{cycle_gap}}). The table lists the closest approaches of 2<sup>K</sup> to 3<sup>m</sup> from above and the largest n that each one allows.</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="app"></table></div>
  <p class="lede" id="appt" style="margin-top:12px"></p>
  <p class="lede">The other direction is harder: how close can a power of 2 and a power of 3 come? The tree proves a bound of Baker's type for this pair from scratch, and from it bounds on loops. Count a loop by its runs, blocks of odd steps followed by even ones.</p>
  <ul class="open">
    <li>With one run, there are at most 1.7 · 10¹³ odd steps ({{circuit_run_le}}). With two runs there are at most 1.1 · 10¹⁴ steps ({{tworun_bound}}).</li>
    <li>With r runs there are fewer than (8 · 10¹³ · 3<sup>r</sup> (r + 1))² steps ({{cycle_runs}}). So for each r there are finitely many loops. The bound grows with r, and it has to: 1 → 2 → 1 walked t times is a loop with t runs ({{trivial_repeat_runs}}).</li>
    <li>Whatever the number of runs, the smallest element is bounded in terms of K ({{cycle_least_twoLogs}}), and, for every δ &gt; 0, in terms of 2<sup>δK</sup> by OpenAI's abc ({{cycle_least_le_abc}}).</li>
    <li>2<sup>K</sup> − 3<sup>m</sup> = 1 only for 4 − 3 and 2 − 1, by Levi ben Gershon in 1343 ({{gersonides}}). So every loop other than 1 → 2 → 1 has a prime p ≥ 5 dividing its gap, and at that prime a certain sum over the odd steps must vanish ({{nontrivial_cycle_prime}}).</li>
    <li>2<sup>K</sup> − 3<sup>m</sup> = 5 only for 8 − 3 and 32 − 27, by Herschfeld in 1936 ({{herschfeld_five}}), and no pattern with those counts closes ({{gap_five_no_cycle}}). So every loop other than 1 → 2 → 1 has a gap of at least 7, and 1 → 2 → 1 walked twice has exactly 7 ({{nontrivial_cycle_gap_ge_seven}}).</li>
    <li>If the smallest element is at least 2m², K/m is a convergent of log₂ 3 ({{cycle_convergent}}). Those convergents are the eras of the <a href="hartnoll.html#two-s">billiard at the singularity</a>, started at log₂ 3 ({{convergent_era}}).</li>
  </ul>
  <p class="lede"><b>One run and two runs are settled.</b> A loop of one run of k odd steps needs the binary expansion of 3<sup>k</sup> to begin with k ones. The bound above leaves k ≤ 1.7 · 10¹³, and Steiner's
  argument of 1977 closes that range: from log 2 and log(3/2) to 36 digits and the 29 convergents of log 3/log 2, each checked in the kernel, 3<sup>k</sup> never begins with k ones for
  2 ≤ k ≤ 1.7 · 10¹³ ({{no_leading_ones}}). So the only loop with one run is 1 → 2 → 1 ({{steiner}}, {{one_run_no_cycle}}). Simons's argument settles two runs the same way: the two run equations give the
  cube bound (2<sup>K</sup> − 3<sup>m</sup>)³ 2<sup>m</sup> &lt; 8 · 2<sup>3K</sup>, the convergents up to q₂₉ = 431166034846567 pass the two-run bound 1.1 · 10¹⁴, and the kernel checks every split below m = 22. A loop
  with two runs is 1 → 2 → 1 walked twice ({{tworun_simons}}, {{two_run_no_cycle}}), so a loop with at most two runs is the trivial one ({{le_two_runs_trivial}}). Three or more runs are open, and no
  count of the steps decides them: two patterns
  with the same counts, the same traces of every power of the holonomy and the same characteristic polynomial differ, one carrying a whole-number loop and the other not ({{same_count_test}}).</p>
</section>

<section id="fall-s">
  <h2>Almost every number falls</h2>
  <p class="lede">The conjecture says that every number from 2 on drops below itself at some point ({{collatz_iff_drops}}). The first k steps, odd or even, depend only on the remainder of n modulo 2<sup>k</sup>, and every pattern of k steps belongs to exactly one remainder ({{terras}}). So a random number takes odd and even steps like coin tosses. The factor 3<sup>m</sup>/2<sup>k</sup>
  shrinks on average, since √3/2 is less than 1. The share of numbers that never drop is zero ({{density_not_drops}}).</p>
  <div class="two"><div class="chart"><h4>Share of remainders modulo 2ᵏ that have not yet had to drop</h4><div class="cap">Counted here, pattern by pattern</div><div id="surv"></div></div><div class="card" id="survf"></div></div>
  <p class="lede">Zero share does not mean none. The smallest element of a second loop, or of a path that escapes, is a number that never drops ({{least_not_drops}}). In terms of the last section: n drops at step k exactly when the first k steps shrink and n is above the loop point of those k steps ({{drops_iff_loop}}). The conjecture is that this happens to every n from 2 on
  ({{collatz_iff_loop}}).</p>
</section>

<section id="lang-s">
  <h2>The same loop in the project's own terms</h2>
  <p class="lede">The step matrices for odd and even multiply up to one matrix with 3<sup>m</sup> and 2<sup>K</sup> on the diagonal and S in the corner. Traces, and everything built from them, see only the diagonal, so they cannot tell two patterns with the same counts apart ({{holo_trace_eq_of_count}}). The whole difficulty is in the corner. In the language of the
  <a href="shtuka.html">shtuka page</a>, the pattern gives a change of ℤ² at the primes where the division fails, and it carries a loop exactly when that change is balanced ({{cycle_iff_balanced}}).</p>
  <p class="lede">Each pattern is also a closed path of the billiard on the <a href="hartnoll.html">Hartnoll page</a>. An odd step is one shear of the lattice and an even step the other, so a run of odd steps followed by a run of even ones is one pair of eras. Every closed path of the billiard comes from exactly one pattern in this way ({{every_word_is_a_pattern}}), and a loop, read from its smallest number, is the path whose eras are its runs ({{cycle_eras}}). By Ghys's theorem the path is a knot that winds round the trefoil 2m − K times, the odd steps less the even ones ({{collatz_cycle_link}}); for a loop whose smallest number is not small that is the whole part of m(2 − log₂3) ({{cycle_link_floor}}), and 1 → 2 → 1 winds 0 times. No cycle winds a negative number of times: each odd number x on a loop multiplies the heat by 1 + 1/(3x), at most 4/3, so a loop has at most twice as many steps as odd steps ({{K_le_two_m}}), and only 1 → 2 → 1 has exactly twice ({{knot_zero_iff}}). The winding is a count again, so it cannot tell a loop from a non-loop: odd, even, odd, even and even, odd, odd, even both wind 0 times, and only the first closes ({{no_link_criterion}}). The path itself does tell them apart. Their billiard matrices have traces 7 and 6 ({{test_words}}), so the order of the steps is in the length of the path, not in its knot.</p>
  <p class="lede">How the loop of fractions turns about the cusp, its order D/gcd(D, S), is the same from every starting point of the pattern ({{loopDen_rotate}}), so it belongs to the closed path. The path's length and its Dedekind sum do not decide it. Reading 101001000 backwards gives 000100101, and on the billiard that is the same path run backwards: the same length, the same Dedekind sum, the same knot, and turn orders 485 and 97 ({{pair_loop}}, {{no_trace_dedekind_criterion}}). What carries the corner S is Minkowski's question-mark function, defined in the Lean from the continued fraction: its digits, read as a binary number. On the billiard each Kasner epoch writes a 1 and each change of era flips the digits that follow ({{mink_bkl}}). It turns the billiard's two shears into the steps x ↦ (x + 1)/2 and x ↦ x/2, the Collatz steps with 3 replaced by 1 ({{minkowskiEq_mink}}), so the path's fixed point goes to a binary fraction, and the Collatz loop point is the same expression with the 3 put back ({{one_family_mink}}).</p>
  <p class="lede">The files also read K log 2 − m log 3 as a phase on supersingular graphs ({{brandt_cycle_class_unconditional}}) and as the heat of a black hole's quadratic. These statements see a loop only through K and m. They restate the gap between 2<sup>K</sup> and 3<sup>m</sup>, and they do not bound it.</p>
  <p class="lede">A pattern can be read at the prime 2 and at the prime 3. Read at 2 it gives the one starting number below 2<sup>K</sup> that follows it, as Terras found; read at 3 it gives where that number is after K steps, up to a multiple of 3<sup>m</sup>. The numbers that follow a pattern form one class mod 2<sup>K</sup>, and where they land forms one class mod 3<sup>m</sup>, matched in order ({{ends_of_word}}). For a number n, from the first K with 2n ≤ 2<sup>K</sup> on, its own pattern read at 2 is n and read at 3 is exactly where n is now ({{both_readings}}). So a whole number is a pattern whose reading at 2 has stopped changing, and its path is the same pattern read at 3. A loop is a pattern whose two readings agree ({{cycle_iff_readings}}). The loop point of a number's pattern sits at the start when read at 2 and at the present when read at 3 ({{loop_two_three}}). None of this separates a whole number from a 2-adic one: what is left is decided at the real place and at the primes of 2<sup>K</sup> − 3<sup>m</sup>.</p>
  <p class="lede">In the language of relativity the two steps are Lorentz boosts of Penrose's sky that share one light ray, the point at infinity, which is the cusp: halving is a boost along the axis through 0, and 3x + 1 over 2 is a boost by 3/2 along the axis through −1 ({{oddLorentz_sky}}). Two boosts about different points do not commute; what is left over is a pure shift by 1/4, a null rotation ({{step_commutator}}). The corner S of a pattern is the shift its order has built up: moving one odd step one place later adds exactly 2<sup>j</sup>3<sup>a</sup> ({{patGap_swap}}), and the pattern with every odd step first has the least. A loop is a closed path whose built-up shift comes out whole. The light cone is 2<sup>K</sup> = 3<sup>m</sup>, which no pattern reaches. On the other side of it, among the negative numbers, loops with more odd steps than halvings do close: −5 → −7 → −10 → −5, and the loop through −17 ({{arrow_of_time}}). So a proof that no second loop exists among the positive numbers has to use which side of the light cone they are on. The numbers on a loop behave like energies squared: each odd number x carries the extra rapidity log(1 + 1/(3x)), and these add up to K log 2 − m log 3 ({{cycle_levels}}). A path that escapes, read from its lowest number x, stays within 0.383/x of the critical rate ({{escape_deficit}}).</p>
  <p class="lede">The amplituhedron has its own swap of the two sides: its parity, which flips every other letter of a pattern and turns every sign change into an agreement. It sends the pattern of the loop at −1 (every step odd, no changes) to the pattern of 1 → 2 → 1 (odd and even alternating, a change at every step) and back, and 0 to 2 ({{apex_swap}}, {{parity_zero_two}}): the two ends of the picture are one pattern seen in two parities. It does not carry the other loops across: the loop at −5 goes to a pattern whose loop point is 89/37, which no whole number follows ({{parity_sends_minus_five}}). No swap can do better without producing a second loop: among the positive numbers, up to 2965 odd steps, the only patterns that close on whole numbers are those of 0, 1 and 2 ({{future_integral_words}}), so a swap that carried −5 or −17 across to anything else would land on a loop of at least 2966 odd steps ({{crossing_needs_length}}). At length 11 the negative side has twelve closing patterns and the positive side one ({{no_swap_eleven}}).</p>
  <p class="lede">At each prime p dividing 2<sup>K</sup> − 3<sup>m</sup>, whether the loop closes is a question of interference. Each odd step at place i, after m<sub>i</sub> earlier odd steps, contributes the phase 2<sup>i</sup>/3<sup>m<sub>i</sub></sup>, a root of unity mod p, and S is divisible by p exactly when these phases cancel ({{patGap_phase}}). A loop closes exactly when they cancel at every prime power of 2<sup>K</sup> − 3<sup>m</sup> at once ({{cycle_iff_phases}}). At 5 the phases are the four quarter turns ({{phaseSum_classes}}). The shift that the order of the steps builds up, read mod p, is the phase sum minus that of the sorted pattern ({{nullTurn_phase}}). Measured over random patterns, about one in p<sup>e</sup> cancels at each prime power p<sup>e</sup> of the gap.</p>
</section>

<section id="win-s">
  <h2>The window</h2>
  <p class="lede">Every number on a loop is at least about 1/Λ, where Λ = K log 2 − m log 3, and the smallest is at most about m/(3Λ) ({{least_bracket}}). These two bounds never contradict each other for any K and m ({{window_nonempty}}), so sizes alone cannot rule a loop out. When K/m is a convergent of log₂ 3 the window gives more: the smallest number is at least about the next denominator of the continued fraction of log₂ 3, one era further along the billiard's history ({{least_lower_bound}}). What none of the size bounds reaches is a loop made of many short runs.</p>
  <p class="lede">Read as thermodynamics: going round a loop from its smallest number, the excess of halvings over odd steps keeps falling at least as fast as the hottest point allows ({{second_law_least}}), so a loop whose smallest number is at least 3 has at least about 0.26 m more odd steps than halvings in its knot count ({{charge_lower}}). A pattern and the same pattern read backwards obey an uncertainty relation: their two corners cannot both be small, and 1 → 2 → 1 is exactly on the edge ({{reversal_uncertainty}}). None of these rules a loop out: each is a statement about sizes.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The charged twist.</b> The first half is now exactly one statement: every pattern whose billiard path links the trefoil at least once has a nontrivial turn about the cusp, that is, does not close ({{noNontrivialCycle_iff_chargedTwist}}). The patterns that link it zero times or fewer are done: below zero none closes ({{twist_nontrivial_of_negative_charge}}), and at zero only 1 → 2 → 1 does ({{twist_trivial_charge_zero}}). One and two runs are done for every charge. At the prime 5 the charge decides how far the gap reaches into the tower of powers of 5 ({{five_pow_dvd_gap_charge}}), and the test there is a sum of fourth roots of unity ({{five_interference}}). About one charged pattern in five passes it, and charged three-run patterns pass at 5 and fail at another prime of the gap ({{witness_thirteen}}), so no single prime decides.</li>
    <li><b>A bound on loops that does not depend on the number of runs.</b> With one, together with a large finite search, the first half would follow.</li>
    <li><b>Anything about escape.</b> On the second half the tree has what holds for almost every number, and one pointwise fact: a path that never reaches 1, read from its lowest number, winds round the cusp of the billiard at least 0.2618591 times per step at every step ({{escape_winds_million}}), within 4·10⁻⁷ of the critical rate 2/log₂3 − 1 = 0.2618595 that no loop reaches ({{cycle_below_critical}}). Nothing excludes a single path that holds that rate forever. Terence Tao's theorem of 2019, that almost all paths come down almost as far as one likes, is much stronger than what is here, and it is not in the tree.</li>
    <li><b>The finite checks.</b> Computers have verified the conjecture for every number up to more than 10²⁰. In the Lean, the kernel checks every number up to a million ({{verified_million}}): it follows each path only until it first drops below its start, and induction does the rest. With the edge bound, checked once for each number of odd steps, that rules out every loop with at most 2965 odd steps, however many runs it has ({{cycles_million}}), so a second loop would have at least 2966 odd steps and 4701 steps in all ({{cycle_long}}). The bound climbs by the continued fraction of log₂ 3: the first number of odd steps the check cannot reach is one where m log₂ 3 falls just short of a whole number (2966 log₂ 3 = 4700.9988).</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Collatz page (scripts/collatzview.py)
const num = x => x.toLocaleString('en-US'), gc = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; }, frac = (n, d) => { if (d < 0n){ n = -n; d = -d; } const g = gc(n, d) || 1n; n /= g; d /= g; return d === 1n ? String(n).replace('-', '−') : String(n).replace('-', '−') + '/' + d; }, lg = b => { const s = b.toString(2); return s.length - 1 + Math.log2(parseInt(s.slice(0, 50), 2) / 2 ** Math.min(49, s.length - 1)); };
function drawPath(){ const n = BigInt(Math.max(1, Math.min(1e9, Math.round(+$('n0').value) || 1))); let x = n, m = 0, k = 0, S = 0n, top = n, drop = null; const P = [[0, lg(n), `start: ${n}`]], Q = [[0, lg(n)]]; while (x !== 1n && k < 5000){ const odd = x & 1n; S = odd ? 3n * S + (1n << BigInt(k)) : S; x = odd ? (3n * x + 1n) / 2n : x / 2n; if (odd) m++; k++; if (x > top) top = x; P.push([k, lg(x), `step ${k}: ${x}`]); Q.push([k, lg(n) + m * Math.log2(3) - k]); if (!drop && x < n) drop = {k, m, S, x}; }
  const lo = Math.min(...Q.map(q => q[1]), 0), hi = Math.max(...P.map(p => p[1])) + .6; plot($('path'), {aria: 'the Collatz path', x: {min: 0, max: Math.max(4, k), label: 'step'}, y: {min: Math.max(-6, Math.floor(lo)), max: hi, label: 'value', fmt: v => v < 0 ? '' : v > 20 ? '2^' + v : num(2 ** v), ticks: Array.from({length: Math.ceil(hi / 4) + 1}, (_, i) => 4 * i).filter(v => v <= hi)}, series: [{pts: Q, line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: P, line: true, r: k < 140 ? 2.4 : 0, color: 'var(--s1)'}]});
  $('pathf').dataset.r = [k, m, top].join(); $('pathf').innerHTML = `<div class="kv"><span>steps to 1</span><b>${k}, of which ${m} odd</b><span>highest value</span><b>${num(top)}</b>${drop ? `<span>first below ${n}</span><b>at step ${drop.k}, value ${drop.x}</b><span>up to there</span><b>${drop.m} odd steps: 3^${drop.m} is less than 2^${drop.k}</b><span>loop point of those steps</span><b>${frac(drop.S, 2n ** BigInt(drop.k) - 3n ** BigInt(drop.m)).length > 40 ? '≈ ' + (Number(drop.S * 1000000n / (2n ** BigInt(drop.k) - 3n ** BigInt(drop.m))) / 1e6) : frac(drop.S, 2n ** BigInt(drop.k) - 3n ** BigInt(drop.m))}, below ${n}</b>` : ''}</div>`; }
$('n0').addEventListener('input', drawPath); document.querySelectorAll('[data-n]').forEach(b => b.addEventListener('click', () => { $('n0').value = b.dataset.n; drawPath(); }));

// a pattern: S by patGap, the loop point S/(2^K − 3^m), and the loop by patStep
let WD = '100'; function loop(w){ let S = 0n, m = 0; for (let k = 0; k < w.length; k++) if (w[k] === '1'){ S = 3n * S + (1n << BigInt(k)); m++; } const G = 2n ** BigInt(w.length) - 3n ** BigInt(m), L = []; let n = S, d = G; for (let k = 0; k < w.length; k++){ L.push([n, d]); if (w[k] === '1'){ n = 3n * n + d; } d *= 2n; const g = gc(n, d) || 1n; n /= g; d /= g; } return {S, m, G, L, back: n * G === S * d}; }
function drawWord(){ $('word').innerHTML = [...WD].map((c, i) => `<button type="button" data-i="${i}" class="${c === '1' ? 'o' : 'e'}" title="step ${i + 1}: ${c === '1' ? 'odd' : 'even'}">${c === '1' ? 'odd' : 'ev'}</button>`).join(''); $('word').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { const i = +b.dataset.i; WD = WD.slice(0, i) + (WD[i] === '1' ? '0' : '1') + WD.slice(i + 1); drawWord(); }));
  const {S, m, G, L, back} = loop(WD), K = WD.length, whole = S % G === 0n, g = gc(S, G), den = (G < 0n ? -G : G) / g, pr = []; { let d = den; for (let p = 2n; p * p <= d; p++) if (d % p === 0n){ pr.push(p); while (d % p === 0n) d /= p; } if (d > 1n) pr.push(d); } $('wordf').dataset.b = back + ',' + whole;
  $('wordf').innerHTML = `<div class="kv"><span>steps</span><b>K = ${K}, of which m = ${m} odd</b><span>gap</span><b>2^${K} − 3^${m} = ${String(G).replace('-', '−')}</b><span>what the +1s add up to</span><b>S = ${S}</b><span>loop point</span><b>${frac(S, G)}</b><span>the loop</span><b>${L.map(([n, d]) => frac(n, d)).join(' → ')} → ${frac(S, G)}</b><span>whole numbers?</span><b>${whole ? (G < 0n ? 'yes, below zero, where the conjecture says nothing' : m === 0 ? 'yes, the number 0' : 'yes') : `no: the division fails at ${pr.join(', ')}`}</b></div>`; }
$('add').addEventListener('click', () => { if (WD.length < 16){ WD += '0'; drawWord(); } }); $('cut').addEventListener('click', () => { if (WD.length > 1){ WD = WD.slice(0, -1); drawWord(); } }); document.querySelectorAll('[data-w]').forEach(b => b.addEventListener('click', () => { WD = b.dataset.w; drawWord(); }));
{ let tot = 0, hit = 0; const seen = new Map(), step = x => x % 2 === 0 ? x / 2 : (3 * x + 1) / 2; for (let K = 1; K <= 14; K++) for (let w = 0; w < 1 << K; w++){ let S = 0, m = 0; for (let k = 0; k < K; k++) if (w >> k & 1){ S = 3 * S + 2 ** k; m++; } const G = 2 ** K - 3 ** m; tot++; if (S % G === 0){ hit++; let x = S / G || 0; const o = [x]; for (let y = step(x); y !== x; y = step(y)) o.push(y); const r = Math.min(...o.map(Math.abs)); if (!seen.has(r + (x < 0 ? '-' : '+'))) seen.set(r + (x < 0 ? '-' : '+'), o); } }
  const show = [...seen.values()].sort((a, b) => Math.abs(a[0]) - Math.abs(b[0])).map(o => { const i = o.findIndex(v => Math.abs(v) === Math.min(...o.map(Math.abs))), q = o.slice(i).concat(o.slice(0, i)); return q.length > 4 ? `the one through −17, with ${q.length} steps` : q.map(v => String(v).replace('-', '−')).join(' → '); }); $('search').dataset.s = [tot, hit, seen.size].join(); $('search').innerHTML = `The page has tried all ${num(tot)} patterns of up to 14 steps. ${num(hit)} have a whole loop point, and they all walk round one of ${seen.size} loops: ${show.join('; ')}. Only one of these is positive. The negative ones show that a proof has to use more than the shape of the rule.`; }

// closest approaches of K/m to log₂3 from above: the largest n allowed by cycle_gap is a function of K/m alone, so the one-sided best fractions give it.
// logarithms as integers over 10^70: log 2 = 2 artanh(1/3), log 3 = 2 artanh(1/2)
{ const D = 10n ** 70n, at = q => { let t = D / q, s = 0n; for (let k = 1n; t > 0n; k += 2n){ s += t / k; t /= q * q; } return 2n * s; }, L2 = at(3n), L3 = at(2n), big = (K, m) => K * L2 - m * L3; let lo = [1n, 1n], hi = [2n, 1n]; const R = [hi]; while (R.length < 400 && R[R.length - 1][0] < 10n ** 13n){ const c = [lo[0] + hi[0], lo[1] + hi[1]]; if (big(...c) > 0n){ hi = c; R.push(c); } else lo = c; }
  // largest n: (3n + 1)(1 − e^{−δ}) ≤ m
  const lim = ([K, m]) => { const d = Number(big(K, m) * 10n ** 40n / D) / 1e40, f = -Math.expm1(-d); return (Number(m) / f - 1) / 3; }, rows = R.map(r => [r, lim(r)]), last = [2n, 8n, 65n, 485n, 24727n, 125743n], pick = rows.filter(([r], i) => i === rows.length - 1 || last.includes(r[0]) || rows[i + 1][0][0] - r[0] > r[0] / 1n && r[0] > 100000n), big20 = rows.find(r => r[1] > 1e20); if (!pick.includes(big20)) pick.push(big20); pick.sort((a, b) => a[0][0] < b[0][0] ? -1 : 1); const f = x => x < 1e7 ? num(Math.floor(x + 1e-9)) : x.toExponential(2).replace(/e\+(\d+)/, (_, e) => ' · 10' + [...e].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join(''));
  $('app').innerHTML = '<tr><th>steps K</th><th>odd steps m</th><th>2<sup>K</sup>/3<sup>m</sup> − 1</th><th>largest possible smallest element</th></tr>' + pick.filter(r => r[0][0] <= big20[0][0]).map(([[K, m], n]) => `<tr><td>${num(K)}</td><td>${num(m)}</td><td>${Math.expm1(Number(big(K, m) * 10n ** 40n / D) / 1e40).toPrecision(3)}</td><td>${f(n)}</td></tr>`).join(''); $('app').dataset.k = String(big20[0][0]) + ',' + rows[0][1];
  $('appt').innerHTML = `Computers have checked every starting number up to more than 10²⁰, so a second loop would lie entirely above that. By the inequality it would need at least ${num(big20[0][0])} steps. (The inequality is a theorem. The check up to 10²⁰ is not in Lean.)`; }

// residues mod 2^k none of whose prefixes contracts: words with 3^{m_j} > 2^j for every j ≤ k, counted by the number of odd steps
{ const L = Math.log2(3), KM = 300; let c = new Map([[0, 1]]); const pts = [[0, 1]], sh = [1]; for (let k = 1; k <= KM; k++){ const d = new Map(); c.forEach((v, m) => { [m, m + 1].forEach(q => { if (q * L > k) d.set(q, (d.get(q) || 0) + v / 2); }); }); c = d; let s = 0; c.forEach(v => { s += v; }); sh.push(s); pts.push([k, s, `k = ${k}: ${s.toPrecision(3)}`]); } const rho = (1 + Math.sqrt(3)) / (2 * Math.SQRT2), bnd = Array.from({length: 61}, (_, i) => [5 * i, rho ** (5 * i)]);
  plot($('surv'), {aria: 'share of residues that have not dropped', x: {min: 0, max: KM, label: 'k'}, y: {min: 1e-8, max: 1, log: true, label: 'share', fmt: v => v === 1 ? '1' : '10⁻' + '⁰¹²³⁴⁵⁶⁷⁸⁹'[Math.round(-Math.log10(v))]}, series: [{pts: bnd, line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts, line: true, r: 0, color: 'var(--s1)'}]});
  let ok = true; for (let k = 1; k <= 12; k++){ const s = new Set(); for (let r = 0; r < 1 << k; r++){ let x = r, w = 0; for (let j = 0; j < k; j++){ if (x % 2){ w |= 1 << j; x = (3 * x + 1) / 2; } else x /= 2; } s.add(w); } if (s.size !== 1 << k) ok = false; }
  $('survf').dataset.ok = ok; $('survf').innerHTML = `<table class="n"><tr><th>k</th><th>remainders modulo 2ᵏ</th><th>share not yet dropped</th></tr>${[4, 8, 16, 32, 64, 128, 256].map(k => `<tr><td>${k}</td><td>${k <= 32 ? num(2 ** k) : '2^' + k}</td><td>${sh[k] > 1e-4 ? (100 * sh[k]).toFixed(sh[k] > .01 ? 2 : 4) + '%' : sh[k].toExponential(1).replace(/e-(\d+)/, (_, e) => ' · 10⁻' + [...e].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join(''))}</td></tr>`).join('')}</table><p class="note" style="margin:10px 0 0">Dashed: the bound ((1 + √3)/(2√2))ᵏ = 0.966ᵏ, from the sum over all patterns, which factors ({{sum_pow_odd}}). The page has also checked for k up to 12 that the patterns and the remainders match one to one.</p>`; }
drawPath(); drawWord();
'''


def main():
    need(CO + 'CycleGap.lean', 'if n % 2 = 0 then n / 2 else (3 * n + 1) / 2', '(3 * n₀ + 1) * (2 ^ K - 3 ^ (oddSteps n K).card) ≤ (oddSteps n K).card * 2 ^ K')
    need(CO + 'CycleDivide.lean', 'if b then (3 * x + 1) / 2 else x / 2', 'if ε k then 3 * patGap ε k + 2 ^ k else patGap ε k')
    need(CO + 'CycleCircuit.lean', 'k ≤ 17 * 10 ^ 12')
    need(CO + 'CycleTwoRuns.lean', 'k₁ + l₁ + k₂ + l₂ ≤ 11 * 10 ^ 13')
    need(CO + 'CycleRuns.lean', '(8 * 10 ^ 13 * 3 ^ R.length * (R.length + 1)) ^ 2')
    code = {'__T__': N.block(CO + 'CycleGap.lean', 'def T '), '__CONJ__': N.block(CO + 'Conjecture.lean', 'def CollatzConjecture'), '__CYC__': N.block(CO + 'Conjecture.lean', 'def NoNontrivialCycle'), '__DIV__': N.block(CO + 'Conjecture.lean', 'def NoDivergence')}
    N.build('collatz', 'The Collatz map', CITED, BODY, SCRIPT, [('stat-s', 'The statement'), ('loop-s', 'Loops'), ('cyc-s', 'A second loop'), ('fall-s', 'Falling'), ('lang-s', 'Other terms'), ('win-s', 'The window'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
