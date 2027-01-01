#!/usr/bin/env python3
"""scripts/themapview.py — write dag/viewer/themap.html: the map between constantterm/gln's flow on the integers and the tree's lattices, and what it connects.

Tom 2026-12-31: "start on the map between the geometries", "you should write up a page specifically for this and the connections". The words follow docs/record/the-map.md.
The definitions and theorems are read from the Lean files on every run, the axioms from dag/viewer/themap.axioms.out, which `--axioms` rewrites (one Lean process under
scripts/memguard.sh). Every picture is computed in the page. No library, no network. Run from the repo root with /usr/bin/python3."""
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import notepage as N

M = 'Dec31/MeetIntegers/'
CITED = [(M + 'Scaling', ['mem_per', 'closed_away', 'closed_iff']),
         (M + 'Map', ['map_flow', 'map_injective', 'mem_range_map', 'map_unique', 'finite_missed', 'scaling_product', 'map_seat', 'common_seat', 'seat_closed', 'leg_is_one_turn', 'legs_turn', 'balanced_seat']),
         (M + 'Free', ['ringOf_inverted', 'free_iff', 'loop_iff', 'dense_iff', 'line_injective', 'line_to_loop', 'line_seat_to_loop', 'leg_on_line']),
         (M + 'Winding', ['line_equidistributed', 'two_loops', 'all_loops', 'returns_are', 'primeMeasure_eq_returns', 'zeros_from_returns']),
         (M + 'Notes', ['flowLine_mul', 'note_on_line', 'count_eq', 'notes_are_zeros', 'flow_trace']),
         (M + 'OneSpace', ['mem_line_pos', 'note_flow', 'note_lineSum', 'lineSum_poisson', 'lineSum_small', 'note_lineSum_all', 'notes_kill_iff', 'one_space']),
         (M + 'Eigen', ['norm_sq_toH', 'weilForm_definite', 'norm_turn', 'turn_add', 'eigen_single', 'eigen_iff']),
         (M + 'Dense', ['toH_reflect', 'cos_wide', 'pair_mem', 'dense_even', 'not_dense', 'cyclic']),
         (M + 'Translate', ['fr_translate', 'fr_decay', 'toF_translate', 'fr_even', 'toF_window', 'norm_sq_toF_window', 'norm_toF_translate', 'translates_dense']),
         (M + 'GeoSide', ['mult_eq_zeroMult', 'overlap_eq', 'overlap_translate', 'geometric_side', 'geometric_side_explicit']),
         (M + 'Both', ['primeSum_eq_returns', 'zero_side', 'returns_side', 'one_space_both']),
         (M + 'Orbits', ['orbits_and_tones']), (M + 'Legs', ['degree_eq_length', 'primeMeasure_at_prime']), (M + 'Crossing', ['turn_weight', 'meetLen_eq_polar_unconditional']),
         ('Dec31/DistinctWaves/Waves', ['distinct_waves_independent'])]

BODY = N.STORY + r'''
<section id="q-s">
  <h2>The question</h2>
  <div class="story">
  <p>There are two ways here of making the integers into a place. One is a space that <b>flows</b>, built by constantterm/gln: each prime is a loop in it. The other is a <b>shtuka</b>: lattices, changed at one prime at a time. They kept giving the same numbers. Is there a map from one to the other?</p>
  <p>On the loops there is. Their loops go into a flow of number groups, a lattice has a place on every loop, and <b>a leg of the shtuka is one turn</b>.</p>
  </div>
  <p class="note"><b>Proved, no hypothesis:</b> the scaling flow’s closed loops are exactly the primes, with lengths log p; their product is ζ(s); a leg at p is one full turn of the lattice’s place on the loop of p, at every rank 8(k + 1).
  <b>Proved, with constantterm/gln’s loops as the hypothesis:</b> the map from their loops, one to one, keeping time, and forced. That hypothesis is a theorem of their repository, not one of the 29 checked statements.
  <b>Also with no hypothesis:</b> the orbit of ℤ is a line over every loop at once, and the sum over the zeros of ζ is the poles, less the infinite place, less the returns of that line.
  <b>On their accepted flow:</b> its time is the line’s, its notes are the zeros with their multiplicities, and notes against returns is a trace formula.
  <b>One space, no hypothesis:</b> on functions on the points of the flow, the loops are the Euler factors of the line’s function, and the notes it loses are exactly the zeros.
  <b>From the proved RH:</b> the Weil form is the squared norm of a Hilbert space, positive definite on windows, and a unitary flow there has exactly the zeros as eigenvalues.
  <b>The windows:</b> dense in the mirror-symmetric part of that space, not in all of it, and with the flow dense in all of it.
  <b>The flow:</b> it is the translation of the line, acting on all test functions.
  <b>The geometric side:</b> for any test function, its squared length is the Weil distribution of its overlap with itself.
  <b>One space:</b> on the test functions of the line of ℤ, one length is the sum over the notes of its translation and the poles less the returns of the line to its loops plus the infinite place.
  <b>Not here:</b> the rest of their curve beyond its loops; anything about the mass gap.</p>
</section>

<section id="flow-s">
  <h2>A flow whose loops are the primes</h2>
  <div class="story">
  <p>Take all the numbers whose denominator is a power of <span class="mono">p</span>. Call them <span class="mono">ℤ[1/p]</span>. Now stretch them steadily. For a while the group is a different one. But at the moment every number has been multiplied by <span class="mono">p</span>, it is the same group again, because dividing by <span class="mono">p</span> is allowed. It has gone round a loop, and the loop is <span class="mono">log p</span> long.</p>
  <p>Drag the time. Each row holds the fractions with one more <span class="mono">p</span> in the denominator. As the group stretches the rows sink, and after one turn each row lies where the one below it was.</p>
  </div>
  <div class="fig"><div class="controls"><label>prime <select id="fp"><option>2</option><option>3</option><option>5</option><option>7</option></select></label><label>time <input type="range" id="ft" min="0" max="1" step="0.005" value="0.35"></label><button class="btn sm" id="fgo">one turn</button></div>
  <div class="chart"><div id="comb"></div></div><p class="cap2">Left: the group e^t ℤ[1/p] between −2 and 2; the rows go on for ever, up and down. Faint: where it started. Right: its place on the loop.</p><div class="card"><div class="kv" id="combf"></div></div></div>
  <div class="story">
  <p>Now forget the primes. Take <i>any</i> ring of fractions, stretch it, and ask when it closes into a loop. The answer is: exactly when it is <span class="mono">ℤ[1/p]</span> for one prime ({{closed_iff}}). The whole numbers alone never return. With two primes, 2 and 3, the group returns at <span class="mono">log 2</span> and at <span class="mono">log 3</span>; those have no common measure, so it comes back at times as small as you like, and there is no loop. <b>One prime is what it takes to close.</b></p>
  <p>Multiply one factor for each loop and the product is the zeta function, with nothing assumed and nothing left out ({{scaling_product}}).</p>
  </div>
  <div class="two"><div class="card"><pre class="lean">__FLOW__</pre><pre class="lean">__GEN__</pre></div><div class="card"><pre class="lean">__CL__</pre><pre class="lean">__CI__</pre></div></div>
</section>

<section id="map-s">
  <h2>The map</h2>
  <div class="story">
  <p>In constantterm/gln’s space each prime, from some point on, is a loop of length <span class="mono">log p</span>. Send the point at time <span class="mono">t</span> on that loop to <span class="mono">e^t ℤ[1/p]</span>. This keeps time ({{map_flow}}), never sends two points to one ({{map_injective}}), and misses only finitely many loops ({{finite_missed}}).</p>
  <p>Could it have been done differently? No. Any map that keeps time and is one to one is this one, except for where on each loop you start the clock ({{map_unique}}).</p>
  </div>
  <div class="card"><pre class="lean">__MAP__</pre></div>
</section>

<section id="leg-s">
  <h2>A leg is one turn</h2>
  <div class="story">
  <p>A lattice is a regular pattern of points, and it has a volume: the size of one cell. Look at the volume but ignore factors of <span class="mono">p</span>. What is left is a place on the loop of <span class="mono">p</span>: the lattice’s <i>seat</i> ({{map_seat}}).</p>
  <p>A leg of the shtuka at <span class="mono">p</span> takes a lattice <span class="mono">L</span> to a neighbour <span class="mono">L'</span>. What the two share is a pattern with one point in <span class="mono">p</span> of either, so its cell is <span class="mono">p</span> times as large. On the loop, the seat has gone all the way round and is back ({{leg_is_one_turn}}). Going up from there to <span class="mono">L'</span> it goes one turn the other way. So <span class="mono">L</span> and <span class="mono">L'</span> sit in the same place ({{balanced_seat}}): the leg is balanced.</p>
  </div>
  <div class="fig"><div class="controls"><label>prime <select id="gp"><option>2</option><option>3</option><option>5</option><option>7</option></select></label><label>from L, through L ∩ L', to L' <input type="range" id="gt" min="0" max="2" step="0.01" value="0.6"></label><button class="btn sm" id="ggo">make the leg</button></div>
  <div class="chart"><div id="leg"></div></div><p class="cap2">Drawn in the plane, so that it can be seen; the theorem is for the tree’s lattices, in dimension 8, 16, 24 and on. Blue rings: L. Orange rings: L'. Filled: what they share. Right: the seat on the loop of p.</p><div class="card"><div class="kv" id="legf"></div></div></div>
  <div class="story"><p>The shtuka can make several legs at once. Then each loop sees its own leg as a full turn, and is pushed along by the lengths of the others ({{legs_turn}}). Choose the legs.</p></div>
  <div class="fig"><div class="controls" id="hs"></div><div class="chart"><div id="dials"></div></div><p class="cap2">Each dial is the loop of one prime. Grey: where the seat of L was. Orange: where the seat of L ∩ L' is. A ring round the dial is a full turn of its own.</p></div>
</section>

<section id="line-s">
  <h2>The line over all the loops</h2>
  <div class="story">
  <p>So far each prime had a loop of its own, and nothing joined them. What joins them is the plainest point of all: the whole numbers. A ring of fractions is decided by which primes you may divide by ({{ringOf_inverted}}). One prime gives a loop ({{loop_iff}}). Two or more give an orbit that keeps coming back close and never closes ({{dense_iff}}). <b>No prime at all gives</b> <span class="mono">ℤ</span>, and its orbit never returns: it is a straight line ({{free_iff}}).</p>
  <p>Stand on the line at time <span class="mono">t</span> and allow yourself to divide by 2. You are now at time <span class="mono">t</span> on the loop of 2. Divide by 3 instead, and you are on the loop of 3. So <b>one line lies over every loop at once</b>, going round each at its own rate ({{line_to_loop}}). Let it run.</p>
  </div>
  <div class="fig"><div class="controls"><label>time on the line <input type="range" id="lt" min="0" max="60" step="0.01" value="4"></label><button class="btn sm" id="lgo">run</button></div>
  <div class="chart"><div id="over"></div></div><p class="cap2">Above: the line, with a mark each time it is back at its start on one of the loops. Below: where it is on the loops of 2, 3, 5 and 7. Right: the loops of 2 and 3 together, one across and one up, with the path so far.</p></div>
  <div class="story">
  <p>A lattice has a place on the line as well, its volume, and its seats on the loops are the shadows ({{line_seat_to_loop}}). On the line a leg at <span class="mono">p</span> is a step of <span class="mono">log p</span> that waiting does not undo ({{leg_on_line}}). <b>It is a turn on the loop because it is a step on the line.</b></p>
  <p>In the square the path fills up evenly. For two loops that follows from unique factorisation ({{two_loops}}). For any number of loops it is also true ({{all_loops}}), but it is much deeper. Three loops could only fall into step if <span class="mono">a/log p + b/log q + c/log r</span> were zero for whole numbers, and clearing the fractions gives products of logarithms. To exclude that you need the logarithms of the primes to be free of every algebraic relation: a case of Schanuel’s conjecture, and a theorem of OpenAI’s, used here by name.</p>
  </div>
</section>

<section id="zero-s">
  <h2>Where the zeros are</h2>
  <div class="story">
  <p>On the loop of <span class="mono">p</span> the line is back at the times <span class="mono">log p, 2 log p, 3 log p, …</span> ({{returns_are}}). Each return, on every loop, counts for the length of its loop. Those are the orange spikes, drawn smaller the later they come, by the factor <span class="mono">e^{−ξ/2}</span>, so that all of them can be seen.</p>
  <p>Now forget the primes, and take the zeros of <span class="mono">ζ</span>. Each has a height <span class="mono">γ</span>; draw the wave <span class="mono">−cos(γ ξ)</span>, and add them up. That is the blue curve. Add zeros and watch where it peaks.</p>
  </div>
  <div class="fig"><div class="controls"><label>zeros <input type="range" id="zn" min="1" max="30" value="30"></label></div><div class="chart"><div id="zer"></div></div><p class="cap2">Blue: −2 Σ cos(γξ) over the first zeros, smoothed at the end. Orange: the returns of the line, at k log p, as tall as log p / p^{k/2}. The curve is computed from the zeros alone.</p></div>
  <div class="story">
  <p>It peaks at the returns. Exactly: <b>the sum over the zeros is the two poles, less the infinite place, less the returns of the line</b> ({{zeros_from_returns}}). The returns are also, to the letter, the prime part of the measure that said how two pieces of the integers meet ({{primeMeasure_eq_returns}}).</p>
  <p>So the zeros are not on any one loop. They are what is heard when the line’s returns to <i>all</i> the loops are taken together. The equality is the explicit formula of number theory; what is added is that its prime side counts returns in a flow.</p>
  </div>
</section>

<section id="note-s">
  <h2>The zeros as notes</h2>
  <div class="story">
  <p>“What is heard” can be made literal. constantterm/gln built a flow on the points of the curve <span class="mono">y² = x³ − x</span> that keeps lengths, and each step of it has a time. Send each step to that time on the line: stepping twice is moving twice along the line ({{flowLine_mul}}). <b>Their clock is the line’s clock.</b></p>
  <p>Their flow has notes: vectors it only turns. A note for the zero <span class="mono">½ + iγ</span> turns at the rate <span class="mono">γ</span>: move the line by <span class="mono">ξ</span> and it turns by <span class="mono">e^{iγξ}</span> ({{note_on_line}}). The notes are exactly the zeros ({{notes_are_zeros}}). There are as many independent notes at a zero as its multiplicity ({{count_eq}}).</p>
  <p>So the picture above is a <b>trace formula</b>. On one side, the notes of a flow. On the other, the returns of the line, each as long as its loop ({{flow_trace}}). That is the shape of Selberg’s trace formula for a surface, where the notes are its tones and the returns are its closed geodesics.</p>
  </div>
  <div class="fig"><div class="controls"><label>time on the line <input type="range" id="nt" min="0" max="3" step="0.005" value="0.69"></label><button class="btn sm" id="ngo">play</button></div><div class="chart"><div id="notes"></div></div>
  <p class="cap2">Each dial is a note: the zero ½ + iγ, turning at the rate γ as the line moves. Below, their sum, −2 Σ cos(γξ), against the time on the line. The marks below the axis are the returns of the line. The dials drawn are the first eight zeros; the sum uses thirty.</p></div>
  <p class="note"><b>What is assumed:</b> their flow, one of their 29 accepted statements. <b>What is not claimed:</b> that one space carries both sides. The notes act on the points of their curve, the returns are those of subgroups of ℝ, and they share only the clock. As a formula it is the explicit formula; what is added is that the counts agree and that both sides run on one clock.</p>
</section>

<section id="one-s">
  <h2>One space for both sides</h2>
  <div class="story">
  <p>The notes above live on the points of constantterm/gln’s curve, the returns on groups of numbers. Is there one space that carries both? Yes: <b>the groups of numbers themselves</b>, with functions on them.</p>
  <p>Take a bump <span class="mono">A</span> on the positive numbers. At the point <span class="mono">xℤ</span> of the line, add up <span class="mono">A</span> over the positive elements of the point. Those are <span class="mono">x, 2x, 3x, …</span> ({{mem_line_pos}}). That gives a function on the line: <span class="mono">Σ A(nx)</span>. Drag <span class="mono">x</span>.</p>
  </div>
  <div class="fig"><div class="controls"><label>x <input type="range" id="ox" min="0.04" max="2" step="0.002" value="0.6"></label></div><div class="chart"><div id="one"></div></div><p class="cap2">Above: the bump A (blue, with a dip so that it has mean zero) and the points x, 2x, 3x, … of xℤ, each marked with the value of A there. Below: the sum, as a function of x. The grey curve is the same without the dip. Near 0 it grows like 1/x; of mean zero it collapses.</p></div>
  <div class="story">
  <p>The notes of the flow are the functionals <span class="mono">g ↦ ∫ g(x) x^{s−1} dx</span>: stretching <span class="mono">g</span> by <span class="mono">e^t</span> multiplies the note by <span class="mono">e^{−ts}</span> ({{note_flow}}). Take the note of the function on the line. Right of 1 it is <span class="mono">ζ(s)</span> times the note of <span class="mono">A</span> ({{note_lineSum}}), and <span class="mono">ζ(s)</span> is the product over the loops. <b>The returns are in the function on the line: each loop is one Euler factor of it.</b></p>
  <p>If <span class="mono">A</span> has mean zero, the sum is smaller than every power of <span class="mono">x</span> near 0. That is Poisson’s formula ({{lineSum_poisson}}, {{lineSum_small}}), and it is what you see in the picture. So every note of it is defined, and it is still <span class="mono">ζ(s)</span> times the note of <span class="mono">A</span> ({{note_lineSum_all}}).</p>
  <p>Now ask which notes the functions on the line never carry: which <span class="mono">s</span> kill all of them. <b>Left of 1, exactly the zeros of <span class="mono">ζ</span></b> ({{notes_kill_iff}}), the trivial zeros at −2, −4, … as well. One space, the points of the flow: its closed orbits give the returns, and the notes its line loses are the zeros ({{one_space}}).</p>
  </div>
  <p class="note">This is Connes’ spectral realisation of the zeros, in its simplest form, built here on the points of the scaling flow rather than on the whole adèle class space. No hypothesis; constantterm/gln’s flow is not used. The zeros are <b>absorbed</b>: they are where a functional vanishes, not eigenvalues of an operator with a positive inner product. That stronger form is what would prove the Riemann hypothesis from the construction, and it is not here.</p>
</section>

<section id="eig-s">
  <h2>The zeros as eigenvalues</h2>
  <div class="story">
  <p>On the one space the zeros are notes that go missing. Can they be notes that are <i>there</i>, in a space with lengths and angles? With the Riemann hypothesis, which the tree proves, yes.</p>
  <p>Take a window: a smooth even bump <span class="mono">g</span> on the line. Record its value at each zero, <span class="mono">ĝ(γ) = ∫ g(w) cos(γw) dw</span>, weighted by the multiplicity. That list is a vector. Its length squared is the Weil form of <span class="mono">g</span> ({{norm_sq_toH}}), the quantity built from the primes, the poles and the infinite place. So <b>the Weil form is a length</b>, and it is zero only for the zero window ({{weilForm_definite}}).</p>
  </div>
  <div class="fig"><div class="controls"><label>width of the window <input type="range" id="ew" min="0.05" max="0.6" step="0.005" value="0.2"></label><label>time <input type="range" id="et" min="0" max="1" step="0.002" value="0"></label></div><div class="chart"><div id="eig"></div></div>
  <p class="cap2">Left: the window g. Right: its coordinates ĝ(γ) at the first thirty zeros, one bar each, turned by the flow at the rate γ as the time moves: the bars keep their lengths and change their phase. The sum of the squares is the zero side of the Weil form. Drawn with multiplicity one.</p><div class="card"><div class="kv" id="eigf"></div></div></div>
  <div class="story">
  <p>Now let time act by turning the coordinate of each zero <span class="mono">½ + iγ</span> by <span class="mono">e^{iγt}</span>. Lengths are kept ({{norm_turn}}), and doing it twice is doing it once for the sum of the times ({{turn_add}}). The coordinate of a zero is turned and nothing else happens to it ({{eigen_single}}). There are no other eigenvectors: <b>the eigenvalues of the flow are exactly the zeros</b> ({{eigen_iff}}).</p>
  </div>
  <p class="note"><b>Where RH enters:</b> every zero is ½ + iγ with γ real, so each term of the Weil form is a square, so the form is a length. Weil’s criterion goes the other way, from the length to RH. <b>How much of the space the windows fill</b> is the next section, and <b>that the flow is the line’s translation</b> the one after.</p>
</section>

<section id="den-s">
  <h2>The windows fill it</h2>
  <div class="story">
  <p>Is that Hilbert space made of windows, or does it have room the windows never reach? <b>Half of it they cannot reach.</b> A window is even, so it has the same value at <span class="mono">γ</span> and at <span class="mono">−γ</span>, and the zero <span class="mono">½ + iγ</span> and its mirror <span class="mono">½ − iγ</span> count the same ({{toH_reflect}}). So every window has equal coordinates on a zero and its mirror, and the difference of the two directions is never touched ({{not_dense}}).</p>
  <p>The other half they fill ({{dense_even}}). Take a bump and stretch it by <span class="mono">L</span>, times <span class="mono">cos(γw)</span>. Its transform is two peaks at <span class="mono">±γ</span>, narrowing like <span class="mono">1/L</span> ({{cos_wide}}). Drag <span class="mono">L</span>: the coordinates at the other zeros die away, and only the chosen zero and its mirror are left ({{pair_mem}}).</p>
  </div>
  <div class="fig"><div class="controls"><label>zero <select id="dz"></select></label><label>L <input type="range" id="dl" min="0" max="3" step="0.01" value="0.5"></label></div><div class="chart"><div id="den"></div></div>
  <p class="cap2">The transform of the wide window, (ψ̂(L(τ−γ)) + ψ̂(L(τ+γ)))/2, against τ, with its value at each of the first thirty zeros as a bar (only τ > 0 is drawn; the mirror side is the same). L runs from 1 to 1000.</p><div class="card"><div class="kv" id="denf"></div></div></div>
  <div class="story"><p>And the flow reaches the rest. It turns a zero and its mirror in opposite directions, so after a quarter turn it has separated them. <b>The windows and their images under the flow fill the whole space</b> ({{cyclic}}). The Hilbert space of the zeros is the completion of the Weil form, made invariant under the flow. Nothing in it was put there by hand.</p></div>
</section>

<section id="tr-s">
  <h2>The flow is the translation</h2>
  <div class="story">
  <p>The flow above turns the coordinate of each zero. It was defined there, on the side of the zeros, because windows are even and a window moved along the line is no longer even. So drop the evenness. Take any smooth bump <span class="mono">f</span> on the line and record, at each zero, <span class="mono">∫ f(w) e^{iγw} dw</span>. That is again a vector of the same space ({{fr_decay}}), and on even bumps it is the one we had ({{fr_even}}, {{toF_window}}).</p>
  <p>Now slide <span class="mono">f</span> along the line by <span class="mono">t</span>. Each coordinate is multiplied by <span class="mono">e^{iγt}</span> ({{fr_translate}}). <b>Sliding along the line is the flow</b> ({{toF_translate}}). Its length does not change ({{norm_toF_translate}}), and the slid windows fill the space ({{translates_dense}}).</p>
  </div>
  <div class="fig"><div class="controls"><label>slide t <input type="range" id="tt" min="-1.5" max="1.5" step="0.005" value="0"></label></div><div class="chart"><div id="tr"></div></div>
  <p class="cap2">Left: a bump that is not even, slid by t along the line. Right: its coordinates at the first ten zeros, as arrows, computed from the slid bump by numerical integration. Each arrow is drawn at a fixed length, since its length does not change as the bump slides; what the slider moves is its direction, turning at the rate γ of its zero.</p></div>
  <div class="story"><p>So the flow whose eigenvalues are the zeros is the translation of the line of <span class="mono">ℤ</span>, the same line that lies over every loop, acting on functions on it. The circle closes: the loops are the primes, the line is <span class="mono">ℤ</span>, and its translations have the zeros as their notes.</p></div>
</section>

<section id="geo-s">
  <h2>The geometric side for every function</h2>
  <div class="story">
  <p>For an even window the length was the Weil form, built from the primes. What is the length of a function that is not even? Slide <span class="mono">f</span> across itself and record how much it overlaps at each offset <span class="mono">t</span>: <span class="mono">g(t) = ∫ f(s) f(s − t) ds</span> ({{overlap_eq}}). That overlap is even, whatever <span class="mono">f</span> is.</p>
  <p>The squared length of <span class="mono">f</span> is the Weil distribution of <span class="mono">g</span> ({{geometric_side}}): the two poles, less the primes, plus the infinite place ({{geometric_side_explicit}}). The prime power <span class="mono">n</span> reads <span class="mono">g</span> at <span class="mono">±log n</span>, the length of a return of the line to its loop. So <b>the length of a function on the line counts how it overlaps itself at the returns</b>. Moving <span class="mono">f</span> along the line does not change <span class="mono">g</span> ({{overlap_translate}}), as it did not change the length.</p>
  </div>
  <div class="fig"><div class="controls"><label>skew of f <input type="range" id="gs" min="0" max="1" step="0.01" value="0.7"></label><label>width <input type="range" id="gw" min="0.3" max="1.6" step="0.01" value="0.9"></label></div><div class="chart"><div id="geo"></div></div>
  <p class="cap2">Above: f, not even. Below: its overlap g(t), which is even, with the places ±log n where the prime powers read it, each marked with the weight Λ(n)/√n times g there.</p></div>
  <p class="note">The multiplicities agree: the divisor of ξ used by the Hilbert space is the order of the zero of ζ ({{mult_eq_zeroMult}}). From the tree’s two-sided explicit formula (ConnesRZ.explicit_formula, accepted on Prove2me, proved in the tree) and the proved Riemann hypothesis.</p>
</section>

<section id="both-s">
  <h2>One space carrying both sides</h2>
  <div class="story">
  <p>Put it together. The space is the functions on the line of <span class="mono">ℤ</span>, the line that lies over every loop, with one length. Its flow is the line’s translation, and the notes of that flow are exactly the zeros. The length of a function is then computed twice.</p>
  <p><b>From the notes</b>: the sum over the zeros of <span class="mono">m |f̂(γ)|²</span> ({{zero_side}}).</p>
  <p><b>From the returns</b>: the two poles, less a sum over every return of the line to every loop, plus the infinite place ({{returns_side}}). The loop of <span class="mono">p</span> is <span class="mono">log p</span> long, the line comes back to it at <span class="mono">τ = k log p</span>, and the return weighs the loop’s length times <span class="mono">e^{−τ/2}</span>, reading how much <span class="mono">f</span> overlaps itself moved by <span class="mono">τ</span>. That is exactly the prime sum ({{primeSum_eq_returns}}).</p>
  <p>The two are the same number ({{one_space_both}}). Earlier, on the one space, the zeros were the notes its functions lacked. Here they are the notes it has, and the returns are the closed orbits of the same flow.</p>
  </div>
  <p class="note">The space is built with the Riemann hypothesis, which the tree proves; Connes’ adèle class space carries both sides without it. The returns enter through the overlap, read at the return times; the loops ℤ[1/p] are not given functions of their own.</p>
</section>

<section id="con-s">
  <h2>What it connects</h2>
  <div class="story"><p>The number <span class="mono">log p</span> had turned up in one place after another. Pick a prime and read it off in each.</p></div>
  <div class="fig"><div class="controls"><label>prime <select id="cp"><option>2</option><option>3</option><option>5</option><option>7</option><option>11</option><option>13</option></select></label></div><div class="chart"><div id="hub"></div></div></div>
  <div class="story">
  <p><b>The zeta function.</b> One loop, one factor. The primes multiply because the loops are separate ({{scaling_product}}).</p>
  <p><b>Where two pieces of the integers meet.</b> Slide one piece towards another. At the distance <span class="mono">log p</span>, once round the loop, they touch through <span class="mono">p</span>, and the touch weighs <span class="mono">log p</span> ({{turn_weight}}, {{primeMeasure_at_prime}}). Added up, that is an Euler characteristic of the tree’s surface ({{meetLen_eq_polar_unconditional}}). See <a href="integers.html#meet-s">Meet the integers</a>.</p>
  <p><b>The shtuka.</b> Its degree at a leg was known to be the length of the loop ({{degree_eq_length}}). Two numbers were equal. Now there is a motion behind them: the leg goes round. See <a href="shtuka.html">The shtuka over ℚ</a>.</p>
  <p><b>The notes.</b> The same flow of constantterm/gln has notes, and they are the zeros of <span class="mono">ζ</span>, which are the tones of the modular surface ({{orbits_and_tones}}). Here they are what the returns of the line leave ({{zeros_from_returns}}). That is an equality of sums: no space is given on which the zeros are the notes of the stretching flow itself.</p>
  <p><b>The waves.</b> A wave of the billiard gives each loop an element of SU(2), and different waves give independent ones ({{distinct_waves_independent}}). So a loop carries a turn of the lattice and a plaquette of the gauge field. That the two are parts of one thing is a <i>reading</i>, not a theorem: no proof here uses the map for the waves. See <a href="integers.html#sheet-s">Several waves are a sheet</a>.</p>
  </div>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The rest of their curve.</b> It lives in a continuous geometry and has more in it than its loops. The map starts from the loops.</li>
    <li><b>The zeros as notes of this flow.</b> What is proved is an equality of sums. A space on which the stretching flow has the zeros as its notes is not given here.</li>
    <li><b>What <span class="mono">ℤ[1/6]</span> is on the other side.</b> The orbits that come back without closing have no counterpart named in constantterm/gln’s curve.</li>
    <li><b>A wave carried by the map.</b></li>
    <li><b>Their loops, compiled here.</b> The hypothesis is their theorem; its proof needs their whole geometry.</li>
  </ul>
  <p class="note">Given the lengths, a map between loops is easy: two loops of one length can always be laid on each other. The work was to prove that the scaling flow has these loops and no others, that the map is forced, and that a leg is a turn. The picture of the points as groups of numbers is Connes and Consani’s scaling site.</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
const TAU = 2 * Math.PI, f1 = x => x.toFixed(1);
// a loop of length log p with a hand at the fraction u of a turn; trail: how far it has gone, in turns
function dial(cx, cy, r, u, trail, lab){ const at = (w, R) => [cx + R * Math.sin(TAU * w), cy - R * Math.cos(TAU * w)]; let g = `<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="var(--line)" stroke-width="6"/>`;
  if (Math.abs(trail) >= .999) g += `<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="var(--s2)" stroke-width="3"/>`;
  else if (Math.abs(trail) > .002){ const a = at(u - trail, r), b = at(u, r); g += `<path d="M${f1(a[0])},${f1(a[1])}A${r},${r} 0 ${Math.abs(trail) > .5 ? 1 : 0} ${trail > 0 ? 1 : 0} ${f1(b[0])},${f1(b[1])}" fill="none" stroke="var(--s2)" stroke-width="3"/>`; }
  const s = at(u - trail, r), e = at(u, r); return g + `<circle cx="${f1(s[0])}" cy="${f1(s[1])}" r="7" fill="var(--panel)" stroke="var(--muted)" stroke-width="2"/><circle cx="${f1(e[0])}" cy="${f1(e[1])}" r="5" fill="var(--s2)"/>` + txt(cx, cy + 5, lab, 'text-anchor="middle"'); }

function drawComb(){ const p = +$('fp').value, u = +$('ft').value, L = Math.log(p), c = Math.exp(u * L), W = 700, H = 300, X = x => 230 + x * 100, R = 5; let g = '';
  const comb = (c, u, op) => { let s = ''; for (let k = -2; k <= R + 1; k++){ const step = c * p ** -k, y = H - 60 - 38 * (k - u + 1); if (y < 14 || y > H - 20 || step > 4.2) continue; const n = Math.floor(2 / step); if (n > 700) continue; const edge = Math.min(1, (y - 14) / 30, (H - 20 - y) / 30);
      for (let i = -n; i <= n; i++) s += `<line x1="${f1(X(i * step))}" x2="${f1(X(i * step))}" y1="${f1(y - 9)}" y2="${f1(y + 9)}" stroke="${op ? 'var(--muted)' : (i % p ? 'var(--s1)' : 'var(--ink)')}" stroke-opacity="${(op || 1) * edge}" stroke-width="${op ? 3 : 1.3}"/>`; } return s; };
  g += comb(1, 0, .28) + comb(c, u, 0) + [-2, -1, 0, 1, 2].map(x => txt(X(x), H - 4, x, 'text-anchor="middle"')).join('') + dial(570, 140, 78, u, u, 'loop of ' + p); svg('comb', W, H, 'the group e^t Z[1/p] and its place on the loop', g);
  kv('combf', [['stretched by', num(c, 4)], ['time', num(u * L, 4)], ['length of the loop, log ' + p, num(L, 4)], ['is it the group it was?', u === 0 || u === 1 ? 'yes' : 'no']]); }

// the plane lattice Z² and its neighbour at p: L' is spanned by (1/p)·e₁ and p·e₂; they share Z e₁ + p Z e₂
function drawLeg(){ const p = +$('gp').value, t = +$('gt').value, W = 700, H = 330, s = 38, X = x => 205 + s * x, Y = y => 165 - s * y, down = Math.min(t, 1), up = Math.max(0, t - 1); let g = `<clipPath id="lc"><rect x="20" y="10" width="370" height="310"/></clipPath><g clip-path="url(#lc)">`;
  for (let i = -5; i <= 5; i++) for (let j = -4; j <= 4; j++) g += `<circle cx="${f1(X(i))}" cy="${f1(Y(j))}" r="6" fill="none" stroke="var(--s1)" stroke-width="1.6" stroke-opacity="${1 - .8 * down}"/>`;
  for (let j = -4; j <= 4; j++) if (j % p === 0){ for (let i = -5; i <= 5; i++) g += `<circle cx="${f1(X(i))}" cy="${f1(Y(j))}" r="3.4" fill="var(--ink)" fill-opacity="${.25 + .75 * down}"/>`; for (let i = -5 * p; i <= 5 * p; i++) g += `<circle cx="${f1(X(i / p))}" cy="${f1(Y(j))}" r="${p > 4 ? 3 : 4.5}" fill="none" stroke="var(--s2)" stroke-width="1.5" stroke-opacity="${up}"/>`; }
  const w = 1 - (1 - 1 / p) * up, h = 1 + (p - 1) * down; g += `<rect x="${f1(X(0))}" y="${f1(Y(h))}" width="${f1(s * w)}" height="${f1(s * h)}" fill="var(--s2)" fill-opacity=".16" stroke="var(--s2)"/></g>`;
  const v = w * h, L = Math.log(p), turns = t <= 1 ? Math.log(h) / L : Math.log(v) / L; g += dial(565, 150, 82, turns, turns, 'loop of ' + p); svg('leg', W, H, 'a leg at p on a plane lattice, and the seat on the loop', g);
  kv('legf', [['volume of the cell', num(v, 4)], ['its logarithm', num(Math.log(v), 4)], ['turns round the loop', num(turns, 4)], ['now at', t < .005 ? 'L' : Math.abs(t - 1) < .005 ? 'L ∩ L\'' : t > 1.995 ? 'L\'' : 'on the way']]); }

const HP = [2, 3, 5, 7]; $('hs').innerHTML = HP.map(p => `<label><input type="checkbox" value="${p}" ${p < 4 ? 'checked' : ''}> leg at ${p}</label>`).join('');
function drawDials(){ const on = [...$('hs').querySelectorAll('input')].filter(i => i.checked).map(i => +i.value), W = 700, H = 210; let g = '';
  HP.forEach((p, i) => { const L = Math.log(p), oth = on.filter(q => q !== p).reduce((a, q) => a + Math.log(q), 0) / L, own = on.includes(p), cx = 95 + 170 * i, fr = oth - Math.floor(oth + 1e-12); if (own) g += `<circle cx="${cx}" cy="88" r="68" fill="none" stroke="var(--s2)" stroke-width="2"/>`; g += dial(cx, 88, 54, fr, fr, 'loop of ' + p) + txt(cx, 182, own ? '1 turn of its own' : 'no leg here', 'text-anchor="middle"') + txt(cx, 201, 'others: ' + num(oth, 3) + ' turns', 'text-anchor="middle"'); });
  svg('dials', W, H, 'the seat on four loops after the chosen legs', g); }

function drawHub(){ const p = +$('cp').value, l = num(Math.log(p), 5), W = 760, H = 380, cx = W / 2, cy = H / 2, B = [['the flow', 'loop of length ' + l, 130, 60], ['the zeta function', `factor 1/(1 − ${p}^−s)`, 630, 60], ['two pieces meet', `at distance ${l}, weight ${l}`, 120, 190], ['the shtuka', `a leg of degree ${l}: one turn`, 640, 190], ['a lattice', `volume, up to factors of ${p}`, 130, 320], ['a wave', 'one plaquette of SU(2)', 630, 320]]; let g = '';
  B.forEach((b, i) => { g += `<line x1="${cx}" y1="${cy}" x2="${b[2]}" y2="${b[3]}" stroke="${i === 5 ? 'var(--muted)' : 'var(--s1)'}" stroke-width="1.6" ${i === 5 ? 'stroke-dasharray="5 4"' : ''}/>`; });
  g += `<circle cx="${cx}" cy="${cy}" r="62" fill="var(--panel)" stroke="var(--s2)" stroke-width="3"/>` + txt(cx, cy - 4, 'p = ' + p, 'text-anchor="middle" style="font-weight:600"') + txt(cx, cy + 16, 'log p = ' + l, 'text-anchor="middle"');
  B.forEach(b => { g += `<rect x="${b[2] - 112}" y="${b[3] - 27}" width="224" height="54" rx="8" fill="var(--panel)" stroke="var(--line)"/>` + txt(b[2], b[3] - 5, b[0], 'text-anchor="middle" style="font-weight:600"') + txt(b[2], b[3] + 15, b[1], 'text-anchor="middle"'); });
  svg('hub', W, H, 'one prime read in six places', g + txt(cx, H - 6, 'solid: theorems here · dashed: a reading', 'text-anchor="middle"')); }

const LP = [2, 3, 5, 7];
function drawOver(){ const t = +$('lt').value, W = 760, H = 330, X = x => 30 + 700 * x / 60; let g = `<line x1="30" x2="730" y1="42" y2="42" stroke="var(--line)" stroke-width="4"/><line x1="30" x2="${f1(X(t))}" y1="42" y2="42" stroke="var(--s2)" stroke-width="3"/>`;
  LP.forEach((p, i) => { const L = Math.log(p); for (let k = 1; k * L <= t; k++) g += `<line x1="${f1(X(k * L))}" x2="${f1(X(k * L))}" y1="${50 + 5 * i}" y2="${54 + 5 * i}" stroke="var(--s1)" stroke-width="1.5"/>`; const u = t / L, fr = u - Math.floor(u), cx = 75 + 120 * i; g += dial(cx, 190, 46, fr, fr, String(p)) + txt(cx, 264, Math.floor(u) + ' turns', 'text-anchor="middle"'); });
  g += `<circle cx="${f1(X(t))}" cy="42" r="6" fill="var(--s2)"/>` + txt(30, 24, 'ℤ') + txt(730, 24, 'time ' + num(t, 2), 'text-anchor="end"');
  const x0 = 540, y0 = 100, a = 190, l2 = Math.log(2), l3 = Math.log(3); g += `<rect x="${x0}" y="${y0}" width="${a}" height="${a}" fill="none" stroke="var(--line)"/>`; let d = '', s = 0; const ev = [0, t]; for (let k = 1; k * l2 < t; k++) ev.push(k * l2); for (let k = 1; k * l3 < t; k++) ev.push(k * l3); ev.sort((a, b) => a - b);
  for (let i = 0; i + 1 < ev.length; i++){ const m = (ev[i] + ev[i + 1]) / 2, c2 = Math.floor(m / l2), c3 = Math.floor(m / l3), P = s => f1(x0 + a * (s / l2 - c2)) + ',' + f1(y0 + a * (1 - s / l3 + c3)); d += `M${P(ev[i])}L${P(ev[i + 1])}`; }
  g += `<path d="${d}" fill="none" stroke="var(--s1)" stroke-width="1.1" stroke-opacity=".75"/><circle cx="${f1(x0 + a * (t / l2 - Math.floor(t / l2)))}" cy="${f1(y0 + a * (1 - t / l3 + Math.floor(t / l3)))}" r="5" fill="var(--s2)"/>` + txt(x0 + a / 2, y0 + a + 20, 'loop of 2', 'text-anchor="middle"') + txt(x0 - 8, y0 + a / 2, '3', 'text-anchor="end"');
  svg('over', W, H, 'one line over the loops of 2, 3, 5 and 7', g); }

const ZZ = [14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,40.918719012,43.327073281,48.005150881,49.773832478,52.970321478,56.446247697,59.347044003,60.831778525,65.112544048,67.079810529,69.546401711,72.067157674,75.704690699,77.144840069,79.337375020,82.910380854,84.735492981,87.425274613,88.809111208,92.491899271,94.651344041,95.870634228,98.831194218,101.317851006];
function drawZer(){ const n = +$('zn').value, G = ZZ[n - 1] * 1.15, W = 760, H = 330, a = .45, b = 3.5, X = x => 30 + 700 * (x - a) / (b - a), P = []; let top = .1; for (let i = 0; i <= 1400; i++){ const x = a + (b - a) * i / 1400; let s = 0; for (let j = 0; j < n; j++){ const w = ZZ[j] / G; s -= 2 * Math.cos(ZZ[j] * x) * (1 - w * w); } P.push([x, s]); top = Math.max(top, s); }
  const Y = v => 190 - 150 * v / top; let g = `<line x1="30" x2="730" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/><clipPath id="zc"><rect x="30" y="10" width="700" height="290"/></clipPath><path clip-path="url(#zc)" d="${line(P, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.5"/>`, sp = [];
  for (let p = 2; p < 34; p++){ let pr = true; for (let q = 2; q * q <= p; q++) if (p % q === 0) pr = false; if (!pr) continue; for (let k = 1; p ** k < 33.2; k++) sp.push([k * Math.log(p), Math.log(p) / p ** (k / 2), p ** k]); } const m = Math.max(...sp.map(s => s[1]));
  sp.forEach(s => { g += `<line x1="${f1(X(s[0]))}" x2="${f1(X(s[0]))}" y1="${Y(0)}" y2="${f1(Y(0) - 130 * s[1] / m)}" stroke="var(--s2)" stroke-width="2.5" stroke-opacity=".8" data-tip="return at log ${s[2]}"/>` + (s[2] < 20 || s[2] === 23 ? txt(X(s[0]), 318, s[2], 'text-anchor="middle"') : ''); }); svg('zer', W, H, 'the sum over the zeros against the returns of the line', g + txt(30, 318, 'log of')); }

function drawNotes(){ const t = +$('nt').value, W = 760, H = 360; let g = '';
  ZZ.slice(0, 8).forEach((y, i) => { const u = y * t / TAU, cx = 55 + 93 * i; g += dial(cx, 70, 34, u - Math.floor(u), 0, '') + txt(cx, 128, 'γ = ' + num(y, 1), 'text-anchor="middle"'); });
  const a = 0.45, b = 3, X = x => 30 + 700 * (x - a) / (b - a), P = []; let top = .1; for (let i = 0; i <= 700; i++){ const x = a + (b - a) * i / 700; let s = 0; ZZ.forEach(y => { const w = y / 116; s -= 2 * Math.cos(y * x) * (1 - w * w); }); P.push([x, s]); top = Math.max(top, s); }
  const Y = v => 260 - 80 * v / top; g += `<line x1="30" x2="730" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/><path d="${line(P, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.4"/>`;
  for (let p = 2; p < 21; p++){ let pr = true; for (let q = 2; q * q <= p; q++) if (p % q === 0) pr = false; if (!pr) continue; for (let k = 1; p ** k < 20.2; k++){ const x = k * Math.log(p); if (x > a) g += `<line x1="${f1(X(x))}" x2="${f1(X(x))}" y1="${Y(0) + 48}" y2="${Y(0) + 62}" stroke="var(--s2)" stroke-width="2.5"/>` + txt(X(x), Y(0) + 78, p ** k, 'text-anchor="middle"'); } }
  if (t >= a) g += `<line x1="${f1(X(t))}" x2="${f1(X(t))}" y1="160" y2="${Y(0) + 64}" stroke="var(--ink)" stroke-dasharray="4 3"/>`; svg('notes', W, H, 'the notes turning as the line moves, and their sum', g + txt(730, 160, 'time ' + num(t, 3), 'text-anchor="end"')); }

function drawOne(){ const x = +$('ox').value, W = 760, H = 410, bump = u => { const a = (u - 1.2) / .55; return Math.abs(a) < 1 ? Math.exp(-1 / (1 - a * a)) : 0; }, A = u => bump(u) - 2 * bump(2 * u), X = u => 40 + 680 * u / 3.4; let g = `<line x1="40" x2="720" y1="110" y2="110" stroke="var(--line)"/>`, P = [], Q = [];
  for (let i = 0; i <= 340; i++){ const u = 3.4 * i / 340; P.push([u, A(u)]); } const Ya = v => 110 - 110 * v; g += `<path d="${line(P, X, Ya)}" fill="none" stroke="var(--s1)" stroke-width="1.6"/>`;
  for (let n = 1; n * x <= 3.4; n++){ const u = n * x, v = A(u); g += `<line x1="${f1(X(u))}" x2="${f1(X(u))}" y1="${f1(Ya(0))}" y2="${f1(Ya(v))}" stroke="var(--s2)" stroke-width="1.6"/><circle cx="${f1(X(u))}" cy="${f1(Ya(v))}" r="3" fill="var(--s2)"/>`; }
  const sum = (f, y) => { let s = 0; for (let n = 1; n * y <= 3.4; n++) s += f(n * y); return s; }, Xs = y => 40 + 680 * (y - .04) / 1.96, Ys = v => 320 - 7 * v; for (let i = 0; i <= 400; i++){ const y = .04 + 1.96 * i / 400; Q.push([y, sum(A, y)]); }
  const R = []; for (let i = 0; i <= 400; i++){ const y = .04 + 1.96 * i / 400; R.push([y, Math.min(sum(bump, y), 11)]); }
  g += `<line x1="40" x2="720" y1="320" y2="320" stroke="var(--line)"/><path d="${line(R, Xs, Ys)}" fill="none" stroke="var(--muted)" stroke-width="1.2"/><path d="${line(Q, Xs, Ys)}" fill="none" stroke="var(--s1)" stroke-width="2"/><circle cx="${f1(Xs(x))}" cy="${f1(Ys(sum(A, x)))}" r="5" fill="var(--s2)"/>` + txt(40, 20, 'A on (0, ∞), and the points of xℤ') + txt(40, 228, 'Σ A(nx), against x') + txt(720, 402, 'x', 'text-anchor="end"') + txt(Xs(x), 402, num(x, 3), 'text-anchor="middle"');
  svg('one', W, H, 'a function on the line: the sum of A over the point xZ', g); }

function drawEig(){ const w = +$('ew').value, t = +$('et').value, W = 760, H = 330, g = u => { const a = u / w; return Math.abs(a) < 1 ? Math.exp(-1 / (1 - a * a)) : 0; }, M = 240, hat = y => { let s = 0; for (let i = 0; i < M; i++){ const u = -w + (i + .5) * 2 * w / M; s += g(u) * Math.cos(y * u); } return s * 2 * w / M; };
  let gg = '', P = []; for (let i = 0; i <= 200; i++){ const u = -.65 + 1.3 * i / 200; P.push([u, g(u)]); } const X1 = u => 30 + 200 * (u + .65) / 1.3, Y1 = v => 250 - 190 * v / .37; gg += `<line x1="30" x2="230" y1="250" y2="250" stroke="var(--line)"/><path d="${line(P, X1, Y1)}" fill="none" stroke="var(--s1)" stroke-width="2"/>` + txt(130, 280, 'the window g', 'text-anchor="middle"');
  const c = ZZ.map(y => hat(y)), top = Math.max(...c.map(Math.abs), 1e-9), bw = 470 / 30; let ss = 0;
  ZZ.forEach((y, i) => { const a = c[i], ph = y * t * 6, re = a * Math.cos(ph), im = a * Math.sin(ph), x0 = 270 + i * bw + bw / 2, s = 100 / top; ss += a * a; gg += `<line x1="${f1(x0)}" x2="${f1(x0)}" y1="160" y2="${f1(160 - s * re)}" stroke="var(--s1)" stroke-width="${f1(bw * .5)}"/><circle cx="${f1(x0 + .35 * s * im * bw / 30)}" cy="${f1(160 - s * re)}" r="2.5" fill="var(--s2)"/>`; });
  gg += `<line x1="270" x2="740" y1="160" y2="160" stroke="var(--line)"/>` + txt(505, 300, 'its coordinates at the first thirty zeros', 'text-anchor="middle"') + txt(270, 318, 'γ = 14.1') + txt(740, 318, 'γ = 101.3', 'text-anchor="end"');
  svg('eig', W, H, 'a window and its coordinates at the zeros, turned by the flow', gg); kv('eigf', [['Σ ĝ(γ)², first thirty zeros', num(ss, 6)], ['unchanged as time moves', 'yes: the flow keeps lengths']]); }

$('dz').innerHTML = ZZ.slice(0, 12).map((y, i) => `<option value="${i}" ${i === 2 ? 'selected' : ''}>γ = ${num(y, 2)}</option>`).join('');
function drawDen(){ const k = +$('dz').value, g0 = ZZ[k], L = 10 ** +$('dl').value, W = 760, H = 300, bump = u => { const a = u; return Math.abs(a) < 1 ? Math.exp(-1 / (1 - a * a)) : 0; }, M = 200, ch = xi => { let s = 0; for (let i = 0; i < M; i++){ const u = -1 + (i + .5) * 2 / M; s += bump(u) * Math.cos(xi * u); } return s * 2 / M; }, c0 = ch(0), Kf = t => (ch(L * (t - g0)) + ch(L * (t + g0))) / (2 * c0);
  const X = t => 40 + 680 * t / 105, Y = v => 230 - 190 * v; let g = `<line x1="40" x2="720" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/>`, P = []; for (let i = 0; i <= 1400; i++){ const t = 105 * i / 1400; P.push([t, Kf(t)]); } g += `<path d="${line(P, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.5"/>`;
  let rest = 0; ZZ.forEach((y, i) => { const v = Kf(y); if (i !== k) rest += v * v; g += `<line x1="${f1(X(y))}" x2="${f1(X(y))}" y1="${Y(0)}" y2="${f1(Y(v))}" stroke="var(--s2)" stroke-width="3"/>`; });
  svg('den', W, H, 'the transform of a wide window concentrating on one zero', g + txt(X(g0), Y(0) + 24, 'γ', 'text-anchor="middle"'));
  kv('denf', [['L', num(L, 4)], ['coordinate at the chosen zero', num(Kf(g0), 4)], ['sum of squares at the other 29', num(rest, 6)]]); }

function drawTr(){ const t = +$('tt').value, W = 760, H = 330, f = u => { const a = (u - .1) / .12; return Math.abs(a) < 1 ? Math.exp(-1 / (1 - a * a)) * (1 + .8 * a) : 0; }, M = 1200, X1 = u => 30 + 250 * (u + 2) / 4, Y1 = v => 250 - 150 * v; let g = `<line x1="30" x2="280" y1="250" y2="250" stroke="var(--line)"/>`, P = [];
  for (let i = 0; i <= 300; i++){ const u = -2 + 4 * i / 300; P.push([u, f(u - t)]); } g += `<path d="${line(P, X1, Y1)}" fill="none" stroke="var(--s1)" stroke-width="2"/>` + txt(155, 285, 'f slid by t', 'text-anchor="middle"');
  ZZ.slice(0, 10).forEach((y, i) => { let re = 0, im = 0; for (let j = 0; j < M; j++){ const w = -2 + (j + .5) * 4 / M, v = f(w - t); re += v * Math.cos(y * w); im += v * Math.sin(y * w); } re *= 4 / M; im *= 4 / M; const mod = Math.hypot(re, im) || 1;
    const cx = 330 + 44 * (i % 5) * 2, cy = i < 5 ? 95 : 230, s = 36 / mod; g += `<circle cx="${cx}" cy="${cy}" r="40" fill="none" stroke="var(--line)"/><line x1="${cx}" y1="${cy}" x2="${f1(cx + s * re)}" y2="${f1(cy - s * im)}" stroke="var(--s2)" stroke-width="2.5"/><circle cx="${f1(cx + s * re)}" cy="${f1(cy - s * im)}" r="3" fill="var(--s2)"/>` + txt(cx, cy + 56, 'γ = ' + num(y, 1), 'text-anchor="middle"'); });
  svg('tr', W, H, 'a bump slid along the line and its coordinates at the zeros turning', g); }

function drawGeo(){ const sk = +$('gs').value, w = +$('gw').value, f = u => { const a = u / w; return Math.abs(a) < 1 ? Math.exp(-1 / (1 - a * a)) * (1 + sk * a) : 0; }, M = 400, G = t => { let s = 0; for (let i = 0; i < M; i++){ const u = -w + (i + .5) * 2 * w / M; s += f(u) * f(u - t); } return s * 2 * w / M; };
  const W = 760, H = 380, X = t => 380 + 340 * t / 3.4, Y1 = v => 110 - 70 * v, g0 = G(0), Y2 = v => 320 - 120 * v / g0; let gg = `<line x1="40" x2="720" y1="110" y2="110" stroke="var(--line)"/><line x1="40" x2="720" y1="320" y2="320" stroke="var(--line)"/>`, P = [], Q = [];
  for (let i = 0; i <= 400; i++){ const t = -3.4 + 6.8 * i / 400; P.push([t, f(t)]); Q.push([t, G(t)]); } gg += `<path d="${line(P, X, Y1)}" fill="none" stroke="var(--s1)" stroke-width="2"/><path d="${line(Q, X, Y2)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`;
  const mang = n => { for (let p = 2; p * p <= n; p++) if (n % p === 0){ while (n % p === 0) n /= p; return n === 1 ? Math.log(p) : 0; } return n > 1 ? Math.log(n) : 0; };
  for (let n = 2; Math.log(n) < 3.4; n++){ const L = mang(n); if (!L) continue; const x = Math.log(n), v = L / Math.sqrt(n) * G(x); [x, -x].forEach(z => { gg += `<line x1="${f1(X(z))}" x2="${f1(X(z))}" y1="320" y2="${f1(Y2(v))}" stroke="var(--s2)" stroke-width="2.5" data-tip="n = ${n}"/>`; }); if (n < 12) gg += txt(X(x), 342, n, 'text-anchor="middle"'); }
  gg += txt(40, 30, 'f, not even') + txt(40, 178, 'its overlap g(t) = ∫ f(s) f(s − t) ds') + txt(720, 362, 't', 'text-anchor="end"'); svg('geo', W, H, 'a test function, its overlap with itself, and where the primes read it', gg); }

const run = (id, to, f) => { const e = $(id); let t0; const go = t => { t0 = t0 || t; const u = Math.min(1, (t - t0) / 2600); e.value = u * to; f(); if (u < 1) requestAnimationFrame(go); }; requestAnimationFrame(go); };
$('ox').addEventListener('input', drawOne); ['gs', 'gw'].forEach(i => $(i).addEventListener('input', drawGeo)); $('tt').addEventListener('input', drawTr); ['dz', 'dl'].forEach(i => $(i).addEventListener('input', drawDen)); ['ew', 'et'].forEach(i => $(i).addEventListener('input', drawEig)); $('nt').addEventListener('input', drawNotes); $('ngo').addEventListener('click', () => run('nt', 3, drawNotes));
$('lt').addEventListener('input', drawOver); $('zn').addEventListener('input', drawZer); $('lgo').addEventListener('click', () => { const e = $('lt'); let t0; const go = t => { t0 = t0 || t; const u = Math.min(1, (t - t0) / 20000); e.value = 60 * u; drawOver(); if (u < 1) requestAnimationFrame(go); }; requestAnimationFrame(go); });
['fp', 'ft'].forEach(i => $(i).addEventListener('input', drawComb)); ['gp', 'gt'].forEach(i => $(i).addEventListener('input', drawLeg)); $('hs').addEventListener('change', drawDials); $('cp').addEventListener('input', drawHub);
$('fgo').addEventListener('click', () => run('ft', 1, drawComb)); $('ggo').addEventListener('click', () => run('gt', 2, drawLeg));
drawComb(); drawLeg(); drawDials(); drawHub(); drawOver(); drawZer(); drawNotes(); drawOne(); drawEig(); drawDen(); drawTr(); drawGeo();
'''


def main():
    B = lambda f, h: N.block(N.path_of(M + f), h)
    code = {'__FLOW__': B('Scaling', 'def flow'), '__GEN__': B('Scaling', 'def gen'), '__CL__': B('Scaling', 'def Closed'), '__CI__': N.statement(N.path_of(M + 'Scaling'), 'theorem closed_iff'), '__MAP__': B('Map', 'def map')}
    N.build('themap', 'The map between two geometries', CITED, BODY, SCRIPT, [('q-s', 'The question'), ('flow-s', 'The flow'), ('map-s', 'The map'), ('leg-s', 'A leg is one turn'), ('line-s', 'The line'), ('zero-s', 'The zeros'), ('note-s', 'The notes'), ('one-s', 'One space'), ('eig-s', 'Eigenvalues'), ('den-s', 'Dense'), ('tr-s', 'Translation'), ('geo-s', 'Geometric side'), ('both-s', 'Both sides'), ('con-s', 'What it connects'),
            ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
