#!/usr/bin/env python3
"""scripts/arkanihamedview.py — write dag/viewer/arkanihamed.html: Arkani-Hamed's work, paper by paper, against the tree.

The word of a block of zeros is Tom's "Wire it" of the same day. Tom 2026-12-28: "should we dig in deep into Nima's work and do a through deep dive page on the viewer and start to link more stuff", "you need to read
nima's important work in full", "lets get the important one and work we can come back to the other ones later". Ten papers were read whole that day; the
readings are literature/papers/arkanihamed_reading_notes.md, with the list of the ones not read yet. The shapes themselves are drawn on amplituhedron.html.
The five figures are computed in the page and each is checked there against the theorem it shows. The frame, the reading of the Lean and the check of the
axioms are scripts/notepage.py; the words for how a paper and a theorem meet are scripts/overlaptable.py's. Run from the repo root with /usr/bin/python3;
`--axioms` asks Lean again."""
import html
import notepage as N
import overlaptable as O
from dec25view import need

W = N.W
JOIN = 'Dec28/ArkaniHamed/ArkaniHamedJoin'
PG = 'Dec25/PositiveGeometry/'
CITED = [(JOIN, ['height_eq', 'helicity_is_index', 'oneLoop_line', 'oneLoop_poles', 'halfTime', 'born', 'half_split', 'full_odd', 'pentagon_u',
                 'frieze_rule', 'golden_u']),
         ('Dec28/ArkaniHamed/FlipCount', ['flips_le', 'le_flips', 'mem_closure_posMinors', 'flips_two', 'flips_four', 'amplituhedron_flips_two', 'amplituhedron_flips_four', 'plane_bracket',
                                          'hypotheses_met']),
         ('Dec28/ArkaniHamed/BlockFlips', ['block_flips_two', 'block_flips_four', 'linePoly_orth', 'block_roots', 'block_word', 'block_same_point', 'word_met']), ('Dec28/ArkaniHamed/BlockIndex', ['block_index']),
         ('Dec28/ArkaniHamed/BlockFlipsFour', ['radau4_roots', 'block_roots4', 'block_word4', 'word_met4']),
         ('Dec28/ArkaniHamed/RadauNodes', ['no_nonneg_factor', 'orth_between', 'quadrature']),
         ('Dec29/ThroatNodes/ThroatNodes', ['iteratedDeriv_throat', 'cut_tower_gauss', 'throat_point', 'throat_flips']),
         ('Dec29/ThroatNodes/GaussianMoments', ['gaussian_moments', 'gaussian_point']), ('Dec29/ThroatNodes/PlancherelN', ['throatN_spectral_exp']),
         ('Dec29/ThroatNodes/AllRankMoments', ['allrank_moments']), ('Dec29/ThroatNodes/ThroatCodes', ['throat_leader_nine', 'throat_leader_twentyfive']), ('Dec27/SyntheticRR/BlockAmplituhedron', ['block_mem_amplituhedron']),
         ('Dec28/ArkaniHamed/HelicityIndex', ['amplituhedron_index', 'mem_amplituhedron_index']), ('Dec28/ArkaniHamed/LoopLight', ['loop_eq_interval', 'loops_meet_iff']), (PG + 'LensSturm', ['chain_index_heights']), (PG + 'LensIndex', ['tri_index_one']), (PG + 'LensLaps', ['lap_index']),
         (PG + 'Amplituhedron', ['finrank_of_mem', 'bracket_four_nonneg', 'form_eq']), (PG + 'PenroseLightCone', ['bracket_eq_interval', 'positive_never_light', 'amp_eq_interval']),
         (PG + 'Wavefunction', ['residue_tendsto']), (PG + 'Cosmohedron', ['cosmohedron_eq_convexHull', 'cosmohedron_faces']),
         (PG + 'AssociahedronHecke', ['faces_weight_eq_moment', 'tori_eq_moment']), (PG + 'PenroseLenses', ['exists_unique_tri']),
         ('Dec27/SyntheticRR/BCFWFour', ['bcfw_eq']), ('Dec27/SyntheticRR/PositiveFour', ['canonical4_pos']),
         ('Dec28/DensityFabric/GibbsDensity', ['density_zero_split', 'minima_hasProd']), ('Dec28/DensityFabric/DoublingDefect', ['purity_eq_coth']),
         ('Dec14/DoubleCopy/DoubleCopy', ['gravity_vacuum', 'gravity_matter']),
         ('Dec26/GrassmannCluster/Triality', ['gr36_star']), ('Dec26/GrassmannCluster/GrassmannE8', ['gr47_typeE6', 'gr38_typeE8'])]

# title, authors and year, arXiv, rows (where, what it says, theorems, relation, difference), what it comes to
PAPERS = [
    ('The Amplituhedron', 'with Trnka, 2013', '1312.2007', [
        ('(3.8)', 'the planes Y = C · Z', ['finrank_of_mem'], 'same', 'the same definition, for every k and m; the form for planes is not defined'),
        ('(4.5)', 'the poles sit on the boundary', ['bracket_four_nonneg'], 'same', 'for m = 4'),
        ('(5.2)', 'cutting it up for k = 1, m = 4', ['bcfw_eq', 'canonical4_pos'], 'obj', 'the tree proves the sum and its sign at moment points'),
        ('§10', 'one loop, k = 0', ['oneLoop_line', 'oneLoop_poles'], 'same', 'it is the tree’s own definition at k = 2, m = 2'),
        ('(12.3)', 'four particles, any number of loops', ['loop_eq_interval', 'loops_meet_iff'], 'obj', 'the condition on a pair is the sign of an interval; the form is not in the tree')],
     'The shape is in Lean with its dimension and its walls. That its form gives the amplitudes of N = 4 Yang–Mills is called a conjecture in the paper, with many checks. Nothing in the tree bears on it.'),
    ('Unwinding the Amplituhedron in Binary', 'with Thomas and Trnka, 2017', '1704.05069', [
        ('(5.6), §5.4', 'for m = 2 every point of the shape has k sign flips', ['flips_two', 'amplituhedron_flips_two'], 'same', 'by another proof'),
        ('(5.13), §5.4', 'the same for m = 4, the physical case', ['flips_four', 'amplituhedron_flips_four'], 'same', ''),
        ('(5.20)', 'positive data allow no more than k flips', ['flips_le'], 'same', ''),
        ('(5.6)', 'the flips are k', ['height_eq', 'amplituhedron_index'], 'obj', 'the tree also counts them as negative squares of a chain of lenses, for m = 2'),
        ('§5', '“The Amplituhedron As Binary Code”: seen through one of its points, the shape is a row of signs', ['block_flips_two', 'block_word', 'block_word4'], 'obj', 'at zeros of L-functions, where each flip marks a root, for m = 2 and m = 4'),
        ('§5', 'the same code at a point made from a measure', ['throat_point', 'throat_flips'], 'obj', 'the point of the throat’s Gamma measure |Γ(n/4 + it/2)|², from the Gauss nodes of its tower'),
        ('p. 26', 'one loop is an m = 2 tree shape', ['oneLoop_line'], 'same', 'at k = 0')],
     'This is where the two bodies of work touch most directly. That every point of the shape has the right flips, wherever none of its brackets is zero, is now a theorem on both sides. The paper left the converse open; for m = 2 it has since been proved (Parisi, Sherman-Bennett and Williams, 2021), and it is not in the tree.'),
    ('Cosmological Polytopes and the Wavefunction of the Universe', 'with Benincasa and Postnikov, 2017', '1709.02813', [
        ('(2.41)', 'cut every edge, add, divide by the energy', ['residue_tendsto'], 'same', 'the tree takes this as the definition'),
        ('(2.16), §3.3', 'the amplitude is the residue at zero energy', ['residue_tendsto'], 'same', 'for tree diagrams, when no nested piece has energy zero'),
        ('(2.16)', 'the propagator', ['amp_eq_interval'], 'obj', 'one over twice an interval of space-time')],
     'The recursion and the residue are theorems here. The polytope they come from, a triangle glued in for every edge, is not in the tree, and with it the reason why the residue is a single product.'),
    ('Cosmological Polytopes and the Emergence of Time(s)', 'with Figueiredo, Glew and Vazão, 30 November 2026', '2611.41424', [
        ('(12)–(15)', 'the volume of the dual cone is the integral over time', [], 'computed', 'checked by hand for two sites'),
        ('(21)', 'the smallest edge time gives the cutting recursion', ['residue_tendsto'], 'same', 'the same recursion as above'),
        ('p. 6', 'the cosmohedron’s form is not the wavefunction', ['cosmohedron_faces'], 'obj', 'this corrected an item on our list')],
     'Time appears when the edges are integrated first; integrate the vertices first and a second time appears, on the edges. For one diagram this is a finite integral, and a good next theorem.'),
    ('Cosmohedra', 'with Figueiredo and Vazão, 2024', '2412.19881', [
        ('(17), (20)–(25)', 'the shape and its faces', ['cosmohedron_eq_convexHull', 'cosmohedron_faces'], 'sup', 'proved for one choice of the constants, by another argument'),
        ('(34)–(35)', 'the wavefunction from a blown-up shape', [], 'computed', 'a recipe the paper checks at 5 and 6 points')],
     'The recipe gives each face two poles instead of one and keeps only the terms with simple poles. The authors ask what it means. That is the open statement, and it is finite for each polygon.'),
    ('Correlators are simpler than wavefunctions', 'with Glew and Vazão, 2025', '2512.23795', [
        ('(3)–(4)', 'half of time against all of time', ['halfTime', 'born'], 'analogy', 'their time is continuous and has many sites; ours is one mode at whole times'),
        ('(33)', 'the next term after a pole is zero', ['half_split', 'full_odd'], 'analogy', 'the same reason, oddness in time, for one mode')],
     'For one prime the two sums are old friends: Euler’s factor and the density on the density page.'),
    ('Hidden zeros and the unity of colored scalars, pions and gluons', 'with Cao, Dong, Figueiredo and He, 2023', '2312.16282', [
        ('(2.4)', 'the kinematic mesh', ['frieze_rule'], 'analogy', 'Conway and Coxeter’s rule is the same relation with products in place of sums'),
        ('(6.2)–(6.3)', 'the u variables', ['pentagon_u', 'golden_u'], 'sub', 'the pentagon only'),
        ('(3.8)', 'where the amplitude vanishes, and how it splits nearby', [], 'computed', '')],
     'One function gives scalars, pions and gluons, by one shift. The zeros come from an associahedron falling flat. The tree has the faces of that associahedron and not this realization of it.'),
    ('Binary Geometries, Generalized Particles and Strings, and Cluster Algebras', 'with He, Lam and Thomas, 2019', '1912.11764', [
        ('(3), (6)', 'the u equations and cross-ratios', ['pentagon_u', 'frieze_rule', 'exists_unique_tri'], 'sub', 'on whole-number points, one for each cubic diagram'),
        ('types D, E', 'one space for each Dynkin diagram', ['gr36_star', 'gr47_typeE6', 'gr38_typeE8'], 'obj', 'the tree finds D₄, E₆ and E₈ in the Grassmannians of 6, 7 and 8 particles'),
        ('§VI', 'points over a finite field', ['tori_eq_moment', 'faces_weight_eq_moment'], 'obj', 'a different space with the same faces: q² + 3q + 1 against (q − 2)(q − 3) at the pentagon')],
     'Both sides count points over finite fields on spaces built from the associahedron, and the spaces are not the same.'),
    ('Kerr Black Holes as Elementary Particles', 'with Huang and O’Connell, 2019', '1906.10100', [
        ('(35)', 'gravity doubles the rapidity', ['gravity_vacuum'], 'obj', 'the same identity on the vacuum of a Hecke step'),
        ('(35)', 'and leaves the spin factor alone', ['gravity_matter'], 'analogy', 'the tree’s step doubles an angle, which has not been shown to be a spin')],
     'The match holds for a hole that does not turn. With spin the tree has nothing to set against the paper’s rule, so the double copy here is a statement about rapidity only.'),
    ('The String Landscape, Black Holes and Gravity as the Weakest Force', 'with Motl, Nicolis and Vafa, 2006', 'hep-th/0601001', [
        ('(19)', 'some charged state is lighter than its charge', [], 'computed', 'a conjecture')],
     'In the string example the light state is a root of an even self-dual lattice. The tree has such lattices and counts their roots, and does not have the physics that turns one into the other.')]

LATER = ('the positive Grassmannian (1212.5605), the EFT-hedron (2012.15849), scaffolded gluons (2401.00041), all-loop counting (2309.15913, 2311.09284), massive spins (1709.04891), the geometry of conformal field '
         'theory (1812.07739) and the cosmological bootstrap (1811.00024)')


def papers():
    out = []
    for i, (title, who, arx, rows, comes) in enumerate(PAPERS):
        tr = ''.join(f'<tr><td>{html.escape(eq)}</td><td>{says}</td><td>{", ".join("{{" + n + "}}" for n in ns) or "·"}</td><td><span class="rel {O.REL[rel][1]}">{"not a Lean statement" if rel == "computed" else O.REL[rel][0]}</span> '
                     f'{diff}</td></tr>' for eq, says, ns, rel, diff in rows)
        out.append(f'<details class="pp"{" open" if i < 2 else ""}><summary>{title} <span>{who}, <a href="https://arxiv.org/abs/{arx}">arXiv:{arx}</a></span></summary>'
                   f'<table class="ov"><tr><th>Paper</th><th>What it says</th><th>The tree</th><th>How they meet</th></tr>{tr}</table><p class="lede going">{comes}</p></details>')
    return ''.join(out)


BODY = r'''
<style>#loopa,#loopb{touch-action:none;user-select:none} #loopa circle,#loopb circle{cursor:grab}</style>
<section>
  <h2>One question, asked five times</h2>
  <p class="lede">When particles collide, or when the early universe leaves its pattern on the sky, physicists compute the answer by following everything through space and time. Nima Arkani-Hamed's question is whether the answer can be had without that: find a shape, defined with no mention of space or time, whose
  form is the physics. He and his co-authors have asked it of gluons (the amplituhedron), of scalars, pions and gluons together (the associahedron and the variables of string theory), of cosmology (the cosmological polytope and the cosmohedron), of the constraints on any theory at low energy (the EFT-hedron), and of
  spinning black holes.</p>
  <p class="lede">Ten of the papers were read from the first page to the last for this page, and set against the Lean. The shapes are drawn on <a href="amplituhedron.html">the amplituhedron page</a>. Here is where his statements and ours turn out to be about the same thing, where they only look alike, and where the match stops.</p>
  <p class="not"><b>None of this proves that a shape gives the amplitudes of a physical theory.</b> The joins below are theorems about the mathematics on both sides.</p>
</section>

<section id="flip-s">
  <h2>His k is a count of negative squares</h2>
  <p class="lede">The amplituhedron comes in sectors, numbered by k: how many gluons are of the other hand, beyond the first two. In 2017 he, Thomas and Trnka found that for the simplest family (m = 2) you can read k off a row of signs. Project the data to the plane, so that each particle is an arrow and each arrow is turned the
  same way from the one before. Take the area between the first arrow and each of the others in turn. The number of times that area changes sign is k.</p>
  <p class="lede">For the tree's own amplituhedron this is a theorem: exactly k, at every point where none of the areas is zero ({{flips_two}}), and the same in the physical case, m = 4 ({{flips_four}}). No more than k, because positive data allow no more ({{flips_le}}). No fewer, because the row of areas is at right
  angles to every row of C ({{le_flips}}). That is for the inside of the shape; every other point is a limit of points inside ({{mem_closure_posMinors}}).</p>
  <p class="lede">Scale the arrows and the same row of areas is the height of a ray of light passing through lenses, one lens for each arrow in between ({{height_eq}}). The tree had already counted how often such a ray crosses the axis: it is the number of negative squares of the lenses' quadratic form
  ({{chain_index_heights}}, {{helicity_is_index}}). So k, which was the size of the table C, is a Morse index ({{amplituhedron_index}}). The picture is a random point Y = C · Z of the shape, seen in the plane ({{plane_bracket}}).</p>
  <div class="controls"><label for="fn">particles</label> <input id="fn" type="range" min="4" max="9" value="7"> <span id="fnv" class="mono"></span> <label for="fk">k</label> <input id="fk" type="range" min="0" max="5" value="2"> <span id="fkv" class="mono"></span> <button class="btn" id="fr" type="button">draw again</button></div>
  <div class="two"><div class="chart"><div id="arrows"></div><div class="cap">A point of the shape: its particles as arrows, in order</div></div><div class="chart"><div id="ray"></div></div></div>
  <div class="card" id="flipt" style="overflow-x:auto"></div>
  <p class="lede">The row of lenses of a triangulated polygon, once round, has exactly one negative square ({{tri_index_one}}), and m times round it has m ({{lap_index}}).</p>
</section>

<section id="word-s">
  <h2>The amplituhedron as binary code, on the zeros</h2>
  <p class="lede">“The Amplituhedron As Binary Code” is the title of section 5 of the paper of 2017. Look at the shape through one of its points and everything else falls on a line: what is left is a row of signs, a word in two letters, with a one wherever the sign flips. Where no sign is missing, the word has k ones.</p>
  <p class="lede">The tree has points of this shape made from zeros of L-functions. Take some zeros in order, weigh each by how strongly a window sees it, and the sums of the weights times powers of the heights are a point Y ({{block_mem_amplituhedron}}). The weights are never negative because the zeros are on the critical line. So the word of
  the zeros has exactly k ones too, for a window that sees at least k of the zeros and wherever no term of the row is zero ({{block_flips_two}}; for m = 4, {{block_flips_four}}).</p>
  <p class="lede">Here the ones can be read, when the window sees every zero that was taken. Slide the second point along the line and the row of signs becomes one polynomial, at right angles to all the lower powers ({{linePoly_orth}}). It has k + 1 roots, all real and all different: the first zero, and k others. Between any two of them there is a zero of the L-functions ({{block_roots}}).
  <b>A one in the word marks a gap between neighbouring zeros that holds a root, and a nought a gap that does not</b> ({{block_word}}), as long as no zero after the first is itself a root.</p>
  <p class="lede">And the roots are enough. Give the k + 1 of them the right positive weights, throw all the zeros away, and the point Y is the same ({{block_same_point}}).</p>
  <p class="lede">The same holds in the physical case, m = 4, where the shape is seen through three of its points. Now <span class="mono">x ↦ ⟨Y Z₀ Z₁ Z₂ Z(x)⟩</span> vanishes at the first three zeros and at k more roots. These are again real and different, all after the fourth zero, with a zero between any two
  ({{radau4_roots}}, {{block_roots4}}), and <b>a one in the word of ⟨Y Z₀ Z₁ Z₂ Zⱼ⟩ marks a gap that holds one of them</b> ({{block_word4}}). With five zeros and k = 1 the condition on the later zeros always holds, because the one free root lies strictly between the last two zeros ({{word_met4}} shows an example). The k + 3 roots
  give back Y here too, in the figure, but the weight at the second zero is sometimes negative, and none of that is in Lean.</p>
  <div class="controls"><label for="wn">zeros of ζ</label> <input id="wn" type="range" min="4" max="10" value="9"> <span id="wnv" class="mono"></span> <label for="wk">k</label> <input id="wk" type="range" min="0" max="5" value="3"> <span id="wkv" class="mono"></span> <button class="btn" id="wm2" type="button">m = 2</button> <button class="btn" id="wm4" type="button">m = 4</button> <button class="btn" id="wr" type="button">other weights</button></div>
  <div class="card" id="wordp" style="overflow-x:auto"></div>
  <div class="card" id="wordt" style="overflow-x:auto"></div>
  <p class="note">The heights are the first zeros of ζ. The weights are drawn at random here; in the theorems they are the window's. The grey bands mark the zeros the shape is seen through. The free roots are the eigenvalues of a k × k matrix built from the zeros and weights, and the word is read from determinants, so the two are found separately.</p>
  <p class="not"><b>This says nothing new about where the zeros are.</b> That they are on the line goes in at the start. The roots are Radau's points of 1880, and that such roots lie between the nodes is Chebyshev's, Markov's and Stieltjes's. What is joined is that they are the letters of his word.</p>
</section>

<section id="throat-s">
  <h2>The throat is a point of the shape</h2>
  <p class="lede">The points above are made from zeros. Here is one made from a measure, the throat of the Kerr factor. The tree has a Jacobi tower, the
  three-term recurrence b<sub>m</sub> = √(m(m − 1 + n/2)) of rank n, whose evolution converges to the throat (1/√cosh u)<sup>n</sup>. Its moments ⟨e₀, Jʲ e₀⟩ are the
  throat's derivatives at zero up to powers of i, read off the tower's coherent state with no integral ({{iteratedDeriv_throat}}). Cut at level N, the tower has N + 1
  distinct eigenvalues with positive weights, and they reproduce every moment up to 2N + 1: they are the throat's Gauss nodes ({{cut_tower_gauss}}).</p>
  <p class="lede">Use those nodes and weights as above, in place of the zeros and the window's weights. The point Y = C · Z then has the throat's moments as its
  entries, a Hankel matrix that is the same for every cut deep enough ({{throat_point}}). Its row of signs along the moment curve through the nodes has exactly
  k flips, wherever none of its terms is zero ({{throat_flips}}). And the moments are those of the Kerr factor's Gamma measure on the critical line: at rank 2,
  of |Γ(½ + it/2)|² ({{gaussian_moments}}, {{gaussian_point}}); at every rank, of |Γ(n/4 + it/2)|², by the rank-n Plancherel identity ({{throatN_spectral_exp}},
  {{allrank_moments}}). <b>So the Gamma measure of the Kerr factor is a positive point of the amplituhedron, and its binary code reads k.</b></p>
  <p class="lede">The code is a code. Read the flips as a word over F₂: on the amplituhedron page that word space is tiled by the Hamming code at 8 brackets and by the
  Golay code at 24, and every point with few flips reads a coset leader. The throat's point is such a point. With the 9 Gauss nodes of the tower cut at
  level 8 and k ≤ 1, and wherever no bracket is zero, the only Hamming word within one flip of its word is 0 ({{throat_leader_nine}}); with 25 nodes and k ≤ 3, the only Golay word within
  three flips is 0 ({{throat_leader_twentyfive}}). The node counts are where the codes tile, at every rank; they are not the ranks.</p>
  <div class="controls"><label for="tn">rank n</label> <select id="tn"><option>1</option><option selected>2</option><option>3</option><option>4</option><option>8</option><option>16</option><option>24</option></select>
    <label for="tk">k</label> <input id="tk" type="range" min="0" max="4" value="2"> <span id="tkv" class="mono"></span>
    <label for="tK">K + 2 nodes, K =</label> <input id="tK" type="range" min="2" max="9" value="6"> <span id="tKv" class="mono"></span></div>
  <div class="card" id="throatp" style="overflow-x:auto"></div>
  <div class="card" id="throatt" style="overflow-x:auto"></div>
  <p class="note">Computed in the page: the nodes and weights by diagonalizing the tower cut at N = K + 1, the point Y = C · Z from them, the moments by the tower's
  own recursion, the row of signs from (k + 2) × (k + 2) determinants (with the nodes scaled to [−1, 1], which leaves every sign alone). The check turns red if
  an entry of Y differs from the tower's moment or the flips differ from k.</p>
  <p class="not"><b>This is not an amplitude.</b> It says that one measure, the throat's, gives a point of the shape whose code is the sector k. Which point of the
  shape a physical process picks is not in the tree.</p>
</section>

<section id="loop-s">
  <h2>Loops are points of space-time</h2>
  <p class="lede">The amplituhedron page used to say that everything in the tree is for tree diagrams. That was wrong. With one loop and k = 0 the shape is a set of lines in twistor space, and it is the tree's own definition with k = 2 and m = 2: every point of it is a line ({{oneLoop_line}}), and the loop's poles are
  its walls ({{oneLoop_poles}}).</p>
  <p class="lede">For four particles the paper goes to any number of loops. Each loop is four positive numbers x, y, z, w, and every pair of loops has to satisfy one inequality. That inequality is the sign of the interval between two points of a space-time with two times ({{loop_eq_interval}}), and it fails first where one
  light ray joins them ({{loops_meet_iff}}). So a point of that shape is a set of events, one for each loop, no two of them on each other's light cone and all on the same side. Drag the loops:</p>
  <div class="two"><div class="chart"><div id="loopa"></div><div class="cap">x across, y up</div></div><div class="chart"><div id="loopb"></div><div class="cap">z across, w up</div></div></div>
  <div class="card" id="loopt" style="overflow-x:auto"></div>
</section>

<section id="time-s">
  <h2>Half of time, and all of it</h2>
  <p class="lede">The wavefunction of the universe adds up everything that happened before now. What is measured, a correlation, adds up over all of time. In 2025 he, Glew and Vazão showed that the second is simpler, and why: all of time looks the same forwards and backwards, so after each pole the next term is missing.</p>
  <p class="lede">Take a single mode of a prime p, at whole times. Half of time gives 1/(1 − p<sup>−s</sup>), Euler's factor ({{halfTime}}). All of time gives the density at that prime, and the density is the square of the first, as in Born's rule, times 1 − p<sup>−2σ</sup> ({{born}}, {{density_zero_split}}). The first has
  the constant ½ after its pole, the second has none ({{half_split}}, {{full_odd}}).</p>
  <div class="controls"><label for="tp">prime</label> <select id="tp"><option>2</option><option>3</option><option>5</option><option>7</option><option>11</option><option>13</option></select> <label for="tt">angle</label> <input id="tt" type="range" min="0" max="3.14" step="0.01" value="1.1"> <span id="ttv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="pole"></div><div class="key"><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s1)"/></svg>half of time</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s2)"/></svg>all of time, halved</span></div><div class="cap">What is left when the pole 1/E is taken away</div></div><div class="card" id="timet"></div></div>
  <p class="lede">The factors 1 − p<sup>−2σ</sup> multiply, over all the primes, to 1/ζ(2σ) for σ &gt; ½ ({{minima_hasProd}}). This is an analogy with his statement and not a case of it: his diagrams have many sites and continuous time.</p>
</section>

<section id="u-s">
  <h2>Every cubic diagram is a point of the string's space</h2>
  <p class="lede">The tree amplitudes of string theory are integrals over a space of n points on a line. He and his co-authors describe it by one variable u for each diagonal of a polygon, with one equation each: u plus the product of the u's of all the diagonals that cross it is 1. For the pentagon the equation is one
  relation among areas ({{pentagon_u}}).</p>
  <p class="lede">Cut the polygon into triangles, which is a cubic diagram. Conway and Coxeter's rule then fills in a whole number for every diagonal ({{frieze_rule}}), and these are exactly the whole points of the positive Grassmannian whose side minors are all 1 ({{exists_unique_tri}}). They put a rational point inside the string's space: each u is 1 less one over
  a product of two of the numbers. For the regular pentagon all five u's are equal, and equal to 1/φ ({{golden_u}}).</p>
  <div class="controls"><label for="un">sides</label> <input id="un" type="range" min="5" max="8" value="6"> <span id="unv" class="mono"></span> <button class="btn" id="ut" type="button">another triangulation</button> <button class="btn" id="ur" type="button">regular polygon</button></div>
  <div class="two"><div class="chart"><div id="upoly"></div><div class="cap">The cuts of the triangulation are in blue</div></div><div class="card" id="utab" style="overflow-x:auto"></div></div>
</section>

<section id="kerr-s">
  <h2>Where the match stops: a hole that turns</h2>
  <p class="lede">In 2019 he, Huang and O'Connell derived the pull of a spinning black hole from particle amplitudes. A charge and a mass differ by one step: for gravity the rapidity is doubled. The tree's step of a Hecke operator does the same to the vacuum: q² + 1 = 2q cosh 2η ({{gravity_vacuum}}). That much agrees.</p>
  <p class="lede">With spin the match stops. In the paper the spin enters as a separate factor, and doubling the rapidity leaves it as it was. The tree's step has no such factor. What it has besides the rapidity is the angle of matter, and that it doubles too ({{gravity_matter}}). Nothing here says that this angle is his spin, and if it were the two
  rules would differ. So our double copy is about rapidity, and should not be quoted for a hole that turns.</p>
</section>

<section id="papers-s">
  <h2>Paper by paper</h2>
  <p class="lede">Each row is a statement of the paper, the theorem of the tree that meets it, and how. Equation numbers are the arXiv version's. The notes are in <a class="mono" href="../../literature/papers/arkanihamed_reading_notes.md">arkanihamed_reading_notes.md</a>.</p>
  __PAPERS__
  <p class="note">Not read yet, only their abstracts: __LATER__. He has about 150 papers on arXiv. The earlier ones on extra dimensions, supersymmetry and the Higgs are not covered here.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The converse of the count.</b> That neighbouring areas above zero and k flips put a point in the amplituhedron. The paper of 2017 leaves it open. For m = 2 it has since been proved by Parisi, Sherman-Bennett and Williams (<a href="https://arxiv.org/abs/2104.08254">arXiv:2104.08254</a>). It is not in the tree.</li>
    <li><b>The walls.</b> The count is for points where none of the areas in the row is zero. For m = 4 there is the count and no chain of lenses. On the zeros: whether a later zero is ever one of the roots.</li>
    <li><b>Time from the polytope.</b> For one tree diagram: the integral over the dual cone equals the wavefunction the tree defines. It is a finite statement, and the letter of November gives the argument.</li>
    <li><b>The wavefunction from the cosmohedron.</b> The recipe with two poles for each face, for every polygon. Our list had asked for the wavefunction as the cosmohedron's own form, and the authors say it is not.</li>
    <li><b>The u equations for every polygon.</b> Only the pentagon's is proved here. The figure above checks the others up to eight sides by arithmetic.</li>
    <li><b>The amplitudes.</b> No part of the link from any of these shapes to a theory of particles, beyond the wavefunction's residue ({{residue_tendsto}}).</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Arkani-Hamed page (scripts/arkanihamedview.py)
const sg = x => x > 0 ? '+' : '−', f3 = x => (x < 0 ? '−' : '') + Math.abs(x).toFixed(3);
function detN(M){ const A = M.map(r => r.slice()), n = A.length; let d = 1; for (let i = 0; i < n; i++){ let p = i; for (let r = i + 1; r < n; r++) if (Math.abs(A[r][i]) > Math.abs(A[p][i])) p = r; if (A[p][i] === 0) return 0; if (p !== i){ [A[p], A[i]] = [A[i], A[p]]; d = -d; } d *= A[i][i]; for (let r = i + 1; r < n; r++){ const f = A[r][i] / A[i][i]; for (let c = i; c < n; c++) A[r][c] -= f * A[i][c]; } } return d; }
// eigenvalues of a symmetric matrix by Jacobi's rotations: the count of negative squares, without using the ray
function eig(M){ const A = M.map(r => r.slice()), n = A.length; for (let s = 0; s < 80; s++){ let off = 0; for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ off += A[p][q] ** 2; if (Math.abs(A[p][q]) < 1e-15) continue; const t0 = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(t0 || 1) / (Math.abs(t0) + Math.sqrt(t0 * t0 + 1)), c = 1 / Math.sqrt(t * t + 1), u = t * c; for (let k = 0; k < n; k++){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - u * b; A[k][q] = u * a + c * b; } for (let k = 0; k < n; k++){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - u * b; A[q][k] = u * a + c * b; } } if (off < 1e-24) break; } return A.map((r, i) => r[i]); }

// ---- 1. sign flips at a random point Y = C · Z: C and Z on a moment curve, then neighbouring columns added to each other, which keeps every ordered minor positive
let ARR = null, TRY = null; const dot = (u, v) => u.reduce((t, x, i) => t + x * v[i], 0);
function gs(M){ const R = []; M.forEach(v => { let u = v.slice(); for (let p = 0; p < 2; p++) R.forEach(q => { const d = dot(u, q); u = u.map((x, i) => x - d * q[i]); }); const l = Math.sqrt(dot(u, u)); R.push(u.map(x => x / l)); }); return R; }
function posMat(r, n){ const t = Array.from({length: n}, (_, j) => -1 + 2 * (j + .8 * Math.random()) / n), w = t.map(() => .4 + Math.random()), M = Array.from({length: r}, (_, a) => t.map((x, j) => w[j] * x ** a)); for (let c = 0; c < 2 * n; c++){ const j = Math.floor(Math.random() * (n - 1)), x = .7 * Math.random(), up = Math.random() < .5; M.forEach(q => { if (up) q[j + 1] += x * q[j]; else q[j] += x * q[j + 1]; }); } return gs(M); }
function point(n, k, m){ const Zt = posMat(k + m, n), Z = Array.from({length: n}, (_, j) => Zt.map(q => q[j])), C = posMat(k, n), Y = gs(C.map(c => Z[0].map((_, a) => c.reduce((t, x, j) => t + x * Z[j][a], 0)))); return {Y, Z}; }
const flipsOf = v => v.slice(1).reduce((t, x, i) => t + (x * v[i] < 0 ? 1 : 0), 0), countAt = (n, k, m) => { const {Y, Z} = point(n, k, m), v = []; for (let j = m - 1; j < n; j++) v.push(detN([...Y, ...Z.slice(0, m - 1), Z[j]])); return flipsOf(v); };
function drawArrows(){ const n = +$('fn').value, k = +$('fk').value; for (let t = 0; t < 200; t++){ const {Y, Z} = point(n, k, 2), B = (u, v) => detN([...Y, u, v]), d = B(Z[0], Z[1]), P = Z.map(u => [B(u, Z[1]) / d, B(Z[0], u)]);
    const g = [[0, 0], [0, 0]]; P.forEach(v => { for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) g[i][j] += v[i] * v[j]; }); const D = Math.sqrt(g[0][0] * g[1][1] - g[0][1] ** 2), T = Math.sqrt(g[0][0] + g[1][1] + 2 * D), W = [[(g[1][1] + D) / T, -g[0][1] / T], [-g[0][1] / T, (g[0][0] + D) / T]], Q = P.map(v => [W[0][0] * v[0] + W[0][1] * v[1], W[1][0] * v[0] + W[1][1] * v[1]]), L = Q.map(v => Math.hypot(...v)), top = Math.max(...L);
    let a = Math.atan2(Q[0][1], Q[0][0]); const z = [[a, .5 + .5 * L[0] / top]]; let ok = true; for (let j = 1; j < n; j++){ const st = Math.atan2(Q[j - 1][0] * Q[j][1] - Q[j - 1][1] * Q[j][0], Q[j - 1][0] * Q[j][0] + Q[j - 1][1] * Q[j][1]); if (!(st > 0)) ok = false; a += st; z.push([a, .5 + .5 * L[j] / top]); if (Math.abs(Math.sin(a - z[0][0])) < .04) ok = false; } ARR = z; if (ok) break; }
  const N = 200, c2 = Array.from({length: N}, () => countAt(n, k, 2)).filter(x => x === k).length, c4 = k <= n - 4 ? Array.from({length: N}, () => countAt(n, k, 4)).filter(x => x === k).length : null; TRY = {N, c2, c4}; showFlips(); }
function showFlips(){ const z = ARR, n = z.length, K = n - 2, br = (i, j) => z[i][1] * z[j][1] * Math.sin(z[j][0] - z[i][0]), s = [1]; for (let j = 0; j < n - 1; j++) s.push(1 / (s[j] * br(j, j + 1)));
  const B = (i, j) => s[i] * s[j] * br(i, j), c = Array.from({length: K}, (_, j) => B(j, j + 2)), y = z.map((_, j) => j ? B(0, j) : 0); let fl = 0; for (let j = 1; j < n - 1; j++) if (br(0, j) * br(0, j + 1) < 0) fl++;
  const ev = eig(c.map((x, i) => c.map((_, j) => i === j ? x : Math.abs(i - j) === 1 ? -1 : 0))), neg = ev.filter(x => x < 0).length;
  const S = 340, R = 135, X = p => S / 2 + R * p[1] * Math.cos(p[0]), Y = p => S / 2 - R * p[1] * Math.sin(p[0]);
  $('arrows').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the projected vectors, one for each particle"><path d="M${z.map(p => X(p).toFixed(1) + ',' + Y(p).toFixed(1)).join('L')}" fill="none" stroke="var(--s1)" stroke-width="2"/>${z.map((p, i) => `<line x1="${S / 2}" y1="${S / 2}" x2="${X(p).toFixed(1)}" y2="${Y(p).toFixed(1)}" stroke="var(--line)" stroke-width="1.4"/><circle cx="${X(p).toFixed(1)}" cy="${Y(p).toFixed(1)}" r="${i ? 4 : 6}" fill="var(${i ? '--s1' : '--s2'})"/><text x="${(S / 2 + (R * p[1] + 15) * Math.cos(p[0])).toFixed(1)}" y="${(S / 2 - (R * p[1] + 15) * Math.sin(p[0]) + 4).toFixed(1)}" text-anchor="middle" font-size="13" fill="var(--muted)">${i + 1}</text>`).join('')}<circle cx="${S / 2}" cy="${S / 2}" r="3.5" fill="var(--ink)"/></svg>`;
  const top = Math.max(1, ...y.map(Math.abs)) * 1.1; plot($('ray'), {aria: 'the height of the ray at each lens', x: {min: 1, max: n, ticks: z.map((_, i) => i + 1), label: 'particle j'}, y: {min: -top, max: top, label: 'height of the ray'}, series: [{pts: [[1, 0], [n, 0]], line: true, r: 0, color: 'var(--muted)'}, {pts: y.map((v, j) => [j + 1, v]), line: true, r: 4, color: 'var(--s1)'}]});
  $('fnv').textContent = n; $('fkv').textContent = fl; $('flipt').dataset.bad = +(fl !== neg || fl !== +$('fk').value || TRY.c2 !== TRY.N || (TRY.c4 !== null && TRY.c4 !== TRY.N));
  $('flipt').innerHTML = `<table class="n"><tr><th>j</th>${z.slice(1).map((_, j) => `<th>${j + 2}</th>`).join('')}</tr><tr><td>sign of ⟨1 j⟩</td>${z.slice(1).map((_, j) => `<td style="color:var(${br(0, j + 1) > 0 ? '--s1' : '--s2'})">${sg(br(0, j + 1))}</td>`).join('')}</tr></table><div class="kv" style="margin-top:12px"><span>sign flips</span><b>${fl}</b><span>negative squares of the ${K} lenses, from the eigenvalues</span><b>${neg}</b><span>times round the centre, ⌊(k + 1)/2⌋</span><b>${Math.floor((fl + 1) / 2)}</b></div><p class="note" style="margin:10px 0 0">Of ${TRY.N} more random points of the same shape, ${TRY.c2 === TRY.N ? 'all' : TRY.c2} had ${fl} flips.${TRY.c4 === null ? '' : ` Of ${TRY.N} points of the shape with m = 4 and the same k and number of particles, ${TRY.c4 === TRY.N ? 'all' : TRY.c4} did.`}</p>`; }
function kmax(){ const n = +$('fn').value; $('fk').max = n - 2; if (+$('fk').value > n - 2) $('fk').value = n - 2; }
$('fn').addEventListener('input', () => { kmax(); drawArrows(); }); $('fk').addEventListener('input', drawArrows); $('fr').addEventListener('click', drawArrows);

// ---- 1b. the word of the first zeros of ζ, m = 2 or m = 4: signs from determinants of moments; the free roots from the eigenvalues of the Jacobi matrix of the weights w (t - t0) for m = 2,
// w (t - t0)(t - t1)(t - t2) for m = 4; the roots with their Lagrange weights give back Y
const ZZ = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588, 37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478]; let WW = ZZ.map(() => .3 + Math.random()), WM = 2;
function drawWord(){ const n = +$('wn').value, k = +$('wk').value, f = WM - 1, mid = (ZZ[0] + ZZ[n - 1]) / 2, half = (ZZ[n - 1] - ZZ[0]) / 2, t = ZZ.slice(0, n).map(x => (x - mid) / half), w = WW.slice(0, n), d = k + WM, pw = (x, e) => Array.from({length: e}, (_, i) => x ** i), mom = (T, V) => Array.from({length: k}, (_, a) => pw(0, d).map((_, i) => T.reduce((s, x, j) => s + V[j] * x ** (a + i), 0)));
  const fixed = t.slice(0, f), Y = mom(t, w), row = t.slice(f).map(x => detN([...Y, ...fixed.map(y => pw(y, d)), pw(x, d)])), word = row.slice(1).map((v, j) => +(v * row[j] < 0));
  const mu = t.map((x, j) => w[j] * fixed.reduce((q, y) => q * (x - y), 1)), ip = (g, h) => mu.reduce((s, m, j) => s + m * g[j] * h[j], 0), al = [], be = []; let p0 = t.map(() => 0), p1 = t.map(() => 1), h0 = 1; for (let i = 0; i < k; i++){ const h = ip(p1, p1), a = ip(p1, p1.map((v, j) => v * t[j])) / h, b = i ? h / h0 : 0; al.push(a); if (i) be.push(Math.sqrt(b)); const p2 = t.map((x, j) => (x - a) * p1[j] - b * p0[j]); p0 = p1; p1 = p2; h0 = h; }
  const free = k ? eig(al.map((a, i) => al.map((_, j) => i === j ? a : Math.abs(i - j) === 1 ? be[Math.min(i, j)] : 0))).sort((a, b) => a - b) : [], R = [...fixed, ...free], V = R.map((r, i) => t.reduce((s, x, j) => s + w[j] * R.reduce((q, y, l) => l === i ? q : q * (x - y) / (r - y), 1), 0)), Y2 = mom(R, V), diff = Math.max(0, ...Y.flatMap((q, a) => q.map((v, i) => Math.abs(v - Y2[a][i])))) / w.reduce((a, b) => a + b);
  const has = t.slice(f + 1).map((x, j) => +free.some(r => r > t[j + f] && r < x)), ones = word.reduce((a, b) => a + b, 0), un = x => mid + half * x, out = free.some(r => !(r > t[f] && r < t[n - 1])); $('wnv').textContent = n; $('wkv').textContent = k; $('wm2').classList.toggle('on', WM === 2); $('wm4').classList.toggle('on', WM === 4);
  $('wordt').dataset.bad = +(ones !== k || word.join() !== has.join() || diff > 1e-8 || out || V.slice(f).some(v => !(v > 0)) || (WM === 2 && !(V[0] > 0)));
  const S = 760, X = x => 40 + (x + 1) / 2 * (S - 80), wm = Math.max(...w), vm = Math.max(...V.map(Math.abs)), neg = V.some(v => v < 0);
  $('wordp').innerHTML = `<svg viewBox="0 0 ${S} 190" style="min-width:560px" role="img" aria-label="zeros on a line, the roots between them, and the word"><path d="M20,120H${S - 20}" stroke="var(--line)" stroke-width="1.5"/>${fixed.map(y => `<rect x="${(X(y) - 9).toFixed(1)}" y="20" width="18" height="100" fill="var(--muted)" opacity=".10"/>`).join('')}${word.map((b, j) => `<rect x="${X(t[j + f]).toFixed(1)}" y="20" width="${(X(t[j + f + 1]) - X(t[j + f])).toFixed(1)}" height="100" fill="var(${b ? '--s2' : '--line'})" opacity="${b ? .16 : .12}"/><text x="${((X(t[j + f]) + X(t[j + f + 1])) / 2).toFixed(1)}" y="46" text-anchor="middle" font-size="22" font-family="ui-monospace,monospace" fill="var(${b ? '--s2' : '--muted'})">${b}</text>`).join('')}${t.map((x, j) => `<circle cx="${X(x).toFixed(1)}" cy="120" r="${(4 + 5 * w[j] / wm).toFixed(1)}" fill="var(--s1)"/><text x="${X(x).toFixed(1)}" y="${j % 2 ? 160 : 146}" text-anchor="middle" font-size="11.5" fill="var(--muted)">${ZZ[j].toFixed(2)}</text>`).join('')}${R.map((r, i) => `<path d="M${X(r).toFixed(1)},${(V[i] < 0 ? 134 + 34 * -V[i] / vm : 120 - 14 - 34 * V[i] / vm).toFixed(1)}V${V[i] < 0 ? 114 : 126}" stroke="var(--s2)" stroke-width="3" stroke-linecap="round"${i < f ? ' opacity=".55"' : ''}/>`).join('')}<circle cx="48" cy="180" r="5" fill="var(--s1)"/><text x="60" y="184" font-size="12.5" fill="var(--ink)">a zero of ζ, its size the weight</text><path d="M290,186V173" stroke="var(--s2)" stroke-width="3" stroke-linecap="round"/><text x="300" y="184" font-size="12.5" fill="var(--ink)">a root, its height the weight${neg ? '; below the line, a negative weight' : ''}</text></svg>`;
  $('wordt').innerHTML = `<div class="kv"><span>the word of ⟨Y ${fixed.map((_, i) => 'Z' + i).join(' ')} Zj⟩, from the signs of ${n - f} determinants</span><b class="mono">${word.join(' ') || '·'}</b><span>gaps that hold a free root, from the eigenvalues</span><b class="mono">${has.join(' ') || '·'}</b><span>the ${k} free root${k === 1 ? '' : 's'}</span><b class="mono">${free.map(r => un(r).toFixed(3)).join(', ') || '·'}</b><span>${k ? `largest difference between the ${k * d} entries of Y from ${n} zeros and from ${k + f} roots, over the total weight` : 'at k = 0 the point has no rows'}</span><b class="mono">${k ? diff.toExponential(1) : '·'}</b>${WM === 4 && k ? `<span>weight at the second zero (not proved positive, and sometimes not)</span><b class="mono">${V[1].toFixed(3)}</b>` : ''}</div>`; }
function wmax(){ const n = +$('wn').value, m = Math.max(0, Math.min(5, n - WM)); $('wk').max = m; if (+$('wk').value > m) $('wk').value = m; }
$('wn').addEventListener('input', () => { wmax(); drawWord(); }); $('wk').addEventListener('input', drawWord); $('wr').addEventListener('click', () => { WW = ZZ.map(() => .05 + Math.random() ** 2); drawWord(); });
$('wm2').addEventListener('click', () => { WM = 2; wmax(); drawWord(); }); $('wm4').addEventListener('click', () => { WM = 4; wmax(); drawWord(); });

// ---- 1c. the throat as a point of the shape (ThroatNodes): the Gauss nodes of the tower of rank n, the point Y = C · Z, its row of signs
function towerGauss(n, N){ const m = N + 1, b = j => Math.sqrt(j * (j - 1 + n / 2)), A = Array.from({length: m}, () => new Array(m).fill(0)), V = Array.from({length: m}, (_, i) => Array.from({length: m}, (_, j) => +(i === j)));
  for (let i = 0; i < N; i++){ A[i][i + 1] = b(i + 1); A[i + 1][i] = b(i + 1); }
  for (let s = 0; s < 200; s++){ let off = 0; for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++) off += A[p][q] ** 2; if (off < 1e-26) break;
    for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++){ if (Math.abs(A[p][q]) < 1e-300) continue; const th = .5 * Math.atan2(2 * A[p][q], A[q][q] - A[p][p]), c = Math.cos(th), sn = Math.sin(th);
      for (let r = 0; r < m; r++){ const a1 = A[r][p], a2 = A[r][q]; A[r][p] = c * a1 - sn * a2; A[r][q] = sn * a1 + c * a2; }
      for (let r = 0; r < m; r++){ const a1 = A[p][r], a2 = A[q][r]; A[p][r] = c * a1 - sn * a2; A[q][r] = sn * a1 + c * a2; }
      for (let r = 0; r < m; r++){ const v1 = V[r][p], v2 = V[r][q]; V[r][p] = c * v1 - sn * v2; V[r][q] = sn * v1 + c * v2; } } }
  return A.map((r, i) => ({x: r[i], w: V[0][i] ** 2})).sort((a, b) => a.x - b.x); }
function towerMom(n, j){ const b = i => Math.sqrt(i * (i - 1 + n / 2)); let v = [1];
  for (let s = 0; s < j; s++){ const u = new Array(v.length + 1).fill(0); for (let m = 0; m < u.length; m++){ let a = 0; if (m >= 1 && m - 1 < v.length) a += b(m) * v[m - 1]; if (m + 1 < v.length) a += b(m + 1) * v[m + 1]; u[m] = a; } v = u; }
  return v[0]; }
function drawThroat(){ const n = +$('tn').value, K = +$('tK').value; $('tk').max = Math.min(4, K); if (+$('tk').value > K) $('tk').value = K; const k = +$('tk').value;
  const nodes = towerGauss(n, K + 1), x = nodes.map(p => p.x), w = nodes.map(p => p.w), sc = Math.max(...x.map(Math.abs)), xs = x.map(v => v / sc);
  const Y = Array.from({length: k}, (_, a) => Array.from({length: k + 2}, (_, I) => x.reduce((s, xj, j) => s + w[j] * xj ** (a + I), 0)));
  const H = Array.from({length: k}, (_, a) => Array.from({length: k + 2}, (_, I) => towerMom(n, a + I)));
  const Ys = Array.from({length: k}, (_, a) => Array.from({length: k + 2}, (_, I) => xs.reduce((s, xj, j) => s + w[j] * xj ** (a + I), 0)));
  const pt = v => Array.from({length: k + 2}, (_, I) => v ** I), row = xs.slice(1).map(v => detN([...Ys, pt(xs[0]), pt(v)]));
  const flips = row.slice(1).reduce((t, v, i) => t + (v * row[i] < 0 ? 1 : 0), 0), zero = row.some(v => Math.abs(v) < 1e-300);
  const herr = Math.max(0, ...Y.flatMap((r, a) => r.map((v, I) => Math.abs(v - H[a][I]) / Math.max(1, Math.abs(H[a][I])))));
  $('tkv').textContent = k; $('tKv').textContent = K; $('throatt').dataset.bad = +(flips !== k || herr > 1e-7 || zero || w.some(v => !(v > 0)));
  const S = 760, X = v => 40 + (v + 1) / 2 * (S - 80), wm = Math.max(...w);
  $('throatp').innerHTML = `<svg viewBox="0 0 ${S} 180" style="min-width:560px" role="img" aria-label="the Gauss nodes of the throat tower, their weights, and the row of signs">
    <path d="M20,110H${S - 20}" stroke="var(--line)" stroke-width="1.5"/>
    ${xs.map((v, j) => `<rect x="${(X(v) - 5).toFixed(1)}" y="${(110 - 80 * w[j] / wm).toFixed(1)}" width="10" height="${(80 * w[j] / wm).toFixed(1)}" fill="var(--s1)" opacity=".75"/><circle cx="${X(v).toFixed(1)}" cy="110" r="4" fill="var(--ink)"/>`).join('')}
    ${row.map((v, j) => `<text x="${X(xs[j + 1]).toFixed(1)}" y="140" text-anchor="middle" font-size="18" fill="var(${v > 0 ? '--s1' : '--s2'})">${sg(v)}</text>`).join('')}
    ${row.slice(1).map((v, j) => v * row[j] < 0 ? `<text x="${((X(xs[j + 1]) + X(xs[j + 2])) / 2).toFixed(1)}" y="168" text-anchor="middle" font-size="13" fill="var(--ink)">1</text>` : `<text x="${((X(xs[j + 1]) + X(xs[j + 2])) / 2).toFixed(1)}" y="168" text-anchor="middle" font-size="13" fill="var(--muted)">0</text>`).join('')}
    <text x="20" y="22" font-size="13" fill="var(--muted)">rank ${n}: the ${K + 2} eigenvalues of the tower cut at N = ${K + 1}, bars their weights; below, the sign of ⟨Y Z₀ Zⱼ⟩ and the word</text></svg>`;
  const fm = v => Math.abs(v) < 1e-9 ? '0' : Math.abs(v) >= 1e6 ? v.toExponential(4) : String(Number(v.toPrecision(8)));
  $('throatt').innerHTML = `<div class="kv"><span>flips of ⟨Y Z₀ Zⱼ⟩</span><b class="mono">${flips}</b><span>k</span><b class="mono">${k}</b><span>largest gap between Y and the tower's moments</span><b class="mono">${herr.toExponential(1)}</b></div>`
    + (k ? `<table class="n"><tr><th>Y = C · Z, row a</th>${H[0].map((_, I) => `<th>I = ${I}</th>`).join('')}</tr>${Y.map((r, a) => `<tr><td>a = ${a}</td>${r.map((v, I) => `<td>${fm(v)}<br><span style="color:var(--muted)">⟨e₀, J<sup>${a + I}</sup>e₀⟩ = ${fm(H[a][I])}</span></td>`).join('')}</tr>`).join('')}</table>` : '<p class="note">k = 0: Y is empty and the row has no flips.</p>'); }
$('tn').addEventListener('change', drawThroat); $('tk').addEventListener('input', drawThroat); $('tK').addEventListener('input', drawThroat);

// ---- 2. three loops of the four-particle amplitude: (x, y) and (z, w); the bracket of a pair as a 4 × 4 determinant and as an interval
const LP = [[.8, 1.1, 3, 2.7], [2, 2.1, 1.9, 1.6], [3.2, 2.9, .8, .9]], LC = ['--s1', '--s2', '--ink'];
const rows4 = q => [[1, q[0], 0, -q[3]], [0, q[1], 1, q[2]]], pt4 = q => [q[0], -q[3], q[1], -q[2]], itv = (p, q) => (q[0] - p[0]) * (q[3] - p[3]) + (q[1] - p[1]) * (q[2] - p[2]);
function drawLoops(){ const S = 300, k = 66, pane = (id, a, b) => { $(id).innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the loops in one of the two planes"><path d="M24,10V${S - 24}H${S - 10}" fill="none" stroke="var(--muted)"/><path d="M${LP.map(q => (24 + k * q[a]).toFixed(1) + ',' + (S - 24 - k * q[b]).toFixed(1)).join('L')}" fill="none" stroke="var(--line)" stroke-width="1.5"/>${LP.map((q, i) => `<circle data-i="${i}" cx="${(24 + k * q[a]).toFixed(1)}" cy="${(S - 24 - k * q[b]).toFixed(1)}" r="9" fill="var(${LC[i]})"/><text x="${(24 + k * q[a] + 13).toFixed(1)}" y="${(S - 24 - k * q[b] + 5).toFixed(1)}" font-size="13" fill="var(--ink)">${i + 1}</text>`).join('')}</svg>`; }; pane('loopa', 0, 1); pane('loopb', 2, 3);
  let bad = 0, all = true; $('loopt').innerHTML = `<table class="n"><tr><th>pair</th><th>the bracket of the two loops</th><th>the interval</th><th></th></tr>${[[0, 1], [0, 2], [1, 2]].map(([i, j]) => { const d = detN([...rows4(LP[i]), ...rows4(LP[j])]), v = itv(pt4(LP[i]), pt4(LP[j])); if (Math.abs(d - v) > 1e-9) bad++; if (v <= 0) all = false; return `<tr><td>${i + 1} and ${j + 1}</td><td>${f3(d)}</td><td>${f3(v)}</td><td style="color:var(${v > 0 ? '--s1' : '--s2'})">${v > 0 ? 'allowed' : 'not allowed'}</td></tr>`; }).join('')}</table><p class="note" style="margin:10px 0 0">${all ? 'All three pairs are allowed: this is a point of the three-loop shape.' : 'A pair is not allowed: this is outside the shape. Between inside and outside the two points pass through each other’s light cone.'}</p>`; $('loopt').dataset.bad = bad; }
[['loopa', 0, 1], ['loopb', 2, 3]].forEach(([id, a, b]) => { let hit = -1; const el = $(id); el.addEventListener('pointerdown', e => { const c = e.target.closest('[data-i]'); if (c){ hit = +c.dataset.i; e.preventDefault(); } }); addEventListener('pointerup', () => { hit = -1; }); addEventListener('pointermove', e => { if (hit < 0) return; const r = el.querySelector('svg').getBoundingClientRect(), cl = v => Math.min(4, Math.max(.05, v)); LP[hit][a] = cl(((e.clientX - r.left) / r.width * 300 - 24) / 66); LP[hit][b] = cl((276 - (e.clientY - r.top) / r.height * 300) / 66); drawLoops(); }); });

// ---- 3. one mode of a prime at σ = ½: r = p^(−1/2)
function drawTime(){ const p = +$('tp').value, th = +$('tt').value, r = 1 / Math.sqrt(p); $('ttv').textContent = th.toFixed(2); let re = 0, im = 0, full = 1; for (let k = 0; k < 400; k++){ re += r ** k * Math.cos(k * th); im += r ** k * Math.sin(k * th); if (k) full += 2 * r ** k * Math.cos(k * th); }
  const half2 = re * re + im * im, dens = (1 - r * r) / (1 - 2 * r * Math.cos(th) + r * r); $('timet').dataset.bad = +(Math.abs(full - dens) > 1e-9 || Math.abs(half2 * (1 - r * r) - dens) > 1e-9);
  $('timet').innerHTML = `<table class="n"><tr><th>σ = ½, p = ${p}</th><th></th></tr><tr><td>half of time: 400 terms, size squared</td><td>${half2.toFixed(6)}</td></tr><tr><td>times 1 − 1/p</td><td>${(half2 * (1 - 1 / p)).toFixed(6)}</td></tr><tr><td>all of time: 799 terms</td><td>${full.toFixed(6)}</td></tr><tr><td><b>the density of the prime</b></td><td><b>${dens.toFixed(6)}</b></td></tr></table><p class="note" style="margin:10px 0 0">The three last lines are one number.</p>`; }
{ const h = [], g = []; for (let i = 1; i <= 160; i++){ const e = 4 * i / 160, H = 1 / (1 - Math.exp(-e)); h.push([e, H - 1 / e]); g.push([e, H - .5 - 1 / e]); } plot($('pole'), {aria: 'what is left after the pole', x: {min: 0, max: 4, label: 'energy E'}, y: {min: 0, max: 1, label: 'the sum less 1/E'}, series: [{pts: h, line: true, r: 0, color: 'var(--s1)'}, {pts: g, line: true, r: 0, color: 'var(--s2)'}, {pts: [[0, .5, '½']], r: 5, color: 'var(--s1)'}, {pts: [[0, 0, '0']], r: 5, color: 'var(--s2)'}]}); }
$('tp').addEventListener('change', drawTime); $('tt').addEventListener('input', drawTime);

// ---- 4. minors of a triangulation by Conway and Coxeter's rule, and the u variable of each diagonal
function tri(i, j){ if (j - i < 2) return [[]]; const r = []; for (let k = i + 1; k < j; k++) for (const a of tri(i, k)) for (const b of tri(k, j)) r.push([[i, k, j], ...a, ...b]); return r; }
let UI = 0, REG = false; const gcd = (a, b) => b ? gcd(b, a % b) : a;
function drawU(){ const n = +$('un').value, all = tri(0, n - 1); UI %= all.length; const T = all[UI], v = []; v[0] = [1, 0]; v[n - 1] = [0, 1]; T.forEach(([i, k, j]) => { v[k] = [v[i][0] + v[j][0], v[i][1] + v[j][1]]; });
  const D = REG ? (i, j) => Math.sin(Math.PI * Math.abs(i - j) / n) / Math.sin(Math.PI / n) : (i, j) => Math.abs(v[i][0] * v[j][1] - v[i][1] * v[j][0]), m = i => (i % n + n) % n, dg = []; for (let i = 0; i < n; i++) for (let j = i + 2; j < n; j++) if (!(i === 0 && j === n - 1)) dg.push([i, j]);
  const uf = ([i, j]) => [D(m(i - 1), j) * D(i, m(j - 1)), D(i, j) * D(m(i - 1), m(j - 1))], cr = (a, b) => (a[0] < b[0] && b[0] < a[1] && a[1] < b[1]) || (b[0] < a[0] && a[0] < b[1] && b[1] < a[1]), u = dg.map(d => { const q = uf(d); return q[0] / q[1]; }), sum = dg.map((d, i) => u[i] + dg.reduce((s, e, j) => cr(d, e) ? s * u[j] : s, 1)), bad = sum.filter(x => Math.abs(x - 1) > 1e-9).length;
  const S = 360, R = 140, P = i => { const a = Math.PI / 2 + Math.PI / n - 2 * Math.PI * i / n; return [S / 2 + R * Math.cos(a), S / 2 - R * Math.sin(a)]; }, cut = new Set(T.flatMap(([i, k, j]) => [[i, k], [k, j], [i, j]]).filter(([a, b]) => b - a > 1 && !(a === 0 && b === n - 1)).map(x => x.join()));
  $('upoly').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="a polygon with its diagonals and their numbers"><path d="M${v.map((_, i) => P(i).map(x => x.toFixed(1)).join(',')).join('L')}Z" fill="none" stroke="var(--ink)" stroke-width="2"/>${dg.map(([i, j]) => { const a = P(i), b = P(j), on = !REG && cut.has(i + ',' + j); return `<line x1="${a[0].toFixed(1)}" y1="${a[1].toFixed(1)}" x2="${b[0].toFixed(1)}" y2="${b[1].toFixed(1)}" stroke="var(${on ? '--s1' : '--line'})" stroke-width="${on ? 2.6 : 1}"/>`; }).join('')}${v.map((_, i) => { const q = P(i); return `<text x="${(S / 2 + (q[0] - S / 2) * 1.12).toFixed(1)}" y="${(S / 2 + (q[1] - S / 2) * 1.12 + 4).toFixed(1)}" text-anchor="middle" font-size="13" fill="var(--muted)">${i + 1}</text>`; }).join('')}</svg>`;
  $('unv').textContent = n; $('ur').classList.toggle('on', REG); $('utab').dataset.bad = bad;
  $('utab').innerHTML = `<table class="n"><tr><th>diagonal</th><th>minor</th><th>u</th><th>u + product of the crossing u’s</th></tr>${dg.map((d, i) => { const q = uf(d), g = REG ? 1 : gcd(q[0], q[1]); return `<tr><td>${d[0] + 1}–${d[1] + 1}</td><td>${REG ? D(...d).toFixed(3) : D(...d)}</td><td>${REG ? u[i].toFixed(4) : q[0] / g + '/' + q[1] / g}</td><td>${+sum[i].toFixed(9)}</td></tr>`; }).join('')}</table><p class="note" style="margin:10px 0 0">${REG ? (n === 5 ? '1/φ = 0.6180.' : 'The regular polygon, for comparison: its minors are not whole.') : `Triangulation ${UI + 1} of ${all.length}. The diagonals that were cut have minor 1.`}</p>`; }
$('un').addEventListener('input', () => { UI = 0; drawU(); }); $('ut').addEventListener('click', () => { if (REG) REG = false; else UI++; drawU(); }); $('ur').addEventListener('click', () => { REG = !REG; drawU(); });
kmax(); drawArrows(); wmax(); drawWord(); drawThroat(); drawLoops(); drawTime(); drawU();
'''


def main():
    J = W + JOIN + '.lean'
    need(W + 'Dec28/ArkaniHamed/LoopLight.lean', 'interval (x, -w, y, -z) (x\', -w\', y\', -z\')')
    need(W + 'Dec28/ArkaniHamed/HelicityIndex.lean', 'HasNeg (chainOp (lens (nrm (planeData (C * Z) Z))) K) k')
    need(W + 'Dec28/ArkaniHamed/BlockFlipsFour.lean', 'j ∈ word (seq4 (ords M y) (wts M g y) k) K ↔')
    need(W + 'Dec28/ArkaniHamed/BlockFlips.lean', 'point r v k 2 = point (ords M y) (wts M g y) k 2', 'j ∈ word (seq (ords M y) (wts M g y) k) K ↔')
    need(J, '1 / 2 + poissonK (Real.exp (-ε)) 0 / 2', 'def lens (z : ℕ → ℝ × ℝ) (j : ℕ) : ℝ := brk (z j) (z (j + 2))')
    need('literature/papers/arkanihamed_reading_notes.md', '## Unwinding the Amplituhedron in Binary', '## Cosmohedra', '## To come back to')
    body = O.CSS + BODY.replace('__PAPERS__', papers()).replace('__LATER__', LATER)
    N.build('arkanihamed', 'Arkani-Hamed', CITED, body, SCRIPT, [('flip-s', 'k as a Morse index'), ('word-s', 'The binary word of the zeros'), ('throat-s', 'The throat as a point'), ('loop-s', 'Loops'), ('time-s', 'Half of time'), ('u-s', 'The string’s space'), ('kerr-s', 'Where the match stops'),
                                                                ('papers-s', 'Paper by paper'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
