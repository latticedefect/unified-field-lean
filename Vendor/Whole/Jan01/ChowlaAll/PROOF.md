# Two-point Chowla over 𝔽_q[t] in every degree: the paper proof

Tom, 2027-01-01: "Twin parity input". Carmon–Rudnick, arXiv:1205.1599 v3, Theorem 1.1 at r = 2 (read in full 2027-01-01).
Target (`Chowla.lean`, `chowla_two_point`): q odd, n ≥ 2, h ≠ 0, deg h < n, q ≥ 256 n²:

  |Σ_{f monic, deg n} μ(f) μ(f+h)| ≤ 32 n (⌊√q⌋+1) q^{n−1} + 24 n² q^{n−1}.

Notation: R = F[a_0,…,a_{n−2}] = `MvPolynomial (Fin (n-1)) F`; f_a = xⁿ + Σ_{i<n−1} a_i x^{i+1} (`fam`, `famGen`);
paper's a_{i+1} is our a_i. D_h(t) = disc_x(f_a + h + t) ∈ R[t] (`Dgen n h`); D₀ = `Dgen n 0`.
Phi = lc(D₀) · lc(D_h) · Res_t(D₀, D_h) · Res_t(D₀, D₀') (`Phi`).

## A. Reduction (`Reduce.lean`)
Every monic of degree n is f_a + t exactly once (t = constant term). Pellet (`RH.TwinPrime.pellet`, q odd, f monic):
μ(f) = (−1)^{deg f} χ(disc f). f + h is monic of degree n (deg h < n). So μ(f)μ(f+h) = χ(disc f · disc(f+h)).

## B. Specialisation (`Specialize.lean`)
Dgen n h = discr over S = R[t] of P(x) = f_gen(x) + h(x) + t, monic of degree n in x. A ring map ψ : S → A (A nontrivial)
keeps P monic of degree n, and `discr` is det(sylvesterDeriv P)·sign, whose entries are coefficients of P and P'; so
ψ(discr P) = discr(P.map ψ). With ψ = eval₂ φ s: ((Dgen n h).map φ).eval s = discr((f_gen + h).map φ + s).

## C. Good line (`NonSquare.lean`)
If Phi(a) ≠ 0: lc's survive, so D₀_a, D_h_a have the generic degrees (≥ 1 for D₀, hypothesis `hpos`).
Res(D₀_a, D_h_a) ≠ 0 ⇒ coprime. Res(D₀_a, D₀_a', m, k) with k ≥ deg D₀_a' is ± lc^{k−deg}·Res ⇒ ≠ 0 ⇒ D₀_a' ≠ 0 and
D₀_a, D₀_a' coprime ⇒ D₀_a separable. So P = D₀_a D_h_a has a root ρ ∈ 𝔽̄_q of multiplicity exactly 1 ⇒ P.map is not g².
P ≠ 0, deg P ≤ 4n < q ⇒ ∃ c, P(c) ≠ 0; replace P by P(x + c) (same sum over t, still not a square, constant term ≠ 0).
Stepanov (`P2MW.S_WeilStepanov_weil_stepanov.solution`, and `Salt.Weil.pointCount_sub_card`: N = q + Σ χ(P(x))):
|Σ_t χ(P(t))| ≤ 8·deg P·(⌊√q⌋+1) ≤ 32 n (⌊√q⌋+1), needing 16 (deg P)² ≤ 256 n² ≤ q.

## D1. Product formula (`DiscrRoots.lean`)
g monic, deg n ≥ 1, over algebraically closed K, g' ≠ 0. disc(g + s) = ± Res(g + s, g') (Mathlib's discr is
det sylvesterDeriv; relate to resultant g g' with formal degree n − 1; lc(g + s) = 1 so the formal degree does not matter)
and Res(g + s, g') = ± Res(g', g + s) = ± lc(g')ⁿ ∏_{ρ ∈ roots g'} (g(ρ) + s) (roots with multiplicity).
So c = ± lc(g')ⁿ ≠ 0, independent of s. Carmon–Rudnick (2.14)–(2.17): p ∤ n gives lc(g') = n, deg n − 1;
p | n gives lc = (n−1)·(coefficient of x^{n−1}), deg n − 2.

## D2. Phi ≠ 0 (`ResNonzero.lean`, `DiscrNonzero.lean`)
Work in K = AlgebraicClosure (FractionRing R). R → K is injective, so Res, natDegree, leading coefficients, derivative
commute with the map; Res ≠ 0 follows from IsCoprime over K (`Polynomial.resultant_ne_zero`), i.e. from "no common root"
(K algebraically closed). The a_i = X_i are algebraically independent over F (`MvPolynomial.algebraicIndependent_X`, mapped
into K), so trdeg_F F(a) = n − 1; a field generated over F by n − 2 elements in which all a_i are algebraic contradicts this
(`trdeg_le_cardinalMk`, `AlgebraicIndependent` cardinality bounds). With f = f_gen over K, f' ≠ 0 (its constant term is a_0),
and by D1 + B: D_h(t) = c_h ∏_{(f+h)'(ρ)=0} (t + f(ρ) + h(ρ)).

**D2a, Prop 3.1 (no common root).** A common root gives ρ₁, ρ₂ ∈ K with
  f'(ρ₁) = 0,  f'(ρ₂) = −h'(ρ₂),  f(ρ₂) − f(ρ₁) = −h(ρ₂).
These are linear in a. Columns of a_0, a_1, a_2 (paper a_1, a_2, a_3):
  [1, 2ρ₁, 3ρ₁²], [1, 2ρ₂, 3ρ₂²], [ρ₂−ρ₁, ρ₂²−ρ₁², ρ₂³−ρ₁³]; det = ±(ρ₁−ρ₂)⁴ (an identity over ℤ, true in every characteristic).
* n ≥ 4, ρ₁ ≠ ρ₂: a_0, a_1, a_2 ∈ F(ρ₁, ρ₂, a_3, …, a_{n−2}): n − 2 generators, contradiction.
* ρ₁ = ρ₂ = ρ: h'(ρ) = 0 and h(ρ) = 0; h ≠ 0 so ρ is algebraic over F (if h is a nonzero constant, contradiction at once);
  f'(ρ) = 0 gives a_0 ∈ F(ρ, a_1, …, a_{n−2}): trdeg ≤ n − 2, contradiction. (Any n ≥ 2.)
* n = 2: f = x² + a_0 x, D₀ = a_0² − 4t, D_h = (a_0 + A_1)² − 4(t + A_0) for h = A_1 x + A_0. Common root iff
  2A_1 a_0 + A_1² − 4A_0 = 0: not identically zero in a_0 (A_1 ≠ 0: coefficient 2A_1 ≠ 0; A_1 = 0: A_0 ≠ 0).
* n = 3, ρ₁ ≠ ρ₂: f = x³ + a_1 x² + a_0 x. The first two equations (det 2(ρ₁ − ρ₂) ≠ 0 in a_0, a_1) put a_0, a_1 in
  F(ρ₁, ρ₂); substituting into the third gives, with d = ρ₂ − ρ₁, d³ + d·h'(ρ₂) − 2h(ρ₂) = 0: monic in d, so ρ₁ is algebraic
  over F(ρ₂) and trdeg F(ρ₁, ρ₂) ≤ 1 < 2. (Check the relation against your own algebra before relying on it.)

**D2b, §4 (positive degree, squarefree).** deg_t D₀ = deg f' ≥ 1: p ∤ n gives n − 1 ≥ 1; p | n needs n ≥ 3 (q odd) and
gives n − 2 ≥ 1 with lc (n−1)a_{n−2} ≠ 0. D₀ = c ∏ (t + f(ρ)) is squarefree unless
* (4.3) f'(ρ) = f''(ρ) = 0 for some ρ: two linear equations with a_0, a_1 columns [1, 2ρ], [0, 2] (rank 2, 2 ≠ 0); needs
  n ≥ 3; a_0, a_1 ∈ F(ρ, a_2, …): trdeg ≤ 1 + (n − 3) = n − 2. (n = 2: f' = 2x + a_0 has simple roots.)
* (4.4) ρ₁ ≠ ρ₂ with f'(ρ₁) = f'(ρ₂) = 0 and f(ρ₁) = f(ρ₂): the system of D2a with h = 0; n ≥ 4 as there;
  n = 3: p = 3 gives deg D₀ = 1, nothing to do; p ≠ 3: disc_t(D₀) = 16(a_1² − 3a_0)³ ≠ 0
  (D₀ = (a_1² a_0² − 4a_0³) + (18 a_1 a_0 − 4a_1³) t − 27 t², f = x³ + a_1x² + a_0x; Mathlib `discr_of_degree_eq_three`).

## E. Degrees and count (`Count.lean`)
Give t and each a_i degree 1. Entries of sylvesterDeriv(P) have joint degree ≤ 1, size 2n − 1, so every coefficient of
t^j in Dgen has total degree ≤ 2n − 1 − j; deg_t Dgen ≤ 2n − 1. (Map R[t] ≅ MvPolynomial (Option (Fin (n−1))) F with
`MvPolynomial.optionEquivLeft`, and bound totalDegree of a determinant by the sum of row bounds.) The resultants in Phi are
determinants of size ≤ 4n − 2 with entries of total degree ≤ 2n − 1: each ≤ 8n²; lc's ≤ 2n − 1 each; Phi ≤ 24 n².
Schwartz–Zippel (`MvPolynomial.schwartz_zippel_totalDegree`, S = univ): #zeros ≤ deg · q^{n−2}.

## Assembly (`Chowla.lean`)
Σ over a of |inner|: good a ≤ 32n(⌊√q⌋+1) each, ≤ q^{n−1} of them; bad a ≤ q each, ≤ 24n² q^{n−2} of them.

## What it does not give
TwinParityZ over ℤ (Σ_{m<x} μ(m²−1) = o(x)). Over 𝔽_q[t] the Möbius function is a character of the discriminant
(Pellet) and the sum over each line is a Weil sum; over ℤ, μ is a character of nothing (`twin_fricke_not_periodic`).
