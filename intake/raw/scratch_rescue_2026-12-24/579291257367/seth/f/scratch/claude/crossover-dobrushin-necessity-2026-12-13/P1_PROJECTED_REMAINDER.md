# P1: the projected remainder on an actual Wilson cut (Claude, 2026-12-13)

Status: PAPER, exact identities with proofs. No Lean build (Codex holds the dev worker). Not O-GAP progress.
ASTERISM search (read-only) for these statements: no stored match.
Revision 3. Question addressed: how to remove the source component that cannot couple to the distant target.

## Setting

Finite periodic lattice, any compact G, any β ≥ 0, Wilson law μ. Split the links into 𝒲 (wall), A (source
side), B (target side) so that **no plaquette contains both an A-link and a B-link**. Then
`exp(-S) = a(U_A, U_𝒲) · b(U_𝒲, U_B)` and A ⟂ B given 𝒲 (lattice Markov property).
Examples: one spatial row (3L³ links) on open time; two spatial rows m₁ < m₂, one per arc, on periodic time
(6L³ links). A wall is a set of links one conditions on. A cut is a set of crossing plaquettes one exchanges
across; a full periodic slab cut has 6L³ of them counting both arcs, 3L³ per arc.
Notation: F on A ∪ 𝒲 unless a statement restricts it to A, J on B ∪ 𝒲, F_c = F − E F, 𝒢_B = σ(B ∪ 𝒲).
Tests: statements are for bounded measurable J. Continuous J suffice: continuous functions of the links in
question are dense in the corresponding L² (compact metrizable space, Borel probability law), and both sides of
each identity are L²-continuous in J.

## P1.1 Zero residual on a complete wall

    Cov(F,J) = Cov(E[F|𝒲], E[J|𝒲]) + E[Cov(F,J|𝒲)],   and   E[Cov(F,J|𝒲)] = 0.

Proof: total covariance, and E[FJ|𝒲] = E[F|𝒲]·E[J|𝒲] by the Markov property. ∎

## P1.2 The visible component of any representative, and the exact loss

Let R ∈ L²(μ) satisfy `Cov(F,J) = E[R J]` for all bounded 𝒢_B-measurable J. Then

    E[R | 𝒢_B] = E[F|𝒲] − E F =: R*,        E[R²] = E[R*²] + E[(R − R*)²].

R* is the unique representative of least norm, it is 𝒲-measurable, and R − R* is orthogonal to every target J.
The signed predictor of the centered-Wilson packet is such an R only when every cut set supports F and excludes
every tested J. If F depends on wall links that a test J shares, `predictor_identity` is not available and the
statement applies to other representatives only.
Proof: E[F_c J] = E[E[F_c|𝒢_B] J] and E[F_c|𝒢_B] = E[F_c|𝒲] by Markov. So E[(R − R*)J] = 0 for all J. ∎

Consequences.
- "The source component that cannot couple to the distant target" is exactly R − R* = R − E[R|𝒢_B], when the
  tests are ALL of 𝒢_B (whole exterior plus wall).
- Single target row G ⊆ 𝒢_B: the least-norm representative for tests on G alone is
  E[R|G] = E[F|G] − E F = E[R*|G], a second projection, and ‖E[F|G] − E F‖ ≤ ‖R*‖ with equality iff R* is
  G-measurable. The loss splits: E[R²] = E[(E[F|G] − E F)²] + E[(R* − E[R*|G])²] + E[(R − R*)²].
- On periodic time the wall must separate both arcs. None of this identifies the periodic two-row operator
  with a power of an open-time operator.
- Over tests with Var(J) > 0: `sup_J |Cov(F,J)| / ‖J_c‖ = ‖R*‖`, attained at J = R* when R* ≠ 0.
  If Var(F) > 0, a source test E[R²] ≤ c²·E[F_c²] forces c² ≥ η²(F) := Var(E[F|𝒲]) / Var(F). The inequality
  E[R²] ≥ E[R*²] is an equality iff R is 𝒲-measurable almost surely.
- The loss of the unprojected test is E[(R − R*)²] = E[Var(R | 𝒢_B)]. I have not matched this term to the
  packet's `predictor_self` (E[R F] = retained) or to its overlap obstruction; that identification is open.
- Replica form: R*(w) = E_V[F̄(w) − F̄(V_𝒲)] with F̄ = E[F|𝒲]. It is your formula with the exchange weights
  equal to 1 and F replaced by its wall mean. The signed tanh product is the price of not conditioning.

## P1.3 The gain has a sign: it is a conditional variance

    Var(F) − E[R*²] = E[Var(F|𝒲)] = ½ · E_glue[(F(U) − F(Ũ))²] ≥ 0.

Glued pair: one wall configuration w ~ μ_𝒲, then U_A and Ũ_A independent from μ(·|w).
For one fixed pair (source region A, wall 𝒲), "‖source → wall‖ ≤ c on centred probes" is **exactly**

    E[Var(F|𝒲)] ≥ (1 − c²) · Var(F)   for every source F supported on A.                    (G)

No signed cancellation is involved: the target is a lower bound on a nonnegative quantity, relative to Var(F).
A nonconstant probe that is itself 𝒲-measurable has zero conditional variance, so sources sharing wall links
must be excluded for a strict gain. (G) for one pair is not a gap statement.
- Chain rule for nested walls 𝒲₁ (near), 𝒲₂ (far): E[Var(F|𝒲₂)] = E[Var(F|𝒲₁)] + E[Var(E[F|𝒲₁] | 𝒲₂)].
  Gains add. Only where the projections are common powers of one self-adjoint transfer operator (translated
  walls on open time) is the relative gain per step non-increasing (log-convexity of ‖T^k F‖²); there the first
  step never certifies the later ones. No monotonicity is claimed for the periodic two-row operator.
- Monotone in conditioning: for any D ⊂ A, E[Var(F|𝒲)] ≥ E[Var(F | all links outside D)]. The right side uses
  only the explicit local Wilson specification on D (no unknown boundary factor). This is the furthest a
  relative estimate goes without new input: it is uniform only for F supported inside D.

## P1.4 Localized (partial) walls: sign yes, upper bound no

Let 𝒲' be part of the reflection row, θ the site reflection. Conditioning on θ-fixed links keeps reflection
positivity, so for F on the positive side

    ⟨F,F⟩_OS − (E F)² = Var(E[F|𝒲']) + E[Cov(θF, F | 𝒲')],   both terms ≥ 0.

So the residual of a partial wall has the favorable sign, but it gives a **lower** bound on the Gram
(an upper bound on the mass). For decay one needs the residual small, and E[Cov(F,J|𝒲')] is the correlation
carried around 𝒲' in the conditioned law: the same problem in a punctured geometry. Only a complete wall
removes it without a decay input.

## P1.5 Falsifier and the one SU(2)-specific kinematic fact

- K1 test for any proposed proof of (G) (expected behaviour, NOT proved here): for G = U(1),
  F = Σ_x e^{ik·x} sin θ_p(x) at the source row, the ratio E[Var(F|𝒲)]/Var(F) should tend to 0 as k → 0 at
  large β (massless photon). A uniform bound would have to fail on this family.
- SU(2) only: entrywise conjugation is inner, U* = ε U ε⁻¹ with ε = iσ₂ ∈ SU(2). Hence every gauge-invariant
  row function is even under U ↦ U*: there is no probe linear in the field strength, and the U(1) worst family
  has no SU(2) analogue. This fails for U(1) and SU(3). It holds in 5D too, and in a free 3-colour theory the
  bilinear probes B_q·B_{−q} still drive the ratio to 0, so it narrows the probe class but gives no ε.

## P1.6 Nesting and what an additive term can do

- Pinned nesting. Source support ⊆ A₁ ⊆ A₂ ⊆ … ⊆ A_n, target tests supported outside A_n. Put X₀ = F_c and
  X_k = E[X_{k−1} | links outside A_k] (so X_k = E[F_c | outside A_k], tower property). Then
  ‖F_c‖² − ‖X_n‖² = Σ_k E[(X_{k−1} − X_k)²]: losses add, each evaluated on the already projected X_{k−1}, so
  no patch loss is counted twice. This telescoping holds for any sequence of orthogonal projections, nested or
  not. Nesting adds only the identification X_n = E[F_c | outside A_n]; without nesting it can fail.
- Additive term through `hpush`. If |conn(2bm)| ≤ κ·|Cov_F(…)| + r(m) for each vector φ of a dense set, with
  r(m) ≤ C(φ)·exp(−γ'·2m) for m ≥ m₀(φ), the conclusion holds with rate min(γ, γ')/b and constant 1: the
  log-convex bootstrap (`sa_spectral_mass_gap_of_dense_strided_decay`) takes `∃ C m₀` per vector. So constants
  need not be uniform in the vector, the channel, or the cutoff; only the rate must be uniform on a set dense in
  the vacuum complement (per channel, if channels are T-invariant and mutually orthogonal). Along a refinement
  the rate must stay positive in physical units, and the probe norms must stay bounded (the O-CONT side).
- An additive term that does not decay gives nothing. A term bounded by δ·|conn| with δ < 1 is absorbed in κ.

## What this leaves

(G) is the exact source → wall contraction with a favorable sign. It supplies no ε, and by itself it is not
equivalent to a gap: that needs the identification with powers of the open-time transfer operator, uniformly
along the limits. It does three things: it removes the
extra loss of the source test exactly (P1.2), it shows partial walls cannot give decay (P1.4), and it fixes
what a relative estimate must bound from below (P1.3). The owner's rule bars Poincaré/LSI/Bakry–Émery style
proofs of (G) as our method; I am not proposing one.
