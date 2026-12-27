# griess2005pieces — Griess, *Pieces of 2^d: existence and uniqueness for Barnes–Wall and Ypsilanti lattices* (Adv. Math. 196 (2005) 147–192)

arXiv:math/0403480, `griess2005pieces.pdf`, 56 pages. Read 2026-12-27: whole, by an agent in three passes. I checked pp. 22–28
(Def. 7.2 to Prop. 8.14) and pp. 35–36 (Lemma 11.14 to Theorem 11.16) myself.

Used:
- Def. 3.3–3.4, Theorem 3.5 (p. 8): condition X(2^d) (halves L₁ ⊥ L₂ of rank 2^{d−1}, minimum 2^{⌊d/2⌋}, discriminant 1 or
  2^{2^{d−1}}, an involution t swapping the halves with [L,t] ≤ L₁ ⊥ L₂); a lattice of Barnes–Wall type exists and is unique up
  to isometry. Corrected by `griess2005piecescorr` (condition (f)).
- Def. 7.2 (p. 22): the Next BW Procedure, the doubling L_d = M₁[1−r] + M₂[1−r] + M₁₂[−r]. Cor. 7.5 (pp. 23–24): commutator
  density, L(f−1) = [L,R] for every fourvolution f in R. Lemma 7.7, Cor. 7.8 (p. 24).
- Theorem 8.4 (p. 25): G_{2^d} ≅ BRW⁰(2^d,+) ≅ 2₊^{1+2d}Ω⁺(2d,2). Lemma 8.6 (p. 26): R is the subgroup trivial on L/L[1], and
  L[1] = [L,R]. Prop. 8.9 (pp. 26–27): |MinVec| = (2^d+2)⋯(2+2), 146880 at d = 5. Prop. 8.14 (p. 28): a G_{2^d}-invariant lattice
  is rL = L or L[1].
- Theorem 11.2 (p. 31, agent): G_{2^d} is transitive on minimal vectors. Cor. 11.9 (p. 33, agent): Aut(L) = G_{2^d} for d ≥ 4.
- Theorem 11.16 (pp. 35–37): in a frame, the stabiliser is ℰ_{C_X}:AGL(d,2) with C_X = RM(2,d), and the minimal vectors are
  2^{−t}Σ_{x∈A} x ε_B (A affine, B ∈ C_A).
- Remark 14.27 (agent): in dimension 32 the mass is about 10⁷.

Cited in: `Vendor/Whole/Dec27/BW32Clifford/{KochVenkov, Hadamard}.lean` (the frame stabiliser; the flag `J₀(L32rm) = L[1]`, Cor. 7.5,
Lemma 8.6, Prop. 8.14). The agent also derived by hand that `four(E8, A) = BW₃₂[1]` when A = E8(1 − f) (Def. 7.2 twice). That
is not in the paper and not yet in Lean.
