# griess2006involutions — Griess, *Involutions on the Barnes–Wall lattices and their fixed point sublattices, I*

arXiv:math/0511084, `griess2006involutions.pdf`, 39 pages. Read 2026-12-27: whole, by an agent. I checked pp. 3–4 myself.

Used:
- Theorem 1.2 (p. 3): for d odd, the involution classes of BRW⁺(2^d) are ε_X (one per defect k ≤ (d−1)/2, split) and
  η_{d,2k,±} (nonsplit).
- Theorems 1.5–1.7 (p. 4). A clean defect-1 involution of negative trace has fixed lattice a scaled BW_{2^{d−2}}, with group W(E8)
  at d = 5. Split dirty defect 1 gives inherited groups. Nonsplit defect 1 gives fixed lattices ssBW_{2^{d−2}} ⊥ ssBW_{2^{d−2}},
  with groups not inherited.
- Notation 9.7, Lemma 9.13 (p. 35, agent): η_{d,2k,+} acts by the outer automorphism on 2k of the dihedral factors of R; in the
  qubit picture h ⊗ h on two qubits. Thm 9.8 (p. 34, agent): Tr g = 0 iff g is dirty.
- Def. 3.15, Notation 3.14 (p. 9, agent): R is the real Pauli group; the diagonal group ℰ_d is the RM(2,d) sign changes.

Cited in: `Vendor/Whole/Dec27/BW32Clifford/Hadamard.lean` (h ⊗ h = η_{5,2,+}, eigenlattices √2(E8 ⊥ E8)).
