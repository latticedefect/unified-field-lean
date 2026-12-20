# lisi_triality: Lisi, *Division Algebras, Triality, and Exceptional Magic* (arXiv:2609.12112)

Tom pasted `https://arxiv.org/pdf/2609.12112` (2026-12-20). The reading, with every display accounted for, is
`READING.md`. The source is in `source/`; the quick tests are in `scratch/` (Sage, run with `sage <file>`).

## Where the Lean went

Namespace `RH.LisiTriality`, 74 theorems in three modules, all on the standard axioms (`Axioms.lean`, output
`axioms.out`):
- `Vendor/Whole/Dec20/LisiTriality/Triality.lean` (23 theorems). It imports
  `Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy` and `Definitions.Def_RH_Lattice_Octavians`. It builds in about 45 s at
  a peak of about 11.8 GB under a 13 GB watchdog. Most of that is the imports (6.3 GB alone), plus the `ring` proofs
  of `H8_tri` and `adQ_mul` and the kernel `decide`s on the 240 octavians.
- `Vendor/Whole/Dec20/LisiTriality/ShellClasses.lean` (22 theorems): shell sums under `W(D8)`, monomial classes, the
  list evaluator. About 8 s, 6.8 GB.
- `Vendor/Whole/Dec20/LisiTriality/DefectAll.lean` (29 theorems): the defect at every `n`. It also imports
  `RH.E8Harmonic`. About 18 s, 8.2 GB. The three `ring` checks on the 165- and 330-term lists need
  `maxRecDepth 100000`. The lists come from `scratch/defect_lists.sage`.

## The result: `E8`'s degree-8 defect at every `n` (Tom: "Build it", 2026-12-20)

`RH.LisiTriality.e8_defect_eq_tau_all (n : ℕ) : (defect8 (2 * n) (e8Shell n) (Pi.single 0 1) : ℂ) =
-(3 / 2) * RH.LeechLock.tau n` is the statement of `RH.E8Anisotropy.e8_defect_eq_tau`, there proved for `n ≤ 3` by
counting, now at every `n`. In doubled coordinates it is `moment_eq`: `∑_{S_n} y₀⁸ = 32|S_n| n⁴ − 384 τ(n)`. The chain:
1. Shell sums are invariant under coordinate permutations (`sum_comp_perm`) and paired sign flips (`sum_flip2`).
   - So a degree-8 monomial's shell sum is 0 when its exponents mix parity (`msum_mixed`).
   - Otherwise it is one of six class values `classVal n c` (`msum_eq_classVal`, via Mathlib's `Tuple.sort` and
     `sorted_even`).
   - A polynomial given as a list of monomials has shell sum `∑_c coefs P c · classVal n c` (`sum_peval`), with
     `coefs` computed by the kernel.
2. Two relations from the triality (`sum_e8ShellDbl_tri`): `rel1` (`(y₀ − y₁ + y₂ + y₃)⁸`) and `rel2`
   (`(y₀ − y₁ + y₂ + y₃)⁶ (y₀ − y₁ − y₂ − y₃)²`).
3. `|y|⁸ = (8n)⁴` on the shell (`relN`).
4. The harmonic theta series: `∑_{S_n} (y₀ + iy₁)⁸ = 30720 τ(n)` (`harm_shell`, the tree's
   `RH.E8Harmonic.harmCoeff_eq` read on `e8ShellDbl n`); its real part is `relH`, and the imaginary part sums to 0.
5. One linear combination:
   `μ₈ = (5 relN − 8 relH − (7/3) rel1 + 7 rel2)/640 + 32|S_n|n⁴ − 384τ(n)`, the combination found in
   `scratch/defect_relations.sage`.

It needed neither the `W(D8)` invariant theory nor harmonicity, only two triality relations inside one block of four
coordinates.

## Doors added and what each still needs

1. **`sum_e8ShellDbl_tri`, applied in `e8ShellDbl_moment_tri`, into `RH.E8Anisotropy`.** Closed by
   `e8_defect_eq_tau_all` above. The planning notes for it follow, kept for the record.
   - Lisi's (5.1) `t` (`tri`) acts on the record's doubled `E8` shells `e8ShellDbl n` for every `n`: lattice
     (`tri_inE8`), norm (`tri_normSq`), order 3 (`tri_tri_tri`), shells (`tri_mem_e8ShellDbl`). Every shell sum is
     invariant (`sum_e8ShellDbl_tri`).
   - First relation at every `n`: `∑_{S_n} (y₀ − y₁ + y₂ + y₃)⁸ = 256 ∑_{S_n} y₀⁸`.
   - `t ∉ W(D8)`: `tri_glue`, `tri_leaves_D8`.
   - Needs, for `E8Anisotropy`'s `D(n) = −(3/2) τ(n)` at every `n` (proved for `n ≤ 3` by kernel count):
     (a) `RH.E8Harmonic.harmCoeff n` (a `tsum` over `{x | InE8 x ∧ ∑ xᵢ² = 8n}`) as a sum over `e8ShellDbl n`, so its
     `Re` part is `∑_{S_n} Re(y₀ + iy₁)⁸ = 2⁸·120 τ(n)`;
     (b) shell sums invariant under coordinate permutations and under sign flips of pairs of coordinates (`W(D8)`), so
     each degree-8 monomial sum is one of six class values, and the mixed-parity monomials sum to 0;
     (c) the `t`-relations reduced to those six classes: Sage says four independent relations, the rank of the
     `t`-equations, leaving the span of `|y|⁸` and `P8`;
     (d) the 6-variable linear algebra giving `∑ y₀⁸ = α|S_n|(8n)⁴ + β ∑ Re(y₀ + iy₁)⁸`.
   - (b) and (c) are mechanical. Their size (monomial expansions of `(linear form)⁸` in 4 variables, 165 terms each)
     is the work.
2. **`d8Form_tri_fixed_iff`, the invariant side of Tom's octavian-rung direction** (`turok_cm_hartnoll_mp/NOTES.md`,
   2026-12-20: "the 1-dimensionality of the degree-8 harmonic `W(E8)`-invariants. `W(D8)` alone leaves 3
   dimensions").
   - A `W(D8)`-invariant form of degree 8, written in the basis `p₂⁴, p₂²p₄, p₂p₆, p₄², p₈, x₀⋯x₇`, is fixed by `t`
     iff it is `c₀ p₂⁴ + c₁ H₈`.
   - `P8 = (45/2) p₂⁴ − 210 H₈` (`P8_eq`, `P8_tri`).
   - Sage: this `P8` is the record's `Σ_roots (r·x)⁸ − 30|x|⁸` (`scratch/delta_harmonic_e8.py` in
     `turok_cm_hartnoll_mp`), and it is harmonic, so the harmonic `t`-fixed `W(D8)` forms are the line of `P8`
     (3 → 1).
   - Needs, to be the full statement in Lean: (i) the degree-8 `W(D8)`-invariants are spanned by the six basis forms
     (invariant theory of `W(D8)`, not proved here); (ii) harmonicity (no Laplacian in the record); (iii) the `P8`
     root-sum identity in Lean. The Hecke eigenvalue on that line is `RH.HeckeTau.jitter_eq_sym2`.
3. **§11's triality automorphism on the record's octavians: no route.** `adOct_mem`, `adOct_cube`, `tOct_mem`,
   `adQ_mul`, `tQ_cube`: conjugation by `t = −½(1 + e₁ + e₃ + e₅)` is an order-3 automorphism of `𝕆` that permutes
   `RH.Connect.Octavians.Omega`. No door applies it yet. It is an element of the octavians' automorphism group
   (`G₂(𝔽₂)`, `RH.GluedGenus.g2F2Order_eq`) and fixes a 2-plane. (5.1) fixes a 4-plane, so the two are not conjugate
   in `W(E8)`.

## Quick tests (as measured)

- `scratch/triality_e8.sage`:
  - `t` (5.1) is orthogonal, `t³ = 1`, `det 1`. It preserves the 240 roots with even glue (and not with odd glue),
    and preserves the 48 roots of `D4 + D4`.
  - It is not a signed permutation, and moves 64 of the 112 integral roots to half-integral ones.
  - The `W(D8)`-invariant harmonics of degree 8 have dimension 3; the `t`-fixed part has dimension 1 and equals
    `(2/45) P8`. `P8` is harmonic.
  - It fixes 12 roots and a 4-dimensional subspace and has 76 three-cycles, so 4 + 12 + 76 = 92 and 2 + 76 = 78
    (6.1).
- `scratch/d8_basis_points.sage`:
  - `P8 = (45/2, −210, 336, 210, −360, 20160)` in the `W(D8)` basis. `P8∘t = P8` and `p₂∘t = p₂` as polynomials.
  - Points `e₀`, `e₀ + e₄`, `e₀ + 2e₁`, `(2, 1⁷)` give rank 4, kernel `{e₀, (0, 1, −8/5, −1, 12/7, −96)}`.
- `scratch/division_triality.sage`:
  - Composition, the Clifford relation (2.3) and cyclic `T` hold for all six algebras; `t^{uw}` (3.4) preserves `T`.
  - The 28×28 `so(8)` triality is orthogonal with cube 1 and trace 7 (`g₂`, dimension 14).
  - `Ad_t` and `Ad′_t` are order-3 automorphisms, as printed. The quaternion `t` cycles `e₁ → e₂ → e₃`, and the
    split `t′` turns 120°.
  - Magic square: `3 8 21 52 / 8 16 35 78 / 21 35 66 133 / 52 78 133 248`.
- `scratch/adt_tree_octavians.sage`:
  - In the tree's table, `t = −½(1 + e₁ + e₂ + e₃)` gives an order-3 automorphism, but `2t ∉ Omega` and it does not
    permute `Omega`.
  - `t = −½(1 + e₁ + e₃ + e₅)` (`2t ∈ Omega`) does permute it.
- My first encodings of `T` (no conjugate on `χ`) and of the 28×28 matrix (factor ½ in place of ¼) failed. They were
  corrected; the paper's statements hold.

## Codes and projections (Tom asked, 2026-12-20)

- **Codes.** Lisi's table (2.1) is a Fano plane, so the `[7,4]` Hamming code (lines plus complements, 16 words,
  checked). The record gets its codes from Construction A (`RH.CodeLadder`, `ConstructionE8`) and the octavians on its
  own Fano plane (`RH.Connect.Octavians`), not from this paper. My guess that §11's `Ad_t` rows sit on Hamming words
  is false: 3 of 7 rows do, the other 4 are a line plus `e₆`.
- **Projections.** The record's projection is Elser–Sloane `E8 → H4` through the order-30 Coxeter element
  (`LIVE_PROOF.md`, the √5 / pentagonal entry). Lisi's is order 3: `t` fixes a 4-plane (12 roots) and turns the
  complementary 4-plane by 120°, and on `e₈` the eigenspaces are 92 + 78 + 78.
