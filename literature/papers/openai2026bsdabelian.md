# openai2026bsdabelian — "The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields" (OpenAI, 2026-12-25)

Source: openai/math `preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/`,
`build/main.tex` at commit `0364b3e06d1c3b91010358658966a9ae79491f15` (the commit of the SAC port, `intake/raw/plans_2026-12-27/sac_port/`),
read through the GitHub API on 2026-12-27; no PDF in the tree (VERIFY the page numbers against `paper.pdf`). Family 387 of the
December 25 release, with Artin holomorphy, Synthetic arithmetic cohomology I–IV, strong BSD over ℚ and the equivariant paper.
Read: Introduction §§ "Higher degrees, poles and Frobenius distributions" and "Functional equations, nonvanishing and
irreducibility" (tex ll. 583–770); Theorems `th:rg`, `main:prime` (ll. 520–558); §"A uniform estimate for matrix coefficients"
and §2.1–2.2 to `prop:fields` (ll. 772–1000); §6.1 "The order of the pole" in full (`def:multiplicity`, `th:tensor`,
`rem:real-bound`, `cor:hom-independence`, `cor:varieties`, ll. 5965–6181); §6.4–6.5 in full (`cor:numerical-pole`,
`ex:product-cycles`, `ex:cm-triple`, `prop:reflection`, `def:regular`, `th:automorphic` with its proof and the remarks after it,
ll. 6644–7110). Not read: §§3–5, 7–9 (the proof of the Frobenius cancellation: prime graphs, energy gap, transport).

## The statement pulled out

**Theorem `th:automorphic` (Polarized cuspidal representations).** Let `K` be totally real or CM. For every regular algebraic
polarizable cuspidal representation `π` of `GL_n(𝔸_K)`:
1. the associated `λ`-adic Galois representations are absolutely irreducible at **every** finite coefficient place;
2. every zero of the completed standard `L`-function of `π` in unitary normalization lies on `Re s = ½`;
3. the same holds for the completed Rankin–Selberg `L`-function of any pair of such representations, of arbitrary ranks.

`def:regular` (after BLGGT §2.1): regular algebraic = the infinitesimal character at infinity is that of an irreducible algebraic
representation of `Res_{K/ℚ} GL_n`; polarizable = `π^c ≅ π^∨ ⊗ (μ ∘ N_{K/K⁺} ∘ det)` for a Hecke character `μ` of `K⁺` with
`μ_v(−1)` the same at all real places. Over `K = ℚ` this is essential self-duality.

## The proof, checked step by step

1. **Galois side (literature).** BLGGT Thm 2.1.1, its proof and the end of §5.1 (with BLGHT, Bellaïche–Chenevier, Caraiani,
   Shin): a semisimple `r_λ(π)` with local–global compatibility; BLGGT Lemma 5.3.1(3): one number field of coefficients, pure of
   weight `w₀`. Good Frobenius roots are `q_v^{(n−1)/2}` times the Satake parameters, so division by `q_v^{w₀/2}` gives the
   parameters of `π^u = π |det|^{(w₀+1−n)/2}`.
2. **Integrality (checked).** After a twist `(−b)` making all Hodge–Tate weights and `w = w₀ + 2b` nonnegative: away from the
   residue characteristic the roots are units (compact image); over it, BLGGT 2.1.1(4) at unramified `π_v` identifies them with
   the eigenvalues of crystalline `φ^f`, and weak admissibility (Colmez–Fontaine Prop. 4.2) forbids a nonzero sum of
   negative-slope spaces (its Newton number would be negative, its Hodge number nonnegative). So the Frobenius polynomials are in
   `𝒪_E[T]`, roots of modulus `q_v^{w/2}`.
3. **Zero-free right half (the paper's own theorem).** `th:tensor`: for any continuous `V` unramified outside `S`, integral
   Frobenius polynomials, roots `≤ q_v^{w/2}`, and any Artin twist `τ`,
   `L^S(V, τ, w/2 + s) = ζ_K^S(s)^{m(V,τ)} exp H(s)` on `Re s > ½`, `H` holomorphic, `m` the Tate multiplicity
   `dim Hom(τ, V^ss(−w/2))` (zero for odd `w`). Its input is `main:prime` / `rg:trace` (square-root cancellation in
   `Σ (log q_v / q_v) a_v b(Frob_v) ψ(log(q_v/X))`, which needs `a_v ∈ 𝒪_E` with bounds at every archimedean place) and Dedekind
   RH (OpenAI's ERH paper) for the zeta factor. Applied to `V` (dual of the twisted realization), to `V^∨(w)` (roots
   `q_v^w/λ = λ̄` by purity, so still integral), and to `V ⊗ V'` for a second `π'`.
4. **Mirror (checked; literature FE).** `prop:reflection`: if the completion `Λ = L^S · (bad local factors) · Γ · N^{s/2}` and
   its dual satisfy `Λ(s) = ε(s) Λ^∨(1−s)` with `ε` entire and nowhere zero, every zero is on `Re s = ½`: both completions
   have holomorphic reciprocals on `Re s > ½` (step 3; local factors are reciprocals of polynomials, `1/Γ` is entire), and a
   zero left of the line reflects to one right of it. The equation: JPSS Thm (2.7) for the finite factors, Cogdell Lecture 8 and
   Thms 9.1–9.2 (smaller rank second; 9.2 for equal ranks); rank one is Hecke; the trivial second factor gives the standard `L`.
5. **Irreducibility (checked).** `V ⊗ V^∨(w)` is semisimple, so by step 3 the partial `L(π^u × π^{u∨}, s)` has a pole at `1` of
   order `dim End_{G_K}(V ⊗ Q̄_ℓ) ≥ 1`. Local and gamma factors never vanish, so completion can only raise the order; the
   completed function has a simple pole (Cogdell Thm 9.2). Hence `End = scalars`, and a semisimple `V` is absolutely irreducible.

Verdict: the deduction is sound. Every new ingredient is `th:tensor`. The rest is literature: BLGGT/Caraiani for the Galois
representations and their compatibility, Colmez–Fontaine, JPSS/Cogdell/Shahidi for the functional equations. Ramanujan
(purity) for `π` is an input from that literature, not an output of the paper.

Scope, from the statement: `n = 1` gives GRH for every algebraic Hecke character of a totally real or CM field (Dirichlet over
ℚ). Over ℚ it contains OpenAI's December 19 theorem on `Sym^m E` (non-CM by Newton–Thorne, the remarks after the proof; CM by
isobaric sums of quadratic inductions) and `L(f × g, s)` for any two holomorphic newforms of weight ≥ 2. Outside it: Artin
representations of dimension ≥ 2 (not regular; the Artin paper treats them), weight-one forms, and **Maass forms**, whose
Hecke eigenvalues are not algebraic integers and which have no `λ`-adic realization.

## Lean

- **Not stated in OpenAI's Lean.** The family-387 Lean guide (`lean/docs/387.md`) lists eleven Comparator statements;
  `th:automorphic` is not among them, and no file of `lean/OAI/NumberTheory/BirchSwinnertonDyer` (20,813 files) is about
  automorphic representations, Rankin–Selberg functional equations or BLGGT.
- **`th:tensor` is.** `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.goal : Goal canonical`
  (`BSDSpec/Trace/PoleAPI.lean:136`), with `HasPole q Λ α n` (`Trace/Pole/Pole.lean:21`): an analytic nonvanishing `u` on
  `Re s > α + ½` with `∏ factor = u(s)/(s − m α − 1)^n` on `Re s > α + 1`; `Claim` also gives the multiplicity's independence of
  `ℓ` and `Hom V V' W W'` (Hom dimensions and irreducibility on every open subgroup agree across compatible pure realizations,
  `cor:hom-independence`). ASTERISM indexes it from source at `0364b3e0` (not replayed at our pin).
- **Compiled here** (2026-12-27, `intake/raw/plans_2026-12-27/pole_port/`): its import cone at `0364b3e0`, 2,585 modules, of
  which 191 were new beyond the SAC port (99 of `BSDSpec.Trace`, 68 of `BSD.P7`, the prime graphs, energy and transport of the
  Frobenius cancellation); 99 files repaired to our pin's names, no statement changed; `#print axioms Pole.goal` standard.
- **The rest of `th:automorphic`, in Lean** (`Vendor/Whole/Dec27/GLnPolarized/`, `RH.GLnPolarized`, 18 theorems, standard
  axioms): `prop:reflection` on OpenAI's `HasPole` (`zeros_on_line`); RH for every pure realization with a functional equation
  (`zeros_on_line_of_pure`) and for the tensor product of two (`rankinSelberg_zeros_on_line`), the dual pure by OpenAI's
  `IsPure.adj`; absolute irreducibility from "the completed self-product has at most a simple pole" (`irred_of_order`, through
  `IsPure.hasPole_adj` and `le_one_of_order`); Burnside from Mathlib's Schur and Jacobson density, so that irreducibility over `ℂ`
  is the hypothesis `hirr` of `RH.GeneralGLn.glue_unique` (`glue_unique_of_order`, `euler_factor_determined_of_order`). The two
  automorphic inputs stay hypotheses, stated as what they give: the pure realization (BLGGT) and the completion with its
  equation or its order at the pole (JPSS, Cogdell). The theorems hold over every number field.
- **The Galois side, on Alpöge's Lean** (`Vendor/Whole/Dec27/GLnPolarized/{AlpogeDictionary, AlpogeBridge}.lean`, 18
  declarations, standard axioms; `intake/raw/plans_2026-12-27/row0b_port/`). Over CM fields step 1 is Alpöge's
  `UpperTheory.GalStar.Row0b` (`PropsB`: continuous, semisimple, local–global compatible away from `l`, Hodge–Tate weights,
  crystalline over `l`), restated on 3,437 of his files. His places and OpenAI's are one (`RH.GLnPolarized.Dict`), and
  `row0b_isPure` turns his `r` into OpenAI's `IsPure` given purity, integrality and one number field for the roots (BLGGT
  Lemma 5.3.1(3)), his `FrobEig` at almost all places (proved in `AlpogeLLC.lean` from the published local Langlands
  correspondence, `frobEig_of_published`; local components from his `GlobalTheory.automorphicFormsFiniteGL`, compiled here) and
  the trace field. `PropsB` has no purity: his congruence construction
  cannot see `|α|`, so the input left on the Galois side is Ramanujan.
  For `π` from definite unitary groups, grh-compact's `sphericalCompat_std` gives OpenAI's `IsPure` with no local
  Langlands correspondence (`Vendor/Whole/Dec27/GLnPolarized/CompactRoute.lean`, `isPure_of_unitary`), and the paper's (2)–(3)
  and (1) follow for them (`CompactZeros.lean`: `zeros_on_line_of_unitary`, `rankinSelberg_zeros_on_line_of_unitary`,
  `irred_of_unitary`).
- **The tree.** `RH.GeneralGLn` (`Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralGLn.lean`) records as open "temperedness and zeros
  on the line for infinite image": the theorem gives the zeros for regular algebraic polarizable `π` (temperedness enters it as
  an input). Its part 1 is the hypothesis `hirr` of `glue_unique` and `euler_factor_determined` (image spanning all matrices,
  which is absolute irreducibility by Burnside), so for these `π` the glue is unique at every `ℓ`. Polarization is the hypothesis
  of `swap_roots_rep` (`ρᵀJρ = ψJ`): roots pair as `α ↔ ψ/α`, and with purity `ψ/α = ᾱ`, the step that makes `V^∨(w)` integral in
  step 3. The deduction "prime-sum bound ⇒ zeros on the line" is the tree's `RH.WavePrimeDoor.waveZerosOnLine_of_primeSum`
  (`Vendor/Whole/Dec24/WavePrimeDoor/Door.lean:158`). OpenAI's `main:prime` is that door's input `WavePrimeSum`, obtained only
  from integrality of the Frobenius traces. The tree's Hecke waves are Maass forms, so `WaveZerosOnLine` (LIVE_PROOF Root I) is
  not reached by this theorem.

## Cited in
`Vendor/Whole/Dec27/GLnPolarized/` (all six files), `intake/raw/plans_2026-12-27/pole_port/NOTES.md`,
`intake/raw/plans_2026-12-27/row0b_port/NOTES.md`, `dag/STATE.md`, the joins
record. Not cited in `LIVE_PROOF.md` or `dag/nodes.yaml`.
