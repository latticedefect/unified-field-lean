# alpoge_port_targets: Alpöge's proofs of Artin holomorphy and Dedekind's conjecture (project-zeros) on the tree's statements (2026-12-24)

Tom, 2026-12-24: "Join them here", after `../alpoge_port_erh/` joined the port's ERH. These are the port's other three
targets.

## Where the Lean went

- Three modules, namespace `RH.AlpogePortTargets`:
  - `Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean`, 11 theorems (the join below);
  - `Vendor/Whole/Dec24/AlpogePortTargets/ArtinGRH.lean`, 6 theorems (GRH for Artin L-functions, below; Tom: "Go for
    Artin GRH");
  - `Vendor/Whole/Dec24/AlpogePortTargets/DirichletGRH.lean`, 8 theorems (GRH for Dirichlet L-functions from the Artin
    ERH, below; Tom: "lets chase this").
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- Each builds in about 25 s at a peak of about 8.5 GB, once the port is built (`DirichletGRH` took 95 s under another
  session's full build).

## The join

The port's three statements are the tree's `Alpoge.ArtinHolomorphy.Statement`, `Alpoge.DedekindConjecture.Quotient` and
`Alpoge.DedekindConjecture.Compositum` (`Vendor/Whole/Dec13/AlpogeStatements/`), word for word. The only differences
are the `Alpoge` namespace, blank lines and `-- PORT:` comments.

| theorem | statement | from |
|---|---|---|
| `artin_statement_eq`, `quotient_statement_eq`, `compositum_statement_eq` | each port statement is the tree's | `rfl` |
| `artinHolomorphy` | `Alpoge.ArtinHolomorphy.Statement` | `w897157` |
| `quotient` | `Alpoge.DedekindConjecture.Quotient`: `ζ_K / ζ_k` entire for `k ⊆ K` | `w257247.w765667` |
| `compositum` | `Alpoge.DedekindConjecture.Compositum`: `ζ_{K⊔M} ζ_{K⊓M} / (ζ_K ζ_M)` entire | `w638770.w765667` |
| `dedekindConjecture` | `Alpoge.DedekindConjecture.Statement` | the two above |
| `continuation_mul_quotient` | entire `Z_k = (s − 1) ζ_k`, `Z_K = (s − 1) ζ_K` on `Re s > 1` give an entire `g` with `g Z_k = Z_K` on all of `ℂ` | `quotient`, `RH.AlpogeStatements.eq_of_eq_on_re_gt_one` |
| `zero_of_zero_base` | every zero of such a `Z_k` is a zero of every such `Z_K` | `continuation_mul_quotient` |
| `continuation_mul_compositum` | the same for `Z_K Z_M` and `Z_{K⊔M} Z_{K⊓M}` | `compositum`, the identity theorem |
| `zero_of_zero_compositum` | every zero of `Z_K Z_M` is a zero of `Z_{K⊔M} Z_{K⊓M}` | `continuation_mul_compositum` |

The continuations `Z` are the objects of the ERH statements: Alpöge's `Z`, and OpenAI's `g` in `CriticalLine`. So the
Dedekind theorems act on the same functions whose zeros `RH.AlpogePortErh.erh` places on the line.

The tree has one door that takes `Alpoge.ArtinHolomorphy.Statement`: `RH.CyclotomicStitch.Artin.artinL_entire_zeros_on_line`
(`Vendor/Whole/Dec24/CyclotomicStitch/ArtinDirichlet.lean`, `../rh_cyclotomic/`). With OpenAI's critical line, it gives
every Artin L-function of a nontrivial irreducible representation an entire continuation with its strip zeros on the
line. `ArtinGRH.lean` supplies it with `artinHolomorphy` (`RH.AlpogePortTargets.artinL_entire_zeros_on_line`).

No door of the tree takes `Alpoge.DedekindConjecture`. The search was the whole repository's `*.lean` files, by
`ArtinConjecture|ArtinHolomorph|DedekindConjecture|Aramata|ArtinEntire|artinL_entire|DedekindQuotient|zetaQuotient` and
`Alpoge.(ArtinHolomorphy|DedekindConjecture).`.

## How the port's four proofs sit together

A quick test walked the constant closures of the four targets (types and values, theorems included). It ran through
stdin, so there is no file.

| target | constants | port modules | outside the port |
|---|---|---|---|
| Artin holomorphy `w897157` | 194,843 | 6,172 | 9 renames in `OAI.PortShim` |
| Dedekind quotient `w257247.w765667` | 194,903 | 6,180 | the same 9 |
| Dedekind compositum `w638770.w765667` | 194,978 | 6,182 | the same 9 |
| ERH `w493061.w765667` | 149,106 | 3,121 | the same 9 |

- The 9 outside constants are Mathlib renames in `OAI.PortShim`: `dite_eq_left`, `dite_eq_right`, `ite_eq_left`,
  `ite_eq_right`, `Finset.prod_le_one₀`, `Finset.one_le_prod₀`, `Finset.prod_le_prod₀`,
  `Finsupp.mapDomain_apply_of_injective` and `MvPolynomial.monomial_mul_monomial`. None is a theorem of OpenAI's proofs or
  of grh-compact.
- ERH's cone lies almost entirely inside Artin holomorphy's: 3,117 of its 3,121 port modules. Neither proof uses the
  other's final theorem (`w920300.v556251.w562178` for Artin, `w920300.w591126.w012975` for ERH).
- The Dedekind quotient shares 6,170 of its 6,180 port modules with Artin holomorphy. It uses no constant of the Artin
  proof's namespace `w920300.v556251`: it is built from the same machinery, not from the Artin theorem.

## GRH for Artin L-functions (`ArtinGRH.lean`)

project-zeros proves ERH for every Artin L-function on its way to Artin holomorphy. `M86128` derives three theorems from
the same two inputs: Artin holomorphy `w305450`, the continuation `w165825`, and `w934547`, proved as
`w920300.v556251.w640480`. Let `L/K` be Galois, `ρ` a finite-dimensional complex representation of `Gal(L/K)`, `m` the
dimension of its invariants, and `P` its Euler factors. Then `(s − 1)^m L(ρ, s)` continues to an entire function whose
zeros with `Re s > 0` all have `Re s = ½`. The port's Euler factor `w969198` is the tree's `IsEulerFactor` field for
field: the prime over `v`, the Frobenius condition, the inertia invariants and `det(1 − z A)`.

| theorem | statement |
|---|---|
| `artinERH` | `w934547` in the tree's `IsEulerFactor` |
| `invariants_eq_bot` | a representation with no stable subspace but `⊥`, `⊤` and some `ρ g ≠ 1` has no nonzero invariant vector |
| `artinGRH` | for `ρ` nontrivial irreducible: `L(ρ, s)` is entire and `≠ 0` for every `Re s > ½` |
| `artinERH_openai`, `artinGRH_openai` | the same for OpenAI's Artin Euler denominators (`HasArtinEulerFactors`), through `RH.CyclotomicStitch.Artin.isEulerFactor_of_hasArtinEulerFactors` |
| `artinL_entire_zeros_on_line` | the record's Artin door with `artinHolomorphy` supplied |

So the zeros of Artin L-functions are on the line, and Re s ≥ 1 needed no separate argument: `w934547` places every zero
with `Re s > 0`. OpenAI's `ArtinCriticalStrip` asks only that no zero or pole lies in the strip off the line;
`artinGRH_openai` gives no zero on the whole of `Re s > ½` and no pole.

A constant-closure walk (a quick test through stdin): `artinGRH` and `artinGRH_openai` reach `w920300.v556251.w640480`
and none of OpenAI's `dedekindZeta_criticalLine`, `artinCriticalStrip_of_criticalLine` or `gainLowerBound`, nor
grh-compact's `New.grh`, nor the port's ERH `w493061.w765667`. The filled door `artinL_entire_zeros_on_line` reaches
OpenAI's `dedekindZeta_criticalLine` and `artinCriticalStrip_of_criticalLine`, which is how that door was written.

Dirichlet GRH from it: `DirichletGRH.lean`, below.

## GRH for Dirichlet L-functions from the Artin ERH (`DirichletGRH.lean`)

A Dirichlet character `χ mod N` is the one-dimensional representation `galRep N χ` of `Gal(ℚ(ζ_N)/ℚ) ≃ (ℤ/N)ˣ`
(`RH.CyclotomicStitch.Artin.galRep`). The steps:

- Euler factors `P` of `galRep N χ` at every prime exist (project-zeros' `w920300.v556251.w750324`, first half).
- `artinERH` gives an entire `f` with every zero of `Re s > 0` on `Re s = ½` and `∏_v P_v(p^{−s})⁻¹ = f(s)/(s − 1)^m` on
  `Re s > 1`.
- `det_one_sub_smul_scalar`, `eulerFactor_galRep_shape`: the representation is one-dimensional, so every Euler factor
  at every prime is `(1 − z c)^d` with `‖c‖ ≤ 1` (`c` a value of `χ`, `d` the dimension of the inertia invariants).
- `eulerFactor_galRep_unramified`: at `p ∤ N` it is `1 − χ(p) z`. Alpöge's prime over `p` and Frobenius become a place
  and an arithmetic Frobenius in Mathlib's sense. `frob_data` and `RH.OpenAIERH.Join.galEquivZMod_eq_of_frob` make the
  Frobenius `p mod N`, and `galEquivZMod_inertia` makes the inertia trivial.
- `dirichlet_zero_re`: let `E(s) = ∏_{p ∣ N} P_p(p^{−s})`. It is entire and has no zero on `Re s > 0`
  (`one_sub_mul_pow_ne_zero`, `norm_absNorm_cpow_lt_one`). Mathlib's Euler product gives
  `L(χ, s) = E(s) f(s)/(s − 1)^m` on `Re s > 1`, since at `p ∣ N` Mathlib's factor is 1. The identity theorem carries
  this to `ℂ ∖ {1}`, so every zero `s ≠ 1` of `L(χ, s)` with `Re s > 0` has `Re s = ½`.
- `dirichletCriticalLine`: OpenAI's Dirichlet node.
- `generalized_riemann_hypothesis`: the statement of the GRH root, by door (b). Door (b) uses only Mathlib's
  nonvanishing of `L(χ, s)` on `Re s ≥ 1`.

A constant-closure walk of `generalized_riemann_hypothesis` (198,283 constants; a quick test through stdin) found:

- It reaches `w920300.v556251.w640480` (the Artin ERH) and `w920300.v556251.w750324` (the Euler factors).
- It reaches none of OpenAI's `dedekindZeta_criticalLine`, `heckeCriticalStrip_of_criticalLine`,
  `artinCriticalStrip_of_criticalLine` or `gainLowerBound`. Nor does it reach grh-compact's `New.grh`, the tree's
  `heckeOfDirichlet`, or the port's ERH `w493061.w765667`.
- From OpenAI's port it uses 13 theorems:
  - the 9 Mathlib renames of `OAI.PortShim` (listed above);
  - `FinPlace.prime_mem_iff`, `FinPlace.natCast_mem`, `FinPlace.intCast_mem` and an `SMulCommClass` instance of
    `OAI.NumberTheory.Transcendence.Arith`: the residue prime of a place, through `frob_data` and the tree's
    `galEquivZMod_eq_of_frob`.

The GRH root's statement now rests on three independent bodies of proof in the tree:
- grh-compact's `New.grh`, the root's own proof;
- OpenAI's Theorem 1.1, through their Hecke corollary (`RH.BilliardBound.generalizedRH_openai`) or their Artin
  corollary (`RH.CyclotomicStitch.Artin.generalizedRH_artin`);
- project-zeros: its ERH with OpenAI's Hecke corollary (`RH.AlpogePortErh.generalized_riemann_hypothesis`), and its
  Artin ERH alone (here, the first route that rests on project-zeros and Mathlib only).
