# alpoge_port_targets: Alpöge's proofs of Artin holomorphy and Dedekind's conjecture (project-zeros) on the tree's statements (2026-12-24)

Tom, 2026-12-24: "Join them here", after `../alpoge_port_erh/` joined the port's ERH. These are the port's other three
targets.

## Where the Lean went

- The module is `Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean`,
  `Vendor.Whole.Dec24.AlpogePortTargets.ArtinDedekind`, namespace `RH.AlpogePortTargets`, 11 theorems.
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- It builds in 22 s at a peak of about 8.2 GB, once the port is built.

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
line. That file is another session's and is not committed yet, so it is not imported here. Applied to `artinHolomorphy`,
it closes once it is in.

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
