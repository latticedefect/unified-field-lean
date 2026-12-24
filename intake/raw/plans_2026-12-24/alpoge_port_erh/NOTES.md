# alpoge_port_erh: Alpöge's proof of ERH (project-zeros) on the tree's statements (2026-12-24)

Tom, 2026-12-24: "Join ERH here", after the port `../../plans_2026-12-23/alpoge_zeros_port/` built at our pin.

## Where the Lean went

- The module is `Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean`, `Vendor.Whole.Dec24.AlpogePortErh.PortErh`, namespace
  `RH.AlpogePortErh`, 10 theorems.
- Every theorem is on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).
- It builds in 24 s at a peak of about 8.5 GB, once the port and its other imports are built.

## The join

project-zeros' `ExtendedRiemannHypothesis.Statement` and the tree's `Alpoge.ExtendedRiemannHypothesis.Statement`
(`Vendor/Whole/Dec13/AlpogeStatements/`) are the same text, both on Mathlib's `NumberField.dedekindZeta`. `statement_eq`
proves them equal by `rfl`. The port's proof of the first, `w493061.w765667`, is then fed to the tree's doors that take
the second:

| theorem | statement | door |
|---|---|---|
| `erh` | `Alpoge.ExtendedRiemannHypothesis.Statement` | `w493061.w765667` |
| `criticalLine` | OpenAI's `CriticalLine` (their Theorem 1.1's statement) | `RH.AlpogeStatements.criticalLine_of_alpoge` |
| `noZeroRightOfOne` | no entire `(s − 1) ζ_K` vanishes on `Re s ≥ 1` | `RH.AlpogeStatements.noZeroRightOfOne_of_alpoge` |
| `heckeCriticalStrip` | OpenAI's `HeckeCriticalStrip` | `RH.OpenAIERH.heckeCriticalStrip_of_criticalLine` |
| `artinCriticalStrip` | OpenAI's `ArtinCriticalStrip` | `RH.OpenAIERH.artinCriticalStrip_of_criticalLine` |
| `dirichletCriticalLine` | `RH.OpenAIERH.DirichletCriticalLine` | `dirichletCriticalLine_of_heckeCriticalStrip` with `RH.BilliardBound.heckeOfDirichlet` |
| `generalized_riemann_hypothesis` | `type_of% @RH.generalized_riemann_hypothesis` | door (b), `generalized_riemann_hypothesis_of_dirichletCriticalLine` |
| `riemann_hypothesis` | Mathlib's `RiemannHypothesis` | `RH.AlpogeStatements.riemannHypothesis_of_alpoge` |
| `fc` | Formal Conjectures' ERH for every number field `K` | `RH.ERHBridge.ERHBridge.fc_of_alpoge` |

## Which proofs they rest on

A quick test walked each theorem's constant closure (types and values, theorems included). It ran through stdin, so
there is no file:

- `erh`, `riemann_hypothesis` and `fc` reach `w493061.w765667`. They reach none of OpenAI's `dedekindZeta_criticalLine`
  (their Theorem 1.1), `gainLowerBound` or grh-compact's `New.grh`. `RH.DedekindLine.alpoge_erh` is not in the
  module's environment.
- `generalized_riemann_hypothesis` reaches `w493061.w765667`, OpenAI's `heckeCriticalStrip_of_criticalLine` (their
  Corollary 1.2, which takes `CriticalLine` as its input) and `RH.BilliardBound.heckeOfDirichlet`. It reaches none of
  the three above.

So the tree now has the statements of both roots three ways:
- by OpenAI's Theorem 1.1;
- by grh-compact's `New.grh`;
- by project-zeros' ERH, here.

The two roots' own constants are unchanged: `RH.riemann_hypothesis` runs through `widen_core_ge_three`, and
`RH.generalized_riemann_hypothesis` is `New.grh`.

## What importing the port beside the tree needed

Lean refuses to import two modules that declare one name. Two names of the port's shims had a second copy in the tree:
- `Measurable.of_eval`, in `OAI.PortShim2`;
- `Polynomial.add_divByMonic`, in `Vendor.Whole.Dec19.MordellWeil.MathlibPolynomialDiv`.

The port now uses the tree's copies (`-- PORT:` lines, the port's NOTES). A scan of every built `.olean` in
`.lake/build/lib/lean` (6,418 of the port's, 27,755 others, no read failed) found no other shared name, apart from
auto-generated `eq_n` and `congr_simp` lemmas, which Lean allows in several modules. Rebuilding the port after the
change took 6,303 s.

## Not done here

- project-zeros' other three targets on the tree's statements: Artin holomorphy against `Alpoge.ArtinHolomorphy.Statement`,
  and the Dedekind quotient and compositum against `Alpoge.DedekindConjecture`.
- `RH.ErhFill`'s list of proved inputs still names `RH.DedekindLine.alpoge_erh` for Alpöge's statement. Both proofs prove
  the one proposition, so nothing it fills changes.
