# rotor_lee_yang: Lee–Yang for rotors coupled by a Hecke operator (2026-12-23)

Tom, 2026-12-23, with the link https://hexagonmath.org/2612.05780v1: "does this help our lee yang work?", then "Add the Hecke
join".

The Lean is in the tree: `Vendor/Whole/Dec23/RotorLeeYang/HeckeRotor.lean`, module `Vendor.Whole.Dec23.RotorLeeYang.HeckeRotor`,
namespace `RH.RotorLeeYang`, imported by `Vendor.lean`; on `RH.HeckeLeeYang` (`flux`, `flux_symm`, `flux_nonneg`) and Mathlib.
`Axioms.lean` here prints the axioms of its 3 theorems into `axioms.out`: all `[propext, Classical.choice, Quot.sound]`.

## Source

I. D'Ambrosio, "Partition function zeros of ferromagnetic classical rotors with any number of components are purely imaginary",
hexagon:2612.05780v1 (22 December 2026, CC BY 4.0, 21 pp.), read in full from its LaTeX. Its page says: text primarily
AI-generated, no part checked and understood by a human. Its Lean is at
`github.com/Nth-Research-Collective/research`, `projects/lee-yang-rotors/lean` (commit 85a81da1; Lean 4.32.2, Mathlib v4.32.2;
12,725 lines): a text search finds no `sorry`, `axiom` or `native_decide`. **It was not built here**, and nothing of it is copied:
the definitions in `HeckeRotor.lean` are written for this tree.

## The two named hypotheses

| Name | The paper's statement |
|---|---|
| `LeeYangRotors` | Theorem 1.1, second part (`Challenge.Thm_1_1_b`) |
| `RotorDecay` | Corollary 1.5(c) (`Challenge.Cor_1_5_c`) |

Checked in Lean on our pin against the paper's statement file (`LeeYang/Challenge.lean`, which has no proofs): each is its
statement at `Type`, by `Iff.rfl`. Neither is proved in this tree, so the two theorems below are conditional on them.

## What it says

| Theorem | Statement |
|---|---|
| `hecke_rotor_zeros` | from `LeeYangRotors`: for every reciprocal gluing `B ≥ 0`, every `β ≥ 0` and every number of components `D ≥ 2`, the zeros in a uniform field are purely imaginary |
| `flux_row_le` | the row sums of `β · flux` are at most `β N` for weights in `[0, 1]` and rows of `B` at most `N`; no hypothesis from the paper |
| `hecke_rotor_decay` | from `RotorDecay`: in a uniform field with `Re z > 0` the truncated correlations of the rotors decay as `A e^{-μ d}`, with `A, μ` depending on `D, β, N, z` and not on the number of classes |

`RH.HeckeLeeYang.leeYang_circle` is the same statement for Ising spins (`D = 1`), with no hypothesis. A Brandt matrix `B(p)`
has rows summing to `p + 1` and weights `1/w_i ≤ 1`, so at a fixed prime the rate is one for every level.

## What the paper does not give the record

- **`ξ`.** Rotor partition functions are a new family with real zeros in `t` (`z = it`), but the doors
  (`RH.ConnectLeeYang.rh_iff_realRooted_approximants`, `RH.ConnectRuelle.XiIsLeeYangLimit`) are open at the convergence to
  `ξ`, and the paper says nothing about it.
- **The 4D gap.** Its zeros are in an external field; the inputs of `ym_gap` are the ratios of the transfer
  (`FoldTrajectory.RatioBaseAt`) and zeros in the complex coupling (`VitaliDoor.StripBoundAt`). Its decay needs a nonzero field.
- **Its method on a plaquette.** The proof integrates out one spin at a time and needs each factor zero-free on the tube
  `Re s₁ > |Im s_⊥|` of the complex sphere. For `D = 4` a point of the sphere is `g ∈ SL₂(ℂ)` and the tube is `g + g* > 0`
  (`g + g* = 2(Re s₁ − Im s_⊥ · σ)`), the condition `Matrix.IsAccretive` of `Ports/GrhCompact`. The pair factor
  `1 + ε tr(g h⁻¹)/2` has no zero there for `0 ≤ ε ≤ 1` (its Lemma 2.2). The plaquette factor has: at `g = diag(w, w⁻¹)`,
  `w = e^{iπ/4 − t}`, which is in the tube, `1 + ε tr(g⁴)/2 = 1 − ε cosh 4t`, zero at `cosh 4t = 1/ε`. So the method does not
  pass to the Wilson action; this does not say that the statement fails there.

## Open

`LeeYangRotors` and `RotorDecay` in this tree.
