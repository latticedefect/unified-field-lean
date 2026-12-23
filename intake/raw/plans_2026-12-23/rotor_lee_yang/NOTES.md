# rotor_lee_yang: Lee–Yang for rotors coupled by a Hecke operator (2026-12-23)

Tom, 2026-12-23, with the link https://hexagonmath.org/2612.05780v1: "does this help our lee yang work?", "Add the Hecke join",
"Start the proof".

The Lean is in the tree: `Vendor/Whole/Dec23/RotorLeeYang/`, modules `Vendor.Whole.Dec23.RotorLeeYang.*`, namespace
`RH.RotorLeeYang`, imported by `Vendor.lean`. `Axioms.lean` here prints the axioms of its 213 theorems into `axioms.out`: all
`[propext, Classical.choice, Quot.sound]`.

## Source

I. D'Ambrosio, "Partition function zeros of ferromagnetic classical rotors with any number of components are purely imaginary",
hexagon:2612.05780v1 (22 December 2026, CC BY 4.0, 21 pp.), read in full from its LaTeX. Its page says: text primarily
AI-generated, no part checked and understood by a human. Its Lean is at
`github.com/Nth-Research-Collective/research`, `projects/lee-yang-rotors/lean` (commit 85a81da1; Lean 4.32.2, Mathlib v4.32.2;
12,725 lines): a text search finds no `sorry`, `axiom` or `native_decide`. **It was not built here**, and nothing of it is copied:
its written proof was the map, and the definitions and proofs in this folder are written for this tree. Of its Lean only the
statement file and the check file were read.

## What is proved

| Theorem | Statement |
|---|---|
| **`leeYangRotors`** | for every `D ≥ 2`, every finite set of rotors, `J x y = J y x ≥ 0`, `c ≥ 0` and unit vector `e`, the zeros in `z` of the partition function in the field `z c_x e` are purely imaginary; no hypothesis |
| `hecke_rotor_zeros'` | so for every reciprocal gluing `B ≥ 0` and every `β ≥ 0`: every Hecke operator of every genus |
| `grace` | a polynomial homogeneous in `(X₀, X)` with no zero on the cone over the closed Lie ball has a mean over the real sphere that is not zero |
| `heat_closure`, `no_first_zero` | the heat flow on the sphere creates no zeros in the Lie ball |
| `flux_row_le` | the row sums of `β · flux` are at most `β N` for weights in `[0, 1]` and rows of `B` at most `N` |
| `hecke_rotor_decay` | from the named `RotorDecay`: the truncated correlations decay as `A e^{-μ d}` in a uniform field with `Re z > 0`, with `A, μ` depending on `D, β, N, z` and not on the number of classes |

`LeeYangRotors` is the paper's Theorem 1.1, second part (`Challenge.Thm_1_1_b`), and `RotorDecay` its Corollary 1.5(c)
(`Challenge.Cor_1_5_c`): each is its statement at `Type`, by `Iff.rfl` in Lean on our pin against the paper's statement file, and
`leeYangRotors` was accepted there as a proof of `Challenge.Thm_1_1_b`.

`RH.HeckeLeeYang.leeYang_circle` is the statement for Ising spins (`D = 1`). A Brandt matrix `B(p)` has rows summing to `p + 1`
and weights `1/w_i ≤ 1`, so at a fixed prime the rate of `hecke_rotor_decay` is one for every level.

## The proof, module by module

| Module | What it does |
|---|---|
| `Jets` | `P(x + t h) = P(x) + t P'(x)h + t² ρ(x, h, t)` with `ρ` continuous (`exists_jet`); Hurwitz's theorem with a parameter (`hurwitz_param`) |
| `LieBall` | the ball `|q|² < 1`, `2|q|² < 1 + |q·q|²` of the null cone; moving inwards (`ball_mix`); the weights do not vanish on it |
| `FlatTube` | the sign: at a boundary zero of a polynomial with no zero in the flat tube, `Im (□G/∂₀G) ≥ 0` (`flat_sign`) |
| `LorentzFrame` | a Lorentz frame at every boundary point, by one reflection |
| `SphereChart` | the Laplacian of the sphere is `□` in the flat chart (`box_eq_lap`); a curve in the closed ball that follows it (`static_curve`) |
| `HeatFlow` | no first zero for generic starts (Mathlib's dimension form of Sard), then the closure |
| `SphereMean` | rotation invariance, the mean of the Laplacian is zero, the spectral decomposition by division by `X₀` |
| `SphereGrace` | `t → ∞`: the mean is not zero |
| `RotorWeights` | one spin after another |
| `RotorProof` | `M → ∞` by this tree's Vitali and Hurwitz theorems (`RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment`, `RH.Hurwitz.hurwitz_ne_zero`); any direction of the field |

Where it differs from the paper: the ball is given by its two inequalities and never by the Lie norm; the first zero is excluded by
one rescaling and Hurwitz's theorem, not Rouché's; the generic starts are parametrised by subtracting the first-order Taylor
polynomial; the mean of the Laplacian uses rotations rational in the half-tangent; the limit uses Vitali's theorem.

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

`RotorDecay` in this tree; the paper's other statements (fields in the whole tube, anisotropic couplings, `φ⁴`, the pressure).
