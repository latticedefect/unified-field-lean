Anderson, Bateman, Herzog, Turok, *On divergences in a four-derivative scalar field theory*, arXiv:2608.12210 (v1, 12 Aug 2026); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2026_anderson_bateman_herzog_turok_four_derivative_scalar_2608.12210.txt` (1509 lines, whole: body, conclusion, acknowledgments; references scanned).

## Read in full against the tree, 2026-12-28

**The text copy.** Equations are numbered by section, (2.1)–(6.28); the arXiv HTML numbers them 1–84 and
`TUROK_RECENT_READING.md` uses that: its (1)–(21) are (2.1)–(2.21), (22)–(34) are (3.1)–(3.13), (35)–(48) are (4.1)–(4.14),
(49)–(56) are (5.1)–(5.8), (57)–(84) are (6.1)–(6.28). Feynman diagrams in (2.2), (2.4), (4.2), (4.7), (4.9), (4.11) are
lost. The coefficient tables (6.4)–(6.14) and (6.26)–(6.27) are layout-damaged; the bracket glyphs around groups of terms
are partly lost, so signs in front of bracketed groups were read from the pattern of (6.13) and checked against (2.19).

### (a) What the paper does

**Setting.** Holdom's shift-symmetric four-derivative scalar, mass dimension zero: free action (2.1)
`S = −½∫(□σ)²`, the massless dipole ghost, propagator (2.2) `−i/(p² + iε)²`; with interactions (2.3)
`L = −½σ□²σ + λ₃(∂σ)²□σ + λ₄(∂σ)⁴`.

**Derived.**
- Feynman rules (2.4)–(2.6); (2.7) on `p₃ = −p₁ − p₂` the cubic vertex is `2(p₁·p₂)² − 2p₁²p₂² = −2 det Gram(p₁, p₂)`,
  so it scales quadratically with each momentum.
- Renormalisation in MS (2.8)–(2.21); `β_i^{(ℓ)} = ℓλ_i K_ε^{(1)}(δ_i^{(ℓ)})` (2.19), where the `δ_i` belong to `Z₃`, `Z₄`
  (`Z₁ = Z_σ^{3/2}Z₃`, `Z₂ = Z_σ²Z₄`).
- §3: naive degree of divergence 4 for every graph (3.1)–(3.3); effective degree `ω = 4 − n − v₃,₁` (3.6), so only
  `n ≤ 4` diverge; `n₄ ≥ n − 2` (3.8); the structural theorem (3.9)–(3.11). With `λ₄ = 0`, `Z₁ = Z₃Z_σ^{3/2} = 1` to all
  orders (3.12), from the Gram form of the cubic vertex; the theory is then Galileon invariant (3.13).
- §4: off-shell Euclidean correlators are IR finite to all orders, `ω_IR^min(G/γ) ≥ m` (4.6), because every vertex is at
  least linear in each adjacent momentum (shift symmetry); the double-bubble example (4.7)–(4.14).
- §5: on Holdom's line `λ₄ = −½λ₃²`, `λ₃ = −λ`, the density is a perfect square (5.1) `L_PS = −½(□σ + λ(∂σ)²)²`. With
  the `O(2)` model (5.2) and its `O(1, 1)` form (5.3) `L_ΩΥ = ∂Ω∂Υ − (g/6)(ΩΥ)²`, integrating out `Υ` on `Ω > 0` and setting
  (5.5) `Ω = e^{λσ}` gives (5.4) the perfect-square path integral, with (5.6) `λ² = −g/3` and (5.7)
  `β_λ = −(1/6λ)β_g|_{g = −3λ²}`. The shift symmetry is the scale symmetry `SO↑(1, 1)`.
- §6: counterterms to three loops (6.4)–(6.12); `β₃`, `β₄`, `γ_σ` (6.13)–(6.15); on the line, `β_λ = −(ε/2)λ − 5λ³ − 30λ⁵ −
  (192ζ₃ + 617/2)λ⁷` (6.17) and `γ_σ` (6.18); `δ_σ = δ₁ = δ₂` on the line (6.19), so `Z_σ = Z₁ = Z₂` (6.20),
  `Z₄ = Z₃² = Z_σ⁻¹` (6.21); `L = −(Z_σ/2)(□σ + λ(∂σ)²)²` (6.22); agreement with the six-loop `O(2)` beta function at three
  loops (6.26), hence `β_λ` to six loops (6.27); `γ_σ = ε/2 + β_λ/λ` (6.28).
- Checked by hand here, from the printed tables: on the line the one- and two-loop counterterms give `10λ²/ε` and `30λ⁴/ε`
  in all three of `δ_σ`, `δ₁`, `δ₂`, with the `1/ε²` terms cancelling at two loops; (6.17) follows from (6.26) through (5.7)
  (`1851/6 = 617/2`). From (2.19) with `Z₄ = Z₂Z_σ^{−2}`, the two-loop part of `β₄` is
  `−[(2120/9)λ₃⁴λ₄ + (1040/3)λ₃²λ₄² − (80/9)λ₄³]`; the printed (6.14), read on the pattern of (6.13), has `+ (80/9)λ₄³` inside
  the bracket, which is the sign error the earlier READ_NOTE's audit reports. The three-loop `1/ε²` sign in (6.12) that the
  audit also reports was not rechecked here.

**Proposed, not derived.** That (5.8), `Z₃Z_σ^{1/2} = Z₄Z_σ = 1`, holds to all orders because of the diffeomorphism Ward identity
of the conformally flat limit of quadratic gravity (companion paper [3], not out); that the perfect-square theory is that
limit; that the off-shell IR finiteness plus perturbative unitarity (forthcoming [96]) gives on-shell finiteness through a
KLN-type theorem; that the positive Euclidean action allows a lattice continuum limit. The `O(1, 1) → O(2)` step uses that
the beta function does not depend on the field-space metric.

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (2.5), (2.7) | `V₃(p₁, p₂, −p₁ − p₂) = 2(p₁·p₂)² − 2p₁²p₂² = −2 det Gram` | `RH.TurokRecent.cubic_vertex`, `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:46`: for a symmetric bilinear form `B` on a real vector space, `B p₁ p₂ * B (-p₁ - p₂) (-p₁ - p₂) + B p₁ (-p₁ - p₂) * B p₂ p₂ + B p₂ (-p₁ - p₂) * B p₁ p₁ = 2 * B p₁ p₂ ^ 2 - 2 * (B p₁ p₁ * B p₂ p₂) ∧ 2 * B p₁ p₂ ^ 2 - 2 * (B p₁ p₁ * B p₂ p₂) = ((2 * B p₁ p₂) ^ 2 - 4 * B p₁ p₁ * B p₂ p₂) / 2` | same statement | the Lean holds for any symmetric bilinear form and adds the rewriting as half a discriminant |
| (2.7), read as "half a discriminant" | — | `RH.HartnollTurok.turok_eq6_wdw`, `HartnollTurok.lean:159` (the sign of `(3κ)² − 4λr` sorts Turok's universes) | analogy only | the vertex's quadratic is `|xp₁ + yp₂|² = p₁²x² + 2p₁·p₂ xy + p₂²y²`, which every pair of vectors has; setting `λ = p₁²`, `3κ = 2p₁·p₂`, `r = p₂²` is a renaming, and for Euclidean momenta Cauchy–Schwarz fixes the sign |
| (2.3), (5.1), (6.16) | `λ₄ = −½λ₃²`, `λ₃ = −λ` makes `L` the perfect square `−½(□σ + λ(∂σ)²)²` | `RH.TurokRecent.perfect_square_line`, `TurokRecent.lean:58`: `-(1 / 2) * (X + lam * Y) ^ 2 = -(1 / 2) * X ^ 2 + -lam * (Y * X) + -(1 / 2) * (-lam) ^ 2 * Y ^ 2` | same statement | algebra in `X = □σ`, `Y = (∂σ)²`; (2.3) has `σ□²σ`, equal to `(□σ)²` only after integration by parts; the RG invariance of the line, the paper's content, is not in Lean |
| (5.4), (5.5) | `Ω = e^{λσ}` turns the perfect square into `(□Ω/Ω)²/λ²` | `RH.SharedLink.host_curvature`, `Vendor/Whole/Dec25/WeakCoupling/OnePrinciple.lean:45`: `((∑ i, ε i * (lam * Real.exp (lam * σ₀) * (s'' i + lam * s' i ^ 2))) / (lam * Real.exp (lam * σ₀))) ^ 2 = (∑ i, ε i * s'' i + lam * ∑ i, ε i * s' i ^ 2) ^ 2` | same statement | pointwise, with signed directions; the path-integral measure `DΩ/Ω` and the integration over `Υ` are not in Lean |
| (5.3)–(5.6) and Bateman–Turok's ghost symmetry | `O(1, 1)` light-cone fields `Ω`, `Υ`; on shell `Υ = □Ω/(λΩ)² = e^{−λσ}(□σ + λ(∂σ)²)` | `RH.TurokRecent.ghost_swap`, `TurokRecent.lean:66`: `(hl : lam ≠ 0) (hW : 0 < W) : Real.exp (lam * (-φ + Real.log W / lam)) / lam = Real.exp (-(lam * φ)) * W / lam` | same object, different statement | an identity of exponentials; with `Ω = e^{λφ}/λ` it says `Ω(φ′) = Υ(φ)/λ`, the other null field up to the constant `1/λ` (a scale transformation, the shift symmetry); `Υ` is not defined in Lean |
| (2.2) | the dipole propagator `−i/(p² + iε)²`, a double pole | `RH.TurokRecent.two_pole`, `TurokRecent.lean:74`: `(hα : X ≠ α) (hβ : X ≠ β) (hαβ : α ≠ β) : 1 / ((X - α) * (X - β)) = 1 / (α - β) * (1 / (X - α) - 1 / (X - β))` | analogy only | the Lean excludes `α = β`, which is the paper's case; no limit is stated |
| (2.1), (3.13) | the free equation `□²σ = 0` with the shift and Galileon symmetries | `RH.BrandtCells.ker_Hsq`, `Vendor/Whole/Dec18/TurokCmHartnollMp/BrandtCells.lean:145`: `(h : (Hlap * Hlap).map (Int.cast : ℤ → ℚ) *ᵥ v = 0) : ∃ c : ℚ, v = fun _ => c` | analogy only | on the level-167 graph the kernel of the squared Laplacian is the constants; on `ℝ⁴` the kernel of `□²` is infinite-dimensional (it contains `x^μ`, the Galileon modes) |
| §5, (5.8), §7 | one symmetry fixes the action to one square with one coupling | `RH.SharedLink.action_is_square`, `OnePrinciple.lean:119`: `wilsonAction 2 L β U = β / 2 * ∑ x, ∑ μ, ∑ ν ∈ univ.filter (μ < ·), gapSq (plaquetteHolonomy U x μ ν)`; `RH.SharedLink.frame_blind`, `:88`; `RH.SharedLink.self_force`, `:149`: `gapSq (U * V * U⁻¹ * V⁻¹) = 4 * ((c2 U * c3 V - c3 U * c2 V) ^ 2 + …)` | analogy only | the tree's square is Wilson's SU(2) plaquette action; its self-interaction comes from non-commuting links, the paper's from the one coupling `λ` of an abelian scale symmetry; the file says so ("his continuous turns form one line and commute") |
| (3.12), (5.8), (6.20)–(6.21) | `Z₁ = 1` at `λ₄ = 0`; `Z_σ = Z₁ = Z₂` on the line | none | — | no renormalisation constants in Lean; the thesis's "Ward identity" `RH.BrandtCells.ward` (`BrandtCells.lean:42`, `brandt167 *ᵥ (fun _ => 1) = fun _ => 3`) is a row sum, a different object |

Searched with no further hit (`rg --no-ignore -i`, `*.lean`): `Holdom`, `Galileon`, `dipole ghost`, `Ostrogradsky` (no hit outside
the ghost-parity files), `negative coupling` (only `OnePrinciple.lean`'s docstring), `perfect square` (other uses: Friedmann's
extremal case, the electron's angular momentum, the Brandt and Weil files).

### (c) What each side has that the other lacks

- **The library's entries for this paper are algebraic identities the paper writes in one line**: the vertex as a Gram
  determinant, the perfect square, `□Ω = λΩ(□σ + λ(∂σ)²)`. What the paper proves with them (all-order `Z₁ = 1`, the structural
  theorem, IR finiteness, the RG invariance of the square, the map to `φ⁴` at negative coupling) has no Lean counterpart.
- **The discriminant reading is not a join.** `cubic_vertex`'s second clause is the general fact that the Gram determinant of
  two vectors is `−¼` the discriminant of the form `|xp₁ + yp₂|²`. Matching that form to Boyle–Turok's Friedmann form renames
  coefficients; nothing physical carries across, and in Euclidean kinematics the sign is fixed by Cauchy–Schwarz.
- **The paper's open question has a lattice analogue in the tree.** The authors ask for other cases where one symmetry
  pins an action to a single square, and they hope for a lattice continuum limit. The tree has the lattice version for SU(2):
  `action_is_square` and `no_action_iff` give the square; `self_force` and `no_self_force_iff` show that it acts on itself
  only through what does not commute. OnePrinciple's table runs the paper's seven steps against Wilson's lattice and marks
  step 6 (strong coupling at long distance) open on both sides. That is the useful contact: the tree's YM work is a lattice
  test bed of the kind the paper asks for, though not for this theory.
- **What the paper has and the tree lacks:** all renormalisation (counterterms, beta functions, anomalous dimension), the
  structural theorem, IR finiteness, the `O(1, 1)` embedding and the coupling map `g = −3λ²`.

### (d) What is going on

This is the ghost half of Turok's programme. BTV need 36 four-derivative scalars. This paper shows that the four-derivative
scalar is renormalisable, IR finite off shell and asymptotically free, and that on one line its action stays a perfect
square under renormalisation. The authors credit the protection of the square to a gravitational Ward identity: the theory
is the conformally flat limit of quadratic gravity, where the only local term is `R²`. The tree touches the paper at the
algebra (`cubic_vertex`, `perfect_square_line`, `host_curvature`) and in one structural parallel. OnePrinciple carries
Turok's "one symmetry, one square, one coupling" onto Wilson's SU(2) lattice and finds where it parts: Turok's self-coupling
comes from an abelian scale symmetry, the lattice's from non-commuting links. The earlier record's reading of the cubic
vertex as Turok's cosmological discriminant is a renaming, not a link. What the paper needs most (the Ward identity's
all-order proof, positivity beyond tree level) is not in the tree in any form.

### Earlier claims that did not hold, or held only in part

- `TUROK_RECENT_READING.md` finding 1: "Turok's cubic vertex is half a discriminant … the same discriminant that sorts his
  universes into close to flat, Einstein static and far from flat, and that is Hartnoll–Yang's Casimir". The identity holds
  (`cubic_vertex`); "the same discriminant" is a renaming of coefficients (see (c)). `scripts/hartnollview.py` §rec-s repeats
  it ("half the quadratic's discriminant").
- `TUROK_RECENT_READING.md`, table for 2609.11750, rows (4), (5), (65)–(67): "`two_pole` (the double pole is the limit `α = β`)".
  `two_pole` assumes `α ≠ β`; no limit is in Lean.
- `TUROK_RECENT_READING.md`, row (1): "`RH.BrandtCells.ker_Hsq` is the record's finite perfect square `H²`". The statement is
  that `ker H² =` constants on a connected 15-vertex graph; it is not about a perfect-square Lagrangian.
- `TurokRecent.lean` docstring (l. 20) for `ghost_swap`, "the ghost symmetry carries `Ω = e^{λφ}/λ` to the other null field":
  with the normalisations in Bateman–Turok as recorded (`Υ = □Ω/(λΩ)² = e^{−λφ}W`), the Lean's right side is `Υ/λ`, i.e. the
  other null field up to a constant factor; the Lean does not mention `Υ`.
- `2026_anderson_bateman_herzog_turok_four_derivative_scalar_2608.12210_READ_NOTE.md`, "second reading" §(iii) item 1 ("The
  Krein ghost parity IS the horizon (CPT) involution") and item 2 ("Perelman's entropy identity protects the mass gap"):
  identifications of the thesis, not supported by any Lean statement found; the tree's own `OVERLAP.md` refutes "ghost parity
  = sheet swap" (the one negative direction of the Brandt pencil is the photon, which the swap fixes). Its audit item (ii)
  typo 1 agrees with the derivation above.
