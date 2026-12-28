Boyle, Deng, *CPT-Symmetric Kähler–Dirac Fermions*, arXiv:2511.11548 (v1, 14 Nov 2025); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2025_boyle_deng_CPT_symmetric_kahler_dirac_2511.11548.txt` (353 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** All 24 equations are present; (11)–(14), (16)–(20) and (23)–(24) are matrix displays whose layout is
damaged and were read off the fragments. Turok is not an author; Turok is thanked.

### (a) What the paper does

**Setting.** Kähler–Dirac (KD) fermions: polyform fields `Φ = Σ_p φ_{μ₁…μp} dx^{μ₁}∧…∧dx^{μp}` (1 + 4 + 6 + 4 + 1 = 16
complex components in 4D), with the action (1) `S_KD = ⟨Φ̄|(K − m)Φ⟩`, `K = d − d†`, used on the lattice against fermion
doubling. Signature `(+, −, −, −)`.

**Derived.**
- (2) `(d − d† − m)Φ = 0`, and `−K² = dd† + d†d = □`. (3) `dx^μ → γ^μ` assembles `Φ` into a `4 × 4` matrix `Ψ`; (4) each
  column of `Ψ` obeys Dirac's equation; (5) `S_KD = ∫Tr[Ψ̄(i∂̸ − m)Ψ]` with `Ψ̄ ≡ γ⁰Ψ†γ⁰`, "a crucial extra γ⁰ on the left".
- The symmetry is `Spin(3, 1) × U(2, 2)` with `U(2, 2) = {V | VΛV† = Λ}`, `Λ = diag(1, 1, −1, −1)`; on the diagonal subgroup
  `Ψ` transforms like a polyform.
- (6) diagonalising `γ⁰ = ΩΛΩᵀ`: the action splits into four Dirac Lagrangians with signs `Λ`; two columns have the wrong
  sign, giving negative-norm states under standard quantisation.
- (7)–(10) the KD-Majorana condition `Ψᶜ ≡ (iγ²)Ψ*(iγ²) = Ψ`, Lorentz covariant; it is "a kind of CPT symmetry": the columns of
  `Ψ′` take the form `(ψ₁, ψ₂, −ψ₂ᶜ, ψ₁ᶜ)`.
- (11)–(12) in `2 × 2` blocks, before the condition the symmetry is `Spin(3, 1) × U(2, 2)_L × U(2, 2)_R`; after it, `Spin(3, 1) ×
  U(2, 2)`.
- (13)–(15) a Standard Model generation (16 Weyl spinors with a right-handed neutrino) is four KD-Majorana fields, leptons
  and three colours of quarks (Pati–Salam), with an internal `SU(4)`; gauging `SU(3) ⊂ SU(4)` and `SU(2) × U(1) ⊂ U(2, 2)` gives
  the SM kinetic terms. (16)–(21) the Yukawa couplings as one trace; (22)–(24) the Majorana mass.
- With the KD-Majorana condition the actions on the two sheets are equal; "from the ordinary (single-sheeted) perspective …
  the KD action vanishes identically".

**Proposed, not derived.** That the wrong-sign columns live on a second sheet of spacetime related by PT, equivalently by
`i ↔ −i` (after Donoghue–Menezes), so that both sheets have positive energy and norm; that the KD-Majorana condition is
needed to keep the sheets from interacting; that the forward and backward sheets are after and before the Big Bang, and that
the condition "provides an elegant explanation" of why the bang is a CPT mirror (Boyle–Finn–Turok); that it explains why
infalling particles pair with antiparticles at a black mirror.

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (5)–(6), `U(2, 2)`, `Λ = diag(1, 1, −1, −1)` | half the KD columns have the wrong sign: an indefinite form of signature `(2, 2)` per field | `RH.GhostParity.ZeroHost.krein`, `Vendor/Whole/Nov17/GhostHost.lean:54`: `∑ i, (Z.m i : ℂ) * u i * conj (v (Z.σ i))`; `ZeroHost.kappa`, `:58`; `ZeroHost.krein_kappa_self`, `:81` (`[u, κu] = Σ m_i |u_i|²`) | same object, different statement | both are Krein spaces with a fundamental symmetry; the tree's κ is the reflection of the zeros `ρ ↦ 1 − ρ̄`, the paper's sign is `Λ`, and the paper removes the negative norm by moving those columns to a second sheet, not by κ-positivity |
| (4), "an inversion of the coordinates xµ → −xµ on the Λii = −1 sheet flips the Dirac operator" | the wrong-sign columns are the PT mirror of the right-sign ones | `RH.DiracTwistor.dirac_iff`, `Vendor/Whole/Dec26/DiracTwistor/GammaMatrices.lean:69`: `∑ μ, gam μ *ᵥ coordPartial μ (spinor ξ₀ ξ₁ η₀ η₁) X = 0 ↔ Weyl ξ₀ ξ₁ (ev 1 X) ∧ Weyl η₀ η₁ (ev (-1) X)`, with `gam_clifford` (`:34`) in signature `(+, −, −, −)` | same object, different statement | the tree splits one massless Dirac spinor into two Weyl halves, the second read at the parity mirror `(t, −x, −y, −z)`; the paper splits a `4 × 4` KD matrix into Dirac columns with opposite signs of the action, related by PT |
| "use different square roots of −1 … e^{−ip·x} on this sheet corresponds to e^{ip·x} on the other" | the two sheets are related by complex conjugation | `RH.SpinHalf.reflect_eq_conj_iff`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SpinHalf.lean:176`: `((k - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s ↔ s.re = spinAxis k`; `RH.SpinHalf.turok_swap_conj`, `:216`: `1 / m = (starRingEnd ℂ) m ↔ ‖m‖ = 1` | analogy only | the tree's sheet swap equals complex conjugation only on the line (or the unit circle); the paper's two sheets differ by `i ↔ −i` everywhere |
| Discussion, "forward and backward sheets are 'after' and 'before' the Big Bang" | the KD sheets are Boyle–Turok's two sheets | `RH.GravityLaw.Friedmann.IsUniverse.sheetSwap`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:220`: `IsUniverse Λ K G ρ₀ a I → IsUniverse Λ K G ρ₀ (fun t => -a (-t)) {t | -t ∈ I}` | analogy only | the tree has the cosmological reflection of the background; no fermion, KD or otherwise, is defined on it |
| (13)–(15), §SM | a generation is 16 Weyl spinors = four KD-Majorana fields; three generations | `RH.HartnollTurok.btv_standard_model`, `HartnollTurok.lean:349` (`48 = 4 * 12`, Boyle–Turok–Vaibhav's `n½ = 4n₁` at the SM point) | analogy only | the two papers share the count 48 = 3 × 16; the tree states the arithmetic only |
| (13)–(15), `SU(4) ⊃ SU(3)`, leptons as a fourth copy | three colour copies and one lepton copy, permuted by `SU(4)` | `RH.ColourTime.eight`, `Vendor/Whole/Dec27/ColourTime/ColourTime.lean:124` (eight orthogonal roots of `E₈`: three colour planes turned by triality and one time plane it fixes) | analogy only | `SU(4)` permutes all four copies; triality fixes the time plane; nothing ties the lepton copy to time |
| "the KD action vanishes identically" from one sheet | the two sheets' actions cancel naively | `RH.GravityLaw.KerrMirror.kerr_flux_zero`, `Vendor/Whole/Dec24/GravityLaw/KerrMirror.lean:563` (the Gowdy flux of the Kerr interior over a symmetric interval vanishes by the reflection `Z ↦ −Z`) | analogy only | the same mechanism (a reflection-odd integrand integrates to zero); different objects |

Searched with no hit (`rg --no-ignore -i`, `*.lean`): `Kähler`, `Kahler`, `polyform`, `Hodge.de Rham`, `staggered`, `Pati.Salam`,
`fermion doubl`, `Nielsen.Ninomiya`, `U(2,2)`, `KD.Majorana`. The tree has no Kähler–Dirac field, no `d − d†`, no lattice
fermions.

### (c) What each side has that the other lacks

- **Nothing in the tree is about this paper's object.** The contacts are structural: an indefinite form split by a sign
  (`GhostParity`), a Dirac field read in a mirror (`dirac_iff`), the cosmological reflection (`IsUniverse.sheetSwap`).
- **A difference worth stating.** Boyle–Deng and Bateman–Turok treat negative norm in opposite ways. Bateman–Turok keep one
  Krein space and show positivity of probabilities through a ghost parity κ (weak ghost symmetry). Boyle–Deng move the
  negative-norm columns to a second sheet with the opposite `i`, where they have positive norm. The tree has only the first
  kind (`ZeroHost.weakGhost_nonneg`); and its own ghost-parity record concludes the mechanism does not transfer to the Weil
  form (`plans_2026-11-17/ghost_parity/NOTES.md`, verdict "NEG for transferring Turok's mechanism").
- **What the paper has and the tree lacks:** the KD operator and its square, the `U(2, 2)` symmetry, the KD-Majorana condition,
  the SM in KD form, Yukawa and Majorana terms.
- **What the tree has and the paper lacks:** the Friedmann universe and its reflection derived from Einstein's equations
  (`einstein_iff_turning`, `IsUniverse.sheetSwap`), on which the paper's cosmological reading would have to sit.

### (d) What is going on

Boyle–Deng carry the two-sheeted picture of Boyle and Turok down to fermions. The negative-norm half of a Kähler–Dirac field
becomes the mirror sheet, the KD-Majorana condition pairs every particle with an antiparticle there, and the authors read
this as the reason the bang is a CPT mirror and the reason black mirrors pair infalling particles. In the tree the sheet swap
lives on the background, not on fields. The Friedmann universe is invariant under `a(η) ↦ −a(−η)`. Turok's modulus swap is
the Frobenius pair swap. The swap equals complex conjugation only on the critical line or the unit circle. The paper's
`i ↔ −i` between sheets would be a global version of what the tree has only on that locus. No fermion lives on the tree's
two sheets, so the paper's main claim (the KD-Majorana condition explains the CPT mirror) has nothing in Lean to stand on or
against.

### Earlier claims that did not hold, or held only in part

- `15_2511.11548_CPT_symmetric_kahler_dirac_boyle_deng_2025_READ.md` was not part of the Lean record and makes no Lean claim
  (checked: it lists the paper's equations and objects). No claim there is contradicted by the text.
- `TUROK_RECENT_READING.md` lists this paper as "not read". It is read here.
