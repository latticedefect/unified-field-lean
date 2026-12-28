Bateman, Turok, *Escape from Ostrogradsky via Hidden Ghost Parity*, arXiv:2607.00096 (v1, 30 Jun 2026); **no full text is on disk** (searched the repository for `2607.00096`, `ghost_parity`, `hidden_ghost`; the earlier reading cites `Refs/_inbox/2607.00096v1.txt`, which is not in this tree). Worked from the two read notes, `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2026_bateman_turok_hidden_ghost_parity_2607.00096_READ_NOTE.md` (Aug 2026) and `…/1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md` (Sep 2026, equation by equation), and from `RH.GhostParity`.

## Read against the tree from the read notes, 2026-12-28

**Status of what follows.** Every statement of the paper below is as the two notes record it; none could be checked
against the paper's text. Where the notes give the paper's normalisations, those were used to check the Lean.

### (a) What the paper does (as recorded)

**Setting.** The perfect-square theory (2) `S_φ = −½∫(□φ + λ(∂φ)²)²`, quantised covariantly with the spectral condition
kept (`p⁰ > 0` for every particle state) and the Hilbert space replaced by a Krein space (1) `K = K₊ ⊕ K₋`, `κK± = ±K±`.

**Derived (as recorded).**
- (3)–(5): `Δ(x) = −(1/8π)ε(x⁰)θ(x²)`, `W̃(p) = θ(p⁰)δ₁′(p²)`; the derivative of a delta makes the inner product indefinite;
  coherent states have `⟨f|Ĥ|f⟩` unbounded below (App. A).
- (6) the generalised Born rule `Prob(A) = tr(A†A) = tr(S†P_out S P_in)`; additivity, conservation (pseudo-unitarity);
  ghost-symmetric `B = κBκ` gives `tr(B†κBκ) ≥ 0`; (7)–(8) weak ghost symmetry: `A = B + C` with `C` null and orthogonal to `B`
  gives `Prob(A) = tr(B†κBκ) ≥ 0`.
- (9)–(13): the elastic cross section from the Born rule, differentiating in independent external masses before going on
  shell, `dσ/dΩ = 3λ⁴/(32π²s)` (Holdom's value).
- §IV: `Ω = λ⁻¹e^{λφ}`, `S_Ω = −(1/2λ²)∫(□Ω/Ω)²`; (14) the `O(1, 1)` model `S₁,₁ = ∫(∂Ω∂Υ + ½λ²Ω²Υ²)`; integrating out
  `Υ = □Ω/(λΩ)² = λ⁻¹e^{−2λφ}□e^{λφ}` recovers `S_φ` with `DΩ/Ω ∝ Dφ`; `O(1, 1) ≅ SO⁺(1, 1) ⋊ K₄`, the scale part
  `(Ω, Υ) ↦ (e^σΩ, e^{−σ}Υ)` is the shift symmetry, charge conjugation `(Ω, Υ) ↦ (Υ, Ω)` is the ghost parity; (15) on `φ`,
  `φ ↦ −φ + λ⁻¹ ln(□φ + λ(∂φ)²)`, an on-shell involution.
- §V: (16) `R†ΩR = λ⁻¹e^{λφ}`, `R†ΥR = λ⁻¹e^{−2λφ}□e^{λφ}`; (17) `S_φ = R_∞†S_ΩΥR_{−∞}`, a Bogoliubov transformation; (18)–(21)
  every covariant projection maps to a ghost-even projection plus negatively charged null orthogonal operators, hence weak
  ghost symmetry and positive probabilities at tree level; App. C the growing mode `(1 + 2i|p|t)` and the squeezing `Q_t`.

**Proposed, not derived (as recorded).** Positivity beyond tree level (collinear divergences to be resummed); a mass gap and
`⟨(∂φ)²⟩ ≠ 0` at strong coupling, "similar to QCD" (first lattice runs with P. Morandes); the perfect square as the conformally
flat limit of quadratic gravity, protected by the diffeomorphism Ward identity; `O(N, N)` generalisations; for cosmology,
that the discrete ghost parity, not shift symmetry, is what matters.

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (1) | a Krein space `K₊ ⊕ K₋` with fundamental symmetry κ; `⟨·|κ|·⟩` positive | `RH.GhostParity.ZeroHost.krein`, `Vendor/Whole/Nov17/GhostHost.lean:54`: `∑ i, (Z.m i : ℂ) * u i * conj (v (Z.σ i))`; `ZeroHost.kappa`, `:58`: `fun i => u (Z.σ i)`; `ZeroHost.kappa_kappa`, `:71`; `ZeroHost.krein_kappa_self`, `:81` (`[u, κu] = Σ m_i |u_i|²`) | same object, different statement | the tree's Krein space is indexed by the zeros, κ the reflection `ρ ↦ 1 − ρ̄`; the paper's is the Fock space of the dipole field, κ charge conjugation of the `O(1, 1)` host |
| (7)–(8) | `A = B + C`, `B = κBκ`, `C` null and orthogonal ⇒ `Prob(A) = tr(B†κBκ) ≥ 0` | `RH.GhostParity.ZeroHost.weakGhost_nonneg`, `GhostHost.lean:226`: `(huc : u = b + c) (hb : Z.kappa b = b) (hcc : Z.krein c c = 0) (hbc : Z.krein b c = 0) : Z.krein u u = ((∑ i, Z.m i * Complex.normSq (b i) : ℝ) : ℂ)` | ours is a special case of theirs | vectors rather than operators and traces, in the tree's host |
| (7)–(8), the condition itself | weak ghost symmetry is sufficient for positivity | `RH.GhostParity.Scratch.weakGhost_iff`, `Vendor/Whole/Nov17/ScratchGhostParity/WeakGhost.lean:48` (with two even directions and one ghost, weak ghost symmetry ⟺ `β² ≤ p₁² + p₂²`); `RH.GhostParity.Scratch.not_weakGhost_one_one`, same file `:79` (with one even direction, `(2, 1)` has Krein square `3 > 0` and no decomposition) | same object, different statement | not in the paper: in signature `(2, 1)` the condition is exactly positivity, in `(1, 1)` (the paper's `(T, X)` plane) it is strictly stronger |
| (15), (16) | the ghost symmetry on `φ`; `Υ = λ⁻¹e^{−2λφ}□e^{λφ}` | `RH.TurokRecent.ghost_swap`, `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:66`: `(hl : lam ≠ 0) (hW : 0 < W) : Real.exp (lam * (-φ + Real.log W / lam)) / lam = Real.exp (-(lam * φ)) * W / lam` | same object, different statement | with `□e^{λφ} = λe^{λφ}W`, `Υ = e^{−λφ}W`, so the Lean says `Ω(φ′) = Υ(φ)/λ`: (15) is the reflection `(Ω, Υ) ↦ (Υ/λ, λΩ)`, charge conjugation conjugated by a scale transformation. The `Υ` half and the involution property are not in Lean |
| §IV, `SO⁺(1, 1)`: `(Ω, Υ) ↦ (e^σΩ, e^{−σ}Υ)` | the shift symmetry is the boost of the light-cone pair | `RH.KerrComplexTime.boost_mul`, `Vendor/Whole/Nov07/KerrComplexTime.lean:165`: `(Real.exp (-κ * t) * u) * (Real.exp (κ * t) * v) = u * v` | same object, different statement | the tree's boost acts on the horizon's null coordinates; the product it keeps is the paper's `ΩΥ` |
| (14), the light-cone pair `(Ω, Υ) = (T + X, T − X)` | a hyperbolic plane with a null basis exchanged by κ | `RH.GhostParity.ZeroHost.krein_null_of_eigen`, `GhostHost.lean:121`: `(hu : Z.D u = μ • u) (hμ : μ.im ≠ 0) : Z.krein u u = 0` | same object, different statement | in the tree an off-line pair of zeros `ρ, 1 − ρ̄` spans such a plane with null basis (`ghost_parity/NOTES.md` §1); in the paper every field mode does |
| §VI, item 3 (mass gap like QCD, positive Euclidean action, lattice) | expected at strong coupling | `RH.OneBox.uniformGap_of_smallBox`, `Vendor/Whole/Dec23/OneBox/OneBox.lean:106`; `RH.SpectralWeight.smallBox_two_eighth`, `Vendor/Whole/Dec25/SpectralWeight/SmallBoxTwo.lean:16` (SU(2) at `β ≤ 1/8`); `RH.SharedLink` table, `Vendor/Whole/Dec25/WeakCoupling/OnePrinciple.lean` | analogy only | the tree proves a gap for Wilson's SU(2) lattice at strong coupling; nothing about the perfect-square theory on a lattice |
| "ghost-free" | positive probabilities despite ghosts | `RH.GhostParity.rh_iff_ghost_free`, `GhostHost.lean:413`: `RiemannHypothesis ↔ ∀ s : ℂ, IsNontrivialZero s → RH.Thesis.Reflection.reflect s = s` | analogy only | the tree's "ghost-free" is that the reflection fixes every zero; the paper's is weak ghost symmetry of amplitudes |
| (1), "the theory is pseudo-unitary" with negative squares | κ splits off a negative space | `RH.GeneralSeat.ghost_is_photon`, `Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralSeat.lean:206` (on a half-step family the Hecke pencil `4q⟨u, u⟩ − ⟨Tu, Tu⟩` is negative on the photon and, under `Ramanujan`, non-negative on its orthogonal complement); `RH.TurokLetter.inertia_eight_seven`, `Vendor/Whole/Nov16/TurokLetter/TurokLetter167.lean:88` (the level-167 mass-weighted Brandt form has inertia `(8, 7)`, Frobenius-even `(7, 6)`, golden plane `(1, 1)`) | analogy only | finite forms with one negative square (the pencil) or seven (the Brandt form); the paper's Krein space has a ghost in every mode, and its κ is not a Hecke or Frobenius operator |

### (c) What each side has that the other lacks

- **The tree answers one question the paper does not ask.** Is weak ghost symmetry weaker than positivity? In the scratch file
  it is equivalent to positivity once the ghost-even part has two directions (`weakGhost_iff`), and strictly stronger in a
  `(1, 1)` plane (`not_weakGhost_one_one`). In the paper's language: for a single light-cone pair `(T, X)`, a state with
  positive norm can still fail weak ghost symmetry, so the paper's mechanism needs the extra even directions that the
  covariant projections supply (its (19)–(20)).
- **The transfer to the Weil form failed, and the record says so.** `plans_2026-11-17/ghost_parity/NOTES.md`: in both hosts
  built (zeros, with κ the reflection; Schwartz functions, with κ the Fourier transform, `theta_fourier`) weak ghost symmetry
  of every pole-free window is photon-free positivity, which is RH. Verdict recorded there: "NEG for transferring Turok's
  mechanism."
- **The κ of the paper is not the sheet swap.** `OVERLAP.md` refutes the guess: on the Brandt pencil the one negative
  direction is the photon, which the swap fixes, and the swap-odd golden plane is on the positive side. The read note's own
  warning ("κ is charge conjugation Ω ↔ Υ, not CPT") agrees.
- **What the paper has and the tree lacks:** the Born rule in a Krein space, the Bogoliubov map `R_t`, the cross section,
  all of §V, any field theory of the dipole.
- **What the tree has and the paper lacks:** the finite-dimensional facts about weak ghost symmetry above; the null-pair
  structure of off-line zeros (`krein_null_of_eigen`).

### (d) What is going on

Bateman–Turok is the step that makes the BTV scalars acceptable. A four-derivative field has ghosts, but if every amplitude
splits into a ghost-even part and a null, orthogonal remainder, probabilities stay positive. The splitting comes from a
hidden charge conjugation `Ω ↔ Υ` of a two-field host. The tree took this mechanism seriously in November. It built a Krein
host on the zeros of `ζ` with the reflection `ρ ↦ 1 − ρ̄` as κ (`RH.GhostParity`), proved Turok's (8) there in vector form,
and proved RH equivalent to "every zero is ghost-free". It then found that weak ghost symmetry adds nothing to the Weil form's
own positivity. The useful residue is twofold. The tree has an exact statement of when weak ghost symmetry is weaker than
positivity (never once there are two even directions). And the paper's shift symmetry is the same boost of a null pair that
the tree uses at a Kerr horizon (`boost_mul`). The paper's κ is neither the tree's sheet swap nor its Fricke involution.

### Earlier claims that did not hold, or held only in part

- `2026_bateman_turok_hidden_ghost_parity_2607.00096_READ_NOTE.md`, "Their κ is our `J = sign(S)` — literally … `[U(t), J] = 0`
  is their 'S is ghost-symmetric'": the Lean has the inertia `(8, 7)` of the level-167 form (`inertia_eight_seven`), not an
  operator `J` or the commutation `[U(t), J] = 0`; the identification is the thesis's, not a Lean statement.
- `2608.12210_READ_NOTE.md` second reading, item 1, "The Krein ghost parity IS the horizon (CPT) involution": no Lean statement
  identifies κ with a horizon or CPT map; `OVERLAP.md` refutes the nearest candidate (κ = sheet swap).
- `TurokRecent.lean` docstring for `ghost_swap` ("carries `Ω = e^{λφ}/λ` to the other null field"): holds up to the factor
  `1/λ` (see the table); `TUROK_RECENT_READING.md` row (15)–(16) repeats it.
- `TUROK_RECENT_READING.md` finding 6, "the generalized Born rule (2607.00096 eq. 8) is already `weakGhost_nonneg`": the vector
  form of (8) in the tree's host, not the Born rule (6).
