Tzanavaris, Boyle, Turok, *The free boundary problem in general relativity*, arXiv:2606.18128 (v1, 16 Jun 2026); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2026_tzanavaris_boyle_turok_free_boundary_problem_GR_2606.18128.txt` (527 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** Figs. 1–2 are absent. All 48 equations are present in the `.txt`; (3), (5), (8), (23), (25), (36)–(37),
(42)–(43), (47) are layout-damaged and were read off the fragments. The `.md` copy beside it drops the displayed equations.

### (a) What the paper does

**Setting.** The action principle on a spacetime whose boundary has a singular spacelike component. The singularity is
treated as a *free* boundary: variations there are not required to vanish, so stationarity gives an on-shell boundary
condition, as for the free endpoint of an open string (`∂_σX^μ = 0`).

**Derived.**
- (1) the action principle on open regions `D` of compact closure; on a boundary the on-shell variation is
  `∫_{D∩∂M} P δφ`, so `ι*P = 0`. (2) additivity of the action gives the composition rule; it needs the boundary terms of
  Lovelock gravity (Chern–Simons forms), which in four dimensions are GHY and Myers. (3)
  `S_gr = S_EH + (ε/8π)∫_{∂D} tr K Vol`.
- (4) synchronous-like gauge `g = −dt⊗dt + g_ij eⁱ⊗eʲ`, `t = 0` at the singularity; vary the coframe, `δeⁱ = fⁱ_j eʲ`.
  (5) `δ_e S = (1/16π) lim_{t↓0} ∫ (Kⁱ_j − tr K δⁱ_j) fʲ_i μ_t`. The text, word for word: "Since the matrix-valued variation
  f j i is arbitrary and smooth up to the boundary, (5) is equivalent to (K i j − trg K δ i j ) µt → 0 in the limit t → 0.
  Taking the trace of this equation yields trg K µt → 0 in the limit t → 0, which then gives us the condition
  **K i j µt → 0 as t ↓ 0+ . (6)** Note that one is not allowed to lower or raise indices in (6), if the metric tensor is
  ill-defined at the singularity."
- (7)–(8) radiation from an isotropic singularity: `a = t^{1/2}`, `Kⁱ_j = (1/2t)δⁱ_j + O(t)`, `μ_t = t^{3/2}Vol_γ`, so
  `Kⁱ_j μ_t = ½t^{1/2}Vol_γ + O(t^{3/2}) → 0`.
- Excluded, word for word: "A family of geometries that do not satisfy (6) consists of space-times whose induced volume
  form on constant t slices, in the Constant Mean Curvature (CMC) gauge, satisfies µt = O(tδ ), where 0 < δ ≤ 1. Since
  trg K ∼ 1/t, it follows that trg K µt = O(tδ−1 ) ≠ 0 in the limit t → 0. A subclass of such geometries are homogeneous
  (but anisotropic) Kasner-like geometries of the form (9) g = −dt⊗dt + Σ t^{2pᵢ} eⁱ⊗eⁱ, where Σ is a 3-manifold with
  co-frame ei , and the pi are functions on Σ satisfying Σi pi = 1. Solutions like these occur both in pure gravity (where
  Σi p2i = 1) and also for stiff matter, or massless scalars, where Σi p2i < 1 [18–21]. A much more general class of such
  geometries are the so-called BKL spacetimes [22–25] … since these geometries are locally Kasner-like near the
  singularity, they are also incompatible with (6)." Refs. [24], [25] are Damour–Henneaux–Julia–Nicolai and M. J. Perry,
  the billiard and Kac–Moody literature.
- Theorem (proved in the appendix): for closed homogeneous isotropic `(Σ, γ)` and FLRW with `P = wρ`: (1) for `0 ≤ w < 1` the
  solution satisfies (6) and is a critical point; for `w = 1` the on-shell action is not finite (18). (2) for `0 ≤ w < 1` the
  perturbations obeying the linearised condition (20) satisfy (10) `∂_ηφ_B|_{η=0} = ∂_ηh_ij|_{η=0} = 0`; no vector
  perturbations; conformally regular; for dust and radiation, analytic and invariant under `η → −η`.
- Appendix: Schutz's fluid action (11)–(16); (17) `a ∼ t^{2/(3(1+w))}`, `ρ ∼ t⁻²`; (18) `ρVol ∼ t^{−2w/(1+w)}`; the
  perturbed condition (19)–(20); ADM (21)–(23); scalar (24)–(25), `δ^{(S)}(Kⁱ_jμ_t) = −a⁻²∂_η(a⁴φ_B)δⁱ_j Vol_γ`; vector
  (26)–(30); tensor (31)–(33); singular scalar modes diverge as `η⁻²` (34)–(37), vector and tensor contributions are
  bounded (38)–(43) and cannot cancel (44)–(45); the explicit perturbation (46)–(48).

**Proposed, not derived.** That the free boundary is the right prescription for the gravitational path integral, a
Lorentzian alternative to Hartle–Hawking; that (6) selects the conformally regular geometries beyond linear order (a
conjecture); that the CPT-symmetric universe is the dominant saddle; that black-hole interiors (Kasner-like, BKL) are
excluded and black mirrors admitted, with the null-boundary version of (6) on the mirror's surface promised for later work;
that (6) constrains the past boundary and not the future one, "in accord with the second law".

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (6), Theorem 1, (17) | FLRW with `0 ≤ w < 1` satisfies `Kⁱ_j μ_t → 0` | `RH.TurokRecent.power_law_free`, `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:99`: `(h : 1 < 3 * α) : Filter.Tendsto (fun t : ℝ => α * t ^ (3 * α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)`; `RH.TurokRecent.free_iff_w`, `:109`: `(hw : -1 < w) : 1 < 3 * (2 / (3 * (1 + w))) ↔ w < 1` | same object, different statement | the Lean is the limit of the model function `α t^{3α−1}`; that it is `Kⁱ_j μ_t` (`K = α/t`, `μ = t^{3α}`) is entered by hand; its range `−1 < w < 1` is wider than the theorem's `0 ≤ w < 1`, and the finiteness of the action (18) is not in Lean |
| (8) | `Kⁱ_j μ_t = ½t^{1/2}Vol_γ + O(t^{3/2})` | `RH.TurokRecent.radiation_free`, `TurokRecent.lean:91`: `1 / (2 * t) * t ^ (3 / 2 : ℝ) = 1 / 2 * t ^ (1 / 2 : ℝ)` | same statement | the leading term only; the `O(t)` in `K` and the dependence of `γ` on `t` are dropped |
| (9) and the paragraph around it | Kasner-like geometries, `Σpᵢ = 1`, fail (6); the paper's argument is the trace, `tr K μ_t = O(t^{δ−1}) ≠ 0` with `δ = 1` | `RH.TurokRecent.kasner_not_free`, `TurokRecent.lean:116`: `(hp : p₁ + p₂ + p₃ = 1) : (∀ t : ℝ, 0 < t → ∀ p : ℝ, p / t * t ^ (p₁ + p₂ + p₃) = p) ∧ (p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0)` | same statement | the Lean computes a diagonal entry `(pᵢ/t)·t^{Σp} = pᵢ` and that some `pᵢ ≠ 0`; `Kⁱ_j = (pᵢ/t)δⁱ_j` and `μ_t = t^{Σp}` are inputs, the failed limit is not stated, and the `pᵢ` are constants where the paper allows functions on `Σ` |
| (9), "pure gravity (Σpᵢ² = 1)" | Kasner solves the vacuum equations when `Σpᵢ = Σpᵢ² = 1` | `RH.GravityLaw.Kasner.kasner_isVacuum_iff`, `Vendor/Whole/Dec24/GravityLaw/Kasner/Epochs.lean:122`: `IsVacuum (kasnerMetric p) future ↔ p = 0 ∨ (∑ i, p i = 1 ∧ ∑ i, p i ^ 2 = 1)`, with `kasnerMetric p = diag(−1, t^(2 p₀), t^(2 p₁), t^(2 p₂))` (`:35`) | the paper's statement is a special case of ours | the tree derives the Ricci tensor from the metric and proves the converse; the paper's stiff-matter case `Σpᵢ² < 1` is not in Lean |
| BKL, "locally Kasner-like" | every BKL epoch is excluded | `RH.BilliardBound.kasner`, `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean:125` (`(−u, 1 + u, u(1 + u))/(1 + u + u²)`); `kasner_sum`, `:131`: `∑ i, kasner u i = 1`; `RH.GravityLaw.Kasner.kasner_epoch_isVacuum`, `Epochs.lean:154`: `IsVacuum (kasnerMetric (kasner u)) future` | same object, different statement | `kasner_sum u` is exactly the hypothesis of `kasner_not_free`, so the exclusion of every epoch is one application; it is not written in Lean |
| BKL, refs. [24], [25] | the excluded regime is the cosmological billiard | `RH.WallLattice.ae3_walls`, `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:166` (the walls of Hartnoll–Yang's table have Gram matrix the Cartan matrix of `AE₃`, and their reflections act on `betaVec s x y` as `x ↦ −x`, `x ↦ 1 − x`, inversion in the unit circle); `RH.TurokRecent.beta_dewitt`, `TurokRecent.lean:136`: `β₁ s x y * β₂ s x y + β₂ s x y * β₃ s x y + β₃ s x y * β₁ s x y = s ^ 2` | same object, different statement | the tree proves the billiard's geometry; the paper removes that regime as a classical saddle |
| (10), Theorem 2 | reflecting conditions `∂_ηφ_B = ∂_ηh = 0` at `η = 0`; for dust and radiation the perturbations are even in `η` | `RH.BerryKeating.Boundary.neumann_of_isEven_vendored`, `Vendor/Nov02/BKBoundary.lean:297`: `(hf : IsEven f) … : bk f 1 = 0 ∧ deriv f 1 + f 1 / 2 = 0 ∧ HasDerivAt (logChart f) 0 0`; against it `RH.HartnollTurok.odd_automorphic_walls`, `HartnollTurok.lean:263` (odd under `z ↦ −z̄` and automorphic ⇒ `Ψ = 0` on the three walls) | same object, different statement | Turok's condition is the even (Neumann) sector of a reflection; the tree's Hartnoll–Yang wall condition is the odd (Dirichlet) sector; BKBoundary states both sectors, for the Fricke reflection `u ↦ 1/u`, which is `v ↦ −v` in `logChart` |
| (7), Theorem (FLRW with radiation) | the radiation FLRW background solves Einstein's equations | `RH.GravityLaw.Friedmann.einstein_iff_turning`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:40`: `EinsteinEquation (flrw a K) Λ (8 * Real.pi * G) (radiation a K ρ₀) (slab I K) ↔ ∀ t ∈ I, deriv a t ^ 2 = turning Λ K (radConst G ρ₀) (a t ^ 2) / 3` (for `a` constant on no interval, in conformal time) | same object, different statement | the tree derives Boyle–Turok's polynomial from the field equations, in conformal time, with `Λ` and curvature; it does not compute `Kⁱ_j μ_t` for these universes |
| Discussion, "CPT-symmetric reflecting boundary conditions … emerge from the gravitational action principle" | the CPT universe continues across the bang by reflection | `RH.GravityLaw.Friedmann.IsUniverse.sheetSwap`, `Friedmann.lean:220`: `IsUniverse Λ K G ρ₀ a I → IsUniverse Λ K G ρ₀ (fun t => -a (-t)) {t | -t ∈ I}` | same object, different statement | the tree proves the field equations are invariant under `a(η) ↦ −a(−η)`; the paper derives the reflecting condition on perturbations from (6); neither statement implies the other |
| (3) | `S_gr = S_EH + (ε/8π)∫ tr K Vol` | `RH.GravityLaw.AdsHole.action`, `Vendor/Whole/Dec24/GravityLaw/AdsHole/Action.lean:49`, with `wallCurvature g p = √(inverseMetric g p 1 1) * coordPartial 1 (wallDensity g) p` (`:44`) | same object, different statement | the tree computes the GHY term at a timelike wall `r = R` in Euclidean signature; the paper uses it at a spacelike singular boundary |

Searched with no further hit (`rg --no-ignore -i`, `*.lean`): `free boundary` in the sense of the paper (the hits in
`Nov16/ModularBootstrap/MellinSide.lean` and `Dec23/RotorGap/TorusGap.lean` are other uses of the words), `Lovelock`,
`Chern.Simons`, `Bardeen`, `CMC`, `extrinsic` outside `AdsHole`.

### (c) What each side has that the other lacks

- **`kasner_not_free` checked against the paper's own words.** The paper states (6) as `Kⁱ_j µ_t → 0 as t ↓ 0+`, with mixed
  indices and the warning not to raise or lower them; it excludes Kasner through the trace `tr_g K µ_t`, which for (9) is
  `Σpᵢ = 1`. The Lean's first clause is the `(i, i)` entry of `Kⁱ_j µ_t` in units of `Vol_e`, `(pᵢ/t)·t = pᵢ`, and its second
  clause rules out all three entries vanishing. Together they give the paper's conclusion: the entries are constants, not
  all zero, so (6) fails. Three points of fit: the Lean's hypothesis `p₁ + p₂ + p₃ = 1` is exactly the paper's ("Σi pi =
  1", covering vacuum and stiff matter); the Lean keeps the indices mixed, as the paper requires; and the Lean does not
  derive `K` or `µ` from the metric, does not state the limit, and is a one-line computation. The claim "Turok's free
  boundary condition excludes the Kasner approach" holds, and it is the paper's own claim (its abstract: "they exclude
  Kasner-like or BKL space-times"), not a finding of the tree.
- **What the tree can add to that claim.** The tree has the actual Kasner metric with its Ricci tensor (`kasnerMetric`,
  `kasner_isVacuum_iff`), its volume density (`RH.GravityLaw.Kasner.sqrt_det_bianchiOne`, `Kasner/Bianchi.lean:313`:
  `√|(bianchiOne N b x).det| = |N (x 0)| * Real.exp (∑ i, b i (x 0))`), the BKL epochs as vacuum solutions
  (`kasner_epoch_isVacuum`) and their sum rule (`kasner_sum`). Joining these to `kasner_not_free` would state, from Einstein's
  equations, that every epoch of the tree's billiard violates (6). `µ_t = t^{Σp}` follows from `sqrt_det_bianchiOne` at
  `N = 1`, `bᵢ = pᵢ log t`; `Kⁱ_j` is not defined anywhere in GravityLaw outside the AdS wall.
- **Two boundary conditions, not one.** At the bang the free boundary removes the billiard (Kasner, BKL). On perturbations
  it is a Neumann condition: (10) is the even sector of `η ↦ −η`. Hartnoll–Yang's walls in the tree are the odd sector
  (`odd_automorphic_walls`, `RH.HartnollTurok.odd_inversion`, Dirichlet). BKBoundary already names both sectors of one
  reflection ("even sector ⟷ Neumann, odd sector ⟷ Dirichlet", its docstring l. 68). So thesis Ch. 4 (xv), which reads
  the two boundary conditions as one, is contradicted twice: by the exclusion of the billiard and by the sector.
- **"Exactly" is not supported.** Among isotropic power laws the Lean gives the sufficient direction only (`3α > 1 ⇒ → 0`);
  the stiff FLRW `w = 1` (`α = ⅓`, `Kµ = ⅓`) is excluded too, and it is the isotropic Kasner point `pᵢ = ⅓`, not an epoch of
  the vacuum billiard. The condition excludes more than the billiard's epochs.
- **What the paper has and the tree lacks:** the variational derivation (5) → (6); the perturbation theorem and its proof
  (25)–(48); the finiteness of the on-shell fluid action (18); the extension to null boundaries (black mirrors, promised).
- **What the tree has and the paper lacks:** the vacuum Kasner family derived from the field equations with its converse;
  the epoch map and its parameter range (`RH.GravityLaw.Kasner.ordered_vacuum`, `Epochs.lean:263`); the walls as `AE₃`.

### (d) What is going on

This paper gives Turok's CPT-symmetric universe a variational reason. The reflecting, Neumann boundary condition at the bang
is no longer imposed by the method of images. It is the free-boundary stationarity condition `Kⁱ_j µ_t → 0`. The same
condition removes Kasner and BKL, which is the regime Hartnoll and Yang quantise and the tree builds Root I on (epochs,
`AE₃` walls, the billiard table). So the tree holds both sides of a real fork. It has the billiard derived from Einstein's
equations (`kasner_isVacuum_iff`, `kasner_epoch_isVacuum`, `ae3_walls`), and it has Turok's condition applied to the
billiard's exponents (`kasner_not_free`). The two are one application apart (`kasner_not_free (kasner_sum u)`), and that
application has not been written. The Hartnoll page's line "his condition excludes the bouncing approach" is the paper's own
abstract, now checked in Lean at the level of components. The perturbative half adds a second difference: Turok's
admissible modes are even under time reflection, while the tree's Hartnoll–Yang states are odd. Which sector, and which
singularity, nature uses is not a theorem of either.

### Earlier claims that did not hold, or held only in part

- `TUROK_RECENT_READING.md` finding 3, "The free boundary condition excludes **exactly** Hartnoll–Yang's Kasner epochs": the
  exclusion holds; "exactly" does not. The Lean has only the sufficient direction for power laws, and the stiff isotropic
  FLRW, which is not a billiard epoch, is excluded as well.
- `TurokRecent.lean` docstring (l. 31–32), "The Kasner epochs of Hartnoll–Yang's billiard are what Turok's condition
  excludes": true in content, but the exclusion is stated in the paper's abstract; the Lean takes `K` and `µ` as given and
  does not use the tree's `kasnerMetric` or `kasner u`.
- `scripts/hartnollview.py` §rec-s, "One difference is a theorem": the theorem is `(pᵢ/t)·t = pᵢ` with `Σpᵢ = 1`; the
  difference itself is the paper's statement. "Excludes the bouncing approach" is correct.
- Thesis Ch. 4 (xv), as recorded in `TUROK_RECENT_READING.md` and `SEAM_REVIEW.md`, reading the free boundary and the
  Hartnoll–Yang Dirichlet walls as one boundary condition: not supported (see (c)).
- `11_2606.18128_free_boundary_problem_GR_2026_READ.md`: its equations and words agree with the text; no claim there fails.
