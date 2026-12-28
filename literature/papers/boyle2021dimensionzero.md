Boyle, Turok, *Cancelling the vacuum energy and Weyl anomaly in the standard model with dimension-zero scalar fields*, arXiv:2110.06258 (v2, 11 Oct 2022); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2021_boyle_turok_dimension_zero_scalars_vacuum_energy_weyl_anomaly_2110.06258.txt` (378 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** All eighteen numbered equations survive; (3)–(4), (10)–(12), (15)–(16) are broken across lines and
legible. No figures.

### (a) What the paper does

**Setting.** Free quantum fields, conformally coupled, on a fixed curved background (one loop). Field content counted by
`n₀` (ordinary real scalars, action (1)–(2) with `Δ₂ = −□ + R/6`), `n½` (Weyl or Majorana spinors), `n₁` (real vectors),
and `n₀′` (dimension-zero scalars).

**The new field.** (3) `S₄ = ±½∫√(±g) ϕΔ₄ϕ`, (4) `Δ₄ = □² + 2R^{μν}∇_μ∇_ν − (2/3)R□ + (1/3)(∇^μR)∇_μ` (Paneitz/
Fradkin–Tseytlin), Weyl weight zero. In flat space (5) `S₄ = ±½∫(□ϕ)²`, invariant under `ϕ → ϕ + χ`, `□χ = 0`; with that
gauge symmetry the theory has no local degrees of freedom and one physical state, the vacuum, `Ψ = e^{−S₄}` (cited:
Bogoliubov et al., Hawking–Hertog).

**Derived.**
- Vacuum energy: Green's function (9)–(10) `G_k = ħ(1/4k³ + |τ − τ′|/4k²)e^{−k|τ−τ′|}`; Hamiltonian (11); `ħk` per mode
  (12), twice an ordinary scalar's. Hence (13) `E_k^{(0)} = (ħk/2)[n₀ − 2n½ + 2n₁ + 2n₀′]`.
- Weyl anomaly (14) `⟨T^μ_μ⟩ = cC² − aE + ξ□R`; the classic coefficients (15a,b); with dimension-zero scalars (cited
  [42, 46–48]) (16a) `a = (1/360(4π)²)[n₀ + (11/2)n½ + 62n₁ − 28n₀′]`, (16b) `c = (1/120(4π)²)[n₀ + 3n½ + 12n₁ − 8n₀′]`.
- (17): `E_k^{(0)} = a = c = 0` is three linear equations in four unknowns with the unique solution ray
  `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0`.
- (18): the equal-time spectrum of `ϕ` is `1/4k³`, scale invariant, and (by conformal flatness of FRW) also in cosmology.

**Applied (the claims).** For the Standard Model gauge group `n₁ = 12`: `n½ = 48` (three generations with `ν_R`),
`n₀′ = 36`, and `n₀ = 0`, so the Higgs must be composite or emergent. Interaction anomalies (running couplings) can be
cancelled by `∫¼(E − (2/3)□R)ϕ` and `∫ϕΔT^λ_λ`; then `ϕ`'s fluctuations seed scalar curvature perturbations, no tensors
(detailed in 2302.00344). **Proposed:** the Higgs as `e^{igϕ}` (dimension `g²/16π²`); "why 36?" is open (numerology:
48 phases minus 12 gauge, or the 36 components of the spin-connection curvature); dynamical spacetime is not treated.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (13), (16a), (16b), (17) | `E_k ∝ n₀ − 2n½ + 2n₁ + 2n₀′`, `a ∝ n₀ + (11/2)n½ + 62n₁ − 28n₀′`, `c ∝ n₀ + 3n½ + 12n₁ − 8n₀′` vanish together iff `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0` | `RH.HartnollTurok.btv_fixed_ray`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:337`: "`(n0 - 2 * nh + 2 * n1 + 2 * n0' = 0 ∧ 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0 ∧ -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) ↔ (nh = 4 * n1 ∧ n0' = 3 * n1 ∧ n0 = 0)`" | same statement | the Lean's three forms are BTV's eq. 12 (arXiv:2509.09346); they are `(13)`, `(3/2)×(16b)` and `−½×(16a)` of this paper. The Lean proves the linear algebra; the coefficients are inputs |
| (17), Standard Model | `(n₁, n½, n₀, n₀′) = (12, 48, 0, 36)` | `RH.HartnollTurok.btv_standard_model`, `HartnollTurok.lean:349`: "`((48 : ℚ) = 4 * 12 ∧ (36 : ℚ) = 3 * 12) ∧ (48 : ℚ) - 4 * 12 + 36 = 36 ∧ (0 : ℚ) - 2 * 48 + 2 * 12 + 2 * 36 = 0`" | same statement | arithmetic; the middle conjunct is BTV's `β_{1/G}` weight, not in this paper |
| "why 36?" | no conclusive answer | `Framework.YMClosure.KreinMassGap.cpt_asymmetry_equals_btv`, `Vendor/Whole/Nov17/ThesisFinalX15SelfEnergySynthesis/YMClosure/KreinMassGap.lean:129`: "`(11 : Nat) + 5 + 13 + 7 = 36`"; `VacuumStability.btv_ft_scalar_count`, `…/YMClosure/VacuumStability.lean:62`: "`Z_B * Z_B = 36`" (`Z_B := 6`) | analogy only | integer identities; nothing in Lean ties `11, 5, 13, 7` (the counts `N₊ − N₋` of an involution at four Brandt levels, per the docstring of `VacuumStability.cpt_asymmetry_sum_36`, `:69`) or `Z_B` to dimension-zero fields. The paper's own `6 × 6` remark is the only common content |
| (5), flat action `½∫(□ϕ)²` | the dimension-zero field's flat-space action is a square | `RH.SharedLink.host_curvature`, `Vendor/Whole/Dec25/WeakCoupling/OnePrinciple.lean:45`: with `Ω = e^{λσ}`, "`((∑ i, ε i * (lam * Real.exp (lam * σ₀) * (s'' i + lam * s' i ^ 2))) / (lam * Real.exp (lam * σ₀))) ^ 2 = (∑ i, ε i * s'' i + lam * ∑ i, ε i * s' i ^ 2) ^ 2`" | analogy only | the Lean is the identity behind Bateman–Turok's interacting square `(□σ + λ(∂σ)²)²` (2607.00096, 2608.12210), a derivative of an exponential; this paper's `(□ϕ)²` is its free limit, not formalised |
| (18) | `⟨ϕϕ⟩_k = 1/4k³` | none | — | no Lean on the dimension-zero field's propagator or spectrum |
| (14)–(16), the anomaly | `⟨T^μ_μ⟩ = cC² − aE + ξ□R` with field counts | none | — | no Lean on the trace anomaly, `C²` or the four-dimensional Euler density (`rg -i 'weyl anomaly|trace anomaly|conformal anomaly|Euler density|Paneitz'`: no hit in `Vendor Theorems Definitions`; the `Gauss–Bonnet` hits, e.g. `Vendor/Whole/Dec24/GravityLaw/TwoDim/Area.lean:171`, are the two-dimensional area of the modular triangle) |
| Discussion | at zero trace the scale factor vanishes linearly at the bang; Dirichlet or Neumann at the bang | `RH.GravityLaw.Friedmann.exists_two_sheeted`, `Vendor/Whole/Dec24/GravityLaw/Friedmann/Solutions.lean:107` (`a 0 = 0`, `deriv a 0 = √(8πGρ₀/3)`, odd) | same statement | the Lean's background is radiation (traceless) plus `Λ` and `K`, which is the case the paper means |

### (c) Where each answers the other

**The library answers** nothing the paper leaves open. The tree's statement of (17) is a faithful restatement, proved as
linear algebra, and its numerical "homes" for 36 (`cpt_asymmetry_equals_btv`, `btv_ft_scalar_count`, and the thesis
`intake/raw/thesis_lean_framework/Framework/Cascade/GravitationalFixedPoint.lean`, whose `btv_ft_scalar_count : n_c * Z_A = 36`
and `moore_class_number_sum : 11 + 10 + 13 + 14 = 48` are closed `by sage`, not by the kernel) are integer coincidences,
not answers to "why 36".

**The paper has, the library lacks.** The Paneitz operator and its Weyl invariance; the gauge symmetry `ϕ → ϕ + χ` and the
unique physical state; the vacuum energy per mode (12)–(13); the anomaly coefficients (15)–(16) as functions of the fields;
the scale-invariant spectrum (18). The inputs of `btv_fixed_ray` come from here, from BTV, or from the cited anomaly
literature, and are not derived in the tree.

### (d) What is going on

One equation of this paper is in the tree, and it is the paper's central one: the three free-field sums vanish exactly on
the ray `(1 : 4 : 0 : 3)` (`btv_fixed_ray`, entered through BTV's beta functions, which are the same three linear forms up
to the factors `1`, `3/2`, `−½`). The tree proves the solution of the linear system; the physics is in the coefficients,
which it takes as given. Nothing in the tree's universe of modular tables, sheet swaps or Brandt cells meets the
dimension-zero field itself. The nearest real object is the square of `OnePrinciple.host_curvature`, the action
`(□σ + λ(∂σ)²)²` of the later Bateman–Turok papers, whose `λ → 0` limit is this paper's `(□ϕ)²`; the tree compares that
square with Wilson's action, not with the anomaly. The background statement, that a traceless universe has `a ∝ η` and
an odd continuation (`exists_two_sheeted`), is the one physical join. The September "three homes of 36" sit in Lean only
as integer identities; they do not answer the paper's question, and the `11 + 5 + 13 + 7` sum is labelled "CPT asymmetry"
in the Lean although it counts the signs of an involution on Brandt modules, which is not the CPT of Boyle and Turok.
