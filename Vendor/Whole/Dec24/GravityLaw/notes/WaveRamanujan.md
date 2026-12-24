# WaveRamanujan

Namespace `RH.GravityLaw.WaveRamanujan`. Files: `WaveRamanujan.lean` (root, `wave_door`), `WaveRamanujan/Door.lean`,
`WaveRamanujan/MultOne.lean`, `WaveRamanujan/MultOneFull.lean`, `WaveRamanujan/Zeros.lean`, `WaveRamanujan/SymSq.lean`,
`WaveRamanujan/Erh.lean`, `WaveRamanujan/ZeroFree.lean`, `Axioms/WaveRamanujan.lean`.
`sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.WaveRamanujan`: `Build completed successfully (16563 jobs).`
Not yet in `Vendor.lean` (not mine to edit).

## Searched
`rg --no-ignore --hidden -i -g '*.lean'` over the whole folder (and `-g '*.md' -g '*.sage' -g '*.py' -g '*.tex'`) for
`ramanujan.?petersson|RamanujanPetersson|maass.*ramanujan|HeckeWave.*ramanujan|Unterberger84`, `multiplicity.?one|strong.?multiplicity`,
`LSeries_eventually_eq_zero_iff|LSeries_injective|eq_of_LSeries`, `gelbart|jacquet|kim.?sarnak|selberg.?eigenvalue|symSq.*entire`,
`riemann_hypothesis|generalized_riemann_hypothesis`, `def Statement` (AlpogeStatements).
Found: no Lean proof of Ramanujan–Petersson for Maaß waves (the tree's Ramanujan theorems are for Brandt/half-step
families, Deligne at level 167, Leech, Delta, the icosian tower: holomorphic or finite-graph objects; for the waves the
record has `|λ_p| ≤ p + 1`, `symTrivial_one`, and Ramanujan on average `HeckeWave.rankin_average`;
`intake/raw/plans_2026-12-22/hartnoll_adelic/MISSING.md:52-54` lists RP for the waves as missing). Jacquet appears only
as Jacquet–Langlands (an `axiom` in `intake/raw/thesis_rh/lean_clean/ClassicalRH/HeckeOperator.lean:104`, not built) and
Jacquet modules in `Ports/GrhCompact/Lib/LocalGL`; no Gelbart–Jacquet lift, no `GL₃` symmetric square, no Shimura theta
integral for `L(Sym²)`. No multiplicity one for Maaß forms before this module. Mathlib's `LSeries.tendsto_atTop`
(`Mathlib/NumberTheory/LSeries/Injectivity.lean:124`) is used for `exists_lambda_ne`.

## Reused (all imported, all built modules)
`Vendor/Whole/Dec22/HartnollAdelic/`: WaveCoeff (`HeckeWave`, `lam_le`, `lam_real`, `exists_heckeWave`), RankinAverage
(`HeckeWave.bounded`), UnterbergerTower (`Unterberger84`, `BoostDecay`, `boostDecay_of_bounded`, `unterberger84_iff`),
SymPowerDoor (`SymTrivial`, `exists_satake`, `ramanujan_iff_symTrivial`, `symTrivial_one`, `unterberger84_iff_symTrivial`),
WaveGlue (`RH.Glue.wave_adelic`, `local_ne_zero`) with Dec18 Glue (`adelic_phase`, `gammaR_ne_zero`), Dec13 BoostRotation
(`angle_of_ramanujan`), HYLevel (`hy_level_photon`, `hyL`), WaveEuler (`HeckeWave.euler`, `HeckeRec`, `wave_coeff_odd`,
`wave_hasSum`), WaveLambda (`lambda`, `fe`, `lambda_one`, `besselMellin` = `2^{z−1}Γ((z+ν)/2)Γ((z−ν)/2)`), WaveLOne
(`euler_one`, `norm_coeff_unique`), RankinPole (`HeckeWave.rankin_pole`), SymSqCompleted (`symSq_completed`, `symSqΛ`,
`gammaSym`), WaveCount (`exists_heckeWave_seq`); `Vendor/Whole/Dec13/AlpogeStatements/ExtendedRiemannHypothesis.lean`;
`Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean` (`RH.AlpogePortErh.erh`).

## Third pass (checker's defect list of the second pass)
Searched again, `rg --no-ignore --hidden -i -g '*.lean'` over the whole folder, for
`RamanujanPetersson|ramanujan_petersson|kim.?sarnak|selberg.?(3/16|eigenvalue)|SymSqEntire|symSq.*entire|gelbart|shimura.?(lift|theta)|theta.?integral|Maass.*Ramanujan|wave.*ramanujan|ramanujan.*wave`
and in `Ports/` for `maass|GL.?\(?2|automorphic.*critical|ramanujan`. Matches outside this module: the HartnollAdelic
doors already used (SymPowerDoor, SymSquare, RankinAverage, WaveGlue), the GrhCompact `Shimura/`, `SiegelWeil/`, `Weil/`
libraries (Shimura varieties, Siegel–Weil, theta correspondence for unitary groups: the machinery of `New.grh`, which is
a statement about Dirichlet characters through `primeError` and does not take a general `L`-function), OpenAI's
`Transcendence/.../ME/Ramanujan.lean` (Ramanujan's function, not Maaß forms). No Lean proof of `RamanujanPetersson`,
of `SymSqEntire`, of `SymTrivial` at `k = 2` for the waves, or of a `DedekindFactor` for a wave.
- Wording: `WaveZerosOnLine` and `SymSqEntire` docstrings no longer carry theorem-style titles; `SymSqEntire`'s mention of a
  lift with no Lean counterpart removed.
- New, `ZeroFree.lean` (target 3): `euler_factor_ne_zero` (every Euler factor `1 − b(p)p^{−u} + p^{−2u}` is
  `(1 − αp^{−u})(1 − βp^{−u})` with `|α|, |β| ≤ √p` from `symTrivial_one`, so nonzero on `Re u > 1`); `L_ne_zero`
  (`∑ b(n) n^{−u} ≠ 0` on `Re u > 1`, Mathlib's `tprod_one_add_ne_zero_of_summable` on the Euler product of
  `HeckeWave.euler_one`); `lambda_ne_zero_right` (`Λ(w) ≠ 0` for `Re w > 3/2`: `4πiC₁`, `(2π)^{−(w+½)}`, both Gammas of
  `besselMellin` and `L` nonzero); `lambda_ne_zero_left` (`Re w < ½`, by `fe`); `zeros_in_strip` (every zero of `Λ` has
  `½ ≤ Re w ≤ 3/2`); `zeros_on_line_of_edge` (the open-strip statement for one wave plus no zero on `Re w = 3/2` gives every
  zero on `Re w = 1`). No hypothesis beyond `HeckeWave`.
- New, `Erh.lean`: `all_zeros_on_line_of_dedekindFactor` (`HeckeWave` and `DedekindFactor ψ` put every zero of `Λ`, not
  only those with `Re w > ½`, on `Re w = 1`).
- Not closed this pass: `RamanujanPetersson`, `WaveZerosOnLine` / `DedekindFactor`, `SymSqEntire`, `SymTrivial` at `k = 2`
  (exact statements under Targets). The defects that are these open statements stay open.

## Defects repaired (second pass, from notes/WaveRamanujan.verify.md)
- `exists_lam_ne_seq` (empty antecedent) removed. In its place `exists_lam_ne_basis` (MultOneFull.lean): for the orthogonal
  waves of `exists_heckeWave_seq`, every `i ≠ j` has a prime with `lam i p ≠ lam j p`, no further hypothesis.
- `wave_L_inputs`: the conjunct `Summable (‖b n‖ n^{−σ})` is now labelled absolute convergence, and the Rankin–Selberg
  series is a separate conjunct `Summable (‖b n‖² n^{−σ})` for `σ > 1`, with the positive residue and the limit
  `(σ − 1) ∑ |b(n)|² n^{−σ} → residue` at `σ → 1⁺` (`HeckeWave.rankin_pole`, identified with `euler_one`'s `b` by
  `norm_coeff_unique`).
- `SymSqEntire` docstring: no longer says it is the input of the trivial bound; it says what it adds over `symSq_extend`.
- `wave_adelic_of_rp` / `wave_adelic_rp` docstrings: they take `RamanujanPetersson`; they say so.
- `DedekindFactor`: `dedekindFactor_half` proves that any `Z = G·Λ(· + ½)` vanishes at `½` (from `Λ(1) = 0`), so the
  number field in `DedekindFactor ψ` must have its `(u − 1)ζ_F` continuation vanishing at `½`.

## Targets
1. **Compose** — proved, no hypothesis beyond `HeckeWave` and `ψ z₀ ≠ 0`: `unterberger84_iff_ramanujan`
   (`Unterberger84 p ψ z₀ ↔ (lam p).re ^ 2 ≤ 4 * p`). BoostDecay from `HeckeWave.bounded`, period one from `inv`, real
   eigenvalue from `lam_real`. Also `unterberger84_iff_symTrivial'`.
2. **Ramanujan–Petersson** — not closed. Exact missing statement (`Door.lean`):
   `RamanujanPetersson := ∀ ψ s lam, HeckeWave ψ s lam → ∀ p, p.Prime → (lam p).re ^ 2 ≤ 4 * p`.
   Proved: `rp_iff_unterberger`, `rp_iff_symTrivial` (equivalences); `symTrivial_one_wave` (the `k = 1` symmetric power
   for every wave, no input, from `lam_le`). Corollaries under `hRP`: `wave_adelic_rp`, `wave_adelic_of_rp` (the tree's
   `wave_adelic` takes the strict `λ_p² < 4p` per prime; these take `RamanujanPetersson` and use `≤`, which
   `angle_of_ramanujan` accepts), `hy_level_waves` (`hy_level_photon` with the photon `none` and the waves as cusp states).
   `hy_level_pages` is about Brandt `HalfStepFamily`s with their own `Ramanujan` field and has no wave instance; the wave
   form is `hy_level_waves`. Neither corollary is input-free while `RamanujanPetersson` is open.
3. **Zeros** — not closed. Centre from `fe`: `Λ(w) = −Λ(2 − w)`, centre line `Re w = 1`, strip `½ < Re w < 3/2`
   (`zero_iff_reflect`, `re_reflect`, `zero_on_line`). Exact missing statement (`Zeros.lean`):
   `WaveZerosOnLine := ∀ ψ s lam, HeckeWave ψ s lam → ∀ w, 1/2 < w.re → w.re < 3/2 → mellin (gx ψ) w = 0 → w.re = 1`.
   How the tree's proofs go: `RH.AlpogePortErh.erh` is ERH for Dedekind zeta (`Alpoge.ExtendedRiemannHypothesis.Statement`:
   an entire `Z = (s − 1)ζ_F` on `Re s > 1` with every zero in `Re s > 0` on `½`); Dirichlet, Hecke and Artin `L` are
   reached by dividing a Dedekind zeta (OpenAI's Corollary 1.2, `heckeCriticalStrip`, `artinCriticalStrip`).
   What the wave's `L` has, in Lean (`wave_L_inputs`): entire `Λ`; `Λ(w) = −Λ(2 − w)`; Euler product of degree 2 on
   `Re w > 1` (`HasProd`); `Λ = 4πiC₁(2π)^{−(w+½)}M(w+½)L(w−½)` on `Re w > 3/2`; absolute convergence `∑|b(n)|n^{−σ}`,
   `σ > 1`; Rankin–Selberg `∑|b(n)|²n^{−σ}`, `σ > 1`, simple pole at 1 with positive residue; `Λ ≢ 0`
   (`exists_lambda_ne`). What it does not have: the ERH route's input
   `DedekindFactor ψ := ∃ F [Field F] [NumberField F] (G Z : ℂ → ℂ), Differentiable ℂ G ∧ Differentiable ℂ Z ∧
   (∀ u, 1 < u.re → Z u = (u − 1) * dedekindZeta F u) ∧ ∀ u, Z u = G u * mellin (gx ψ) (u + 1/2)`.
   Door proved: `zeros_on_line_of_dedekindFactor : DedekindFactor ψ → ∀ w, 1/2 < w.re → Λ w = 0 → w.re = 1`, and
   `waveZerosOnLine_of_dedekindFactor`, `all_zeros_on_line_of_dedekindFactor` (every zero, under `DedekindFactor ψ`).
   `dedekindFactor_half`: such an `F` has `Z(½) = 0`.
   Proved with no input (`ZeroFree.lean`): `L(u) ≠ 0` on `Re u > 1` (`L_ne_zero`), `Λ(w) ≠ 0` off `½ ≤ Re w ≤ 3/2`
   (`lambda_ne_zero_right`, `lambda_ne_zero_left`, `zeros_in_strip`). So the zeros of `Λ` are in the closed strip, and
   all of them are on `Re w = 1` exactly when `WaveZerosOnLine` holds and `Λ` has no zero on `Re w = 3/2`
   (`zeros_on_line_of_edge`). The edge statement still missing in Lean:
   `∀ ψ s lam, HeckeWave ψ s lam → ∀ w, w.re = 3/2 → mellin (gx ψ) w ≠ 0` (`L(1 + it) ≠ 0`).
4. **Symmetric square** — 4a not closed, 4b not closed. `symSq_extend` (proved): `F = symSqΛ` off `{0,1}`, `F = gammaSym·L(Sym²)`
   on `σ > 1`, `F(1 − w) = F(w)`, `F(1) = ‖ψ‖²/|C₁|²`, holomorphic at `0`, `1` and wherever `ξ ≠ 0`. Exact missing
   statement (`SymSq.lean`): `SymSqEntire := ∀ ψ s lam (h : HeckeWave ψ s lam) C₁, C₁ ≠ 0 → ∃ F, Differentiable ℂ F ∧
   ∀ w, w ≠ 0 → w ≠ 1 → completedRiemannZeta w ≠ 0 → F w = h.symSqΛ C₁ w` (what it adds: holomorphy at the zeros of `ξ`).
   4b `SymTrivial` at `k = 2`: proved under `RamanujanPetersson` (`symTrivial_two_rp`); `k = 1` proved with no input
   (`symTrivial_one_wave`). Exact missing statement for `k = 2`: `∀ ψ s lam, HeckeWave ψ s lam → ∀ p [Fact p.Prime] α β,
   α + β = ((lam p).re / √p : ℝ) → α * β = 1 → SymTrivial p α β 2`. No Lean statement derives it from `SymSqEntire`.
5. **Multiplicity one** — proved, no hypothesis. `multiplicityOne : MultiplicityOne` (MultOneFull.lean): two odd Hecke
   waves with equal `λ_p` at every prime have `s₂ = s₁ ∨ s₂ = 1 − s₁`. Proof: equal `b` (`heckeRec_eq`); with
   `Rᵢ = Γ((w+½+νᵢ)/2)⁻¹Γ((w+½−νᵢ)/2)⁻¹`, `C₂Λ₁R₁ = C₁Λ₂R₂` on `Re w > 3/2` then on `ℂ`; the two functional equations give
   `C₂Λ₁(w)(R₁(w)R₂(2−w) − R₁(2−w)R₂(w)) = 0`; `Λ₁ ≢ 0` (`exists_lambda_ne`, via `L(x) → b(1) = 1`); evaluating the
   bracket at `−½ − ν₁` gives a pole of `Γ` at `(ν₂ ∓ ν₁)/2`, which with `Re νᵢ = 0` is `0`. Consequences:
   `exists_lam_ne_full` (non-proportional waves differ in some `λ_p`), `exists_lam_ne_basis` (distinct waves of the
   orthogonal family differ in some `λ_p`), and `wave_door`'s third conjunct (a wave with the same `λ_p` at every prime,
   any `s'`, is a nonzero multiple on `ℍ`). Also `proportional`, `exists_lam_ne`, `exists_lam_ne_of_mult`.

## Next step
`RamanujanPetersson`, `WaveZerosOnLine` (or `DedekindFactor`), `SymSqEntire` and `SymTrivial` at `k = 2` are the open
statements, each above in Lean. The edge `L(1 + it) ≠ 0` (`Λ ≠ 0` on `Re w = 3/2`) is the next statement on target 3 with
the tree's inputs: `wave_L_inputs` gives the Rankin–Selberg series with its simple pole at `1`, and `symSq_extend` gives
`L(Sym²)` on `σ > 1`; a Lean statement deriving the edge from them is not yet written. For `SymSqEntire` the tree has the Rankin–Selberg unfolding (`ShimuraIntegral.lean`,
`ShimuraMellin.lean`, `RankinTheta.lean`) but not Shimura's theta integral for `L(Sym²)`, which is the route to holomorphy at
the zeros of `ξ`. The zero-free half planes are now proved (`zeros_in_strip`).

## Axioms (`sh scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/WaveRamanujan.lean`, exit 0)
```
'RH.GravityLaw.WaveRamanujan.unterberger84_iff_ramanujan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.unterberger84_iff_symTrivial'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.rp_iff_unterberger' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.rp_iff_symTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.symTrivial_one_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.symTrivial_two_rp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.wave_adelic_rp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.wave_adelic_of_rp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.hy_level_waves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zero_iff_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zero_on_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zeros_on_line_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.waveZerosOnLine_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zeros_on_line_of_dedekindFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.waveZerosOnLine_of_dedekindFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.WaveRamanujan.wave_L_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.symSq_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.heckeRec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lam_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lambda_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.multiplicityOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lam_ne_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lam_ne_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.dedekindFactor_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lam_ne_of_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.wave_door' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.all_zeros_on_line_of_dedekindFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.WaveRamanujan.euler_factor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.L_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.lambda_ne_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.lambda_ne_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zeros_in_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.zeros_on_line_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Forbidden scan (`sorry|axiom|native_decide|unsafe|implemented_by|admit|extern|#eval|partial def`) over the nine Lean files: no hits.
