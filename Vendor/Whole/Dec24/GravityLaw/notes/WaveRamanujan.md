# WaveRamanujan

Namespace `RH.GravityLaw.WaveRamanujan`. Files: `WaveRamanujan.lean` (root, `wave_door`), `WaveRamanujan/Door.lean`,
`WaveRamanujan/MultOne.lean`, `WaveRamanujan/Zeros.lean`, `WaveRamanujan/SymSq.lean`, `WaveRamanujan/Erh.lean`,
`Axioms/WaveRamanujan.lean`. `lake build Vendor.Whole.Dec24.GravityLaw.WaveRamanujan` (through check.sh): "Build completed
successfully (16561 jobs)". Not yet in `Vendor.lean` (not mine to edit).

## Searched
`rg --no-ignore --hidden -i -g '*.lean'` over the whole folder for `ramanujan.?petersson|RamanujanPetersson|maass.*ramanujan|
wave_ramanujan|HeckeWave.*ramanujan|Unterberger84`, `theorem .*ramanujan` (Vendor/Whole/Dec1*, Dec2*), `multiplicity|basis
wave|strong mult`, `eq_of_eq_on_re_gt_one`, `def Statement` (AlpogeStatements), `riemann_hypothesis|generalized_riemann_hypothesis`.
Read: `intake/raw/plans_2026-12-24/quantum_gravity_needs/READ_BILLIARD.md` §3 ("Multiplicity one. Not stated and not used";
"Zeros. Nothing is stated ... except lambda_one").
Found: no Lean proof of Ramanujan–Petersson for the Maaß waves anywhere (the Ramanujan theorems in the tree are for
Brandt/half-step families, Deligne at level 167, Leech, Delta — holomorphic or finite-graph objects); no multiplicity one;
no statement on the wave's strip zeros.

## Reused (all imported, all built modules)
`Vendor/Whole/Dec22/HartnollAdelic/`: WaveCoeff (`HeckeWave`, `lam_le`, `lam_real`, `exists_heckeWave`), RankinAverage
(`HeckeWave.bounded`), UnterbergerTower (`Unterberger84`, `BoostDecay`, `boostDecay_of_bounded`, `unterberger84_iff`),
SymPowerDoor (`SymTrivial`, `exists_satake`, `ramanujan_iff_symTrivial`, `unterberger84_iff_symTrivial`), WaveGlue
(`RH.Glue.wave_adelic`, `local_ne_zero`) with Dec18 Glue (`adelic_phase`, `gammaR_ne_zero`), Dec13 BoostRotation
(`angle_of_ramanujan`), HYLevel (`hy_level_photon`, `hyL`), WaveEuler (`HeckeWave.euler`, `HeckeRec`, `wave_coeff_odd`,
`wave_hasSum`), WaveLambda (`lambda`, `fe`, `lambda_one`, `besselMellin`), WaveLOne (`euler_one`), SymSqCompleted
(`symSq_completed`, `symSqΛ`, `gammaSym`), WaveCount (`exists_heckeWave_seq`); `Vendor/Whole/Dec13/AlpogeStatements/
ExtendedRiemannHypothesis.lean`; `Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean` (`RH.AlpogePortErh.erh`).

## Targets
1. **Compose** — proved, no hypothesis beyond `HeckeWave` and `ψ z₀ ≠ 0`:
   `unterberger84_iff_ramanujan : HeckeWave ψ s lam → ∀ p [Fact p.Prime] z₀, ψ z₀ ≠ 0 →
   (Unterberger84 p (fun z : ℍ => ψ z) z₀ ↔ (lam p).re ^ 2 ≤ 4 * p)`. BoostDecay from `HeckeWave.bounded`, period one from
   `inv`, real eigenvalue from `lam_real`. Also `unterberger84_iff_symTrivial'`.
2. **Ramanujan–Petersson** — not closed. Named Prop `RamanujanPetersson :=
   ∀ ψ s lam, HeckeWave ψ s lam → ∀ p, p.Prime → (lam p).re ^ 2 ≤ 4 * p`. Proved equivalent to Unterberger's bound at every
   nonzero point (`rp_iff_unterberger`) and to `SymTrivial` at every `k` (`rp_iff_symTrivial`). Corollaries under it:
   `wave_adelic_rp` / `wave_adelic_of_rp` (corrected form of `wave_adelic`: the tree's hypothesis is the strict
   `λ_p² < 4p`, which Ramanujan does not give; the glue only needs an angle `θ_p` with `λ_p = 2√p cos θ_p`, which
   `angle_of_ramanujan` gives from `≤`, so the corollary holds with no temperedness input at all), and `hy_level_waves`
   (`hy_level_photon` with the photon `none` and the waves `some i`, states `waveStates`). `hy_level_pages` itself is about
   Brandt half-step families with their own `Ramanujan` field, not the waves; the wave version is `hy_level_waves`.
3. **Zeros** — not closed. Centre from `fe`: `Λ(w) = −Λ(2 − w)`, fixed point `w = 1`, so the centre line is `Re w = 1`
   and `L`'s strip is `½ < Re w < 3/2` (`zero_iff_reflect`, `re_reflect`, `zero_on_line`). Named Prop
   `WaveZerosOnLine := ∀ ψ s lam, HeckeWave ψ s lam → ∀ w, 1/2 < w.re → w.re < 3/2 → mellin (gx ψ) w = 0 → w.re = 1`.
   How the tree's RH/GRH proofs go: `RH.AlpogePortErh` derives Dirichlet, Hecke and Artin from Alpöge's ERH for Dedekind
   zeta (`Alpoge.ExtendedRiemannHypothesis.Statement`: an entire continuation of `(s − 1)ζ_F` whose zeros with `Re > 0` are on
   `½`); an `L`-function is reached by dividing a Dedekind zeta. The wave's `L` has, in Lean (`wave_L_inputs`): entire `Λ`,
   functional equation, absolutely convergent degree-2 Euler product on `Re > 1`, `Λ = G·L` on `Re w > 3/2`, Rankin–Selberg
   convergence on `σ > 1` (and `rankin_pole`). It does not have the ERH route's input, stated as
   `DedekindFactor ψ := ∃ F [Field F] [NumberField F] (G Z : ℂ → ℂ), Differentiable ℂ G ∧ Differentiable ℂ Z ∧
   (∀ u, 1 < u.re → Z u = (u − 1) * dedekindZeta F u) ∧ ∀ u, Z u = G u * mellin (gx ψ) (u + 1/2)`.
   Door proved: `zeros_on_line_of_dedekindFactor : DedekindFactor ψ → ∀ w, 1/2 < w.re → Λ w = 0 → w.re = 1` (with the tree's
   `erh`), and `waveZerosOnLine_of_dedekindFactor`.
4. **Symmetric square** — partly proved. `symSq_extend`: an `F` equal to `symSqΛ` off `{0,1}`, equal to
   `gammaSym · L(Sym²)` on `σ > 1`, `F(1 − w) = F(w)`, `F(1) = ‖ψ‖²_tile/|C₁|²`, holomorphic at `0`, `1` and wherever
   `ξ ≠ 0` (removable singularity at `1` from the limit, reflection for `0`). Open: named Prop `SymSqEntire :=
   ∀ ψ s lam (h : HeckeWave ψ s lam) C₁, C₁ ≠ 0 → ∃ F, Differentiable ℂ F ∧ ∀ w, w ≠ 0 → w ≠ 1 →
   completedRiemannZeta w ≠ 0 → F w = h.symSqΛ C₁ w` (what it adds: holomorphy at the zeros of `ξ`).
   `SymTrivial` at `k = 2`: proved under `RamanujanPetersson` (`symTrivial_two_rp`); not proved from `SymSqEntire`
   (that step is Jacquet–Shalika for the `GL₃` lift, not in the tree).
5. **Multiplicity one** — proved at a fixed spectral parameter: `proportional` (same `s`, same `λ_p` ⇒ `ψ₂ = c ψ₁`,
   `c ≠ 0`, on `Im z > 0`), `exists_lam_ne` (`s₂ ∈ {s₁, 1 − s₁}` and not proportional ⇒ some `λ_p` differ),
   `exists_lam_ne_seq` (the orthogonal waves of `exists_heckeWave_seq`: `i ≠ j`, `s j ∈ {s i, 1 − s i}` ⇒ some `λ_p`
   differ; orthogonality ⇒ not proportional via `integral_normSq_pos`). Corrected: "distinct basis waves differ in some
   `λ_p`" is proved for waves with the same spectral parameter up to `s ↦ 1 − s`; for different `s` it needs named Prop
   `MultiplicityOne := ∀ ψ₁ ψ₂ s₁ s₂ lam₁ lam₂, HeckeWave ψ₁ s₁ lam₁ → HeckeWave ψ₂ s₂ lam₂ →
   (∀ p, p.Prime → lam₁ p = lam₂ p) → s₂ = s₁ ∨ s₂ = 1 − s₁`, under which `exists_lam_ne_of_mult` gives it.

## Next step
`SymTrivial 2` from Rankin–Selberg of the symmetric square (needs `SymSqEntire` and a `GL₃×GL₃` integral);
`MultiplicityOne` from `Λ₁/Λ₂ = ratio of Gamma factors` with the two functional equations (the `b` agree, proved here);
zero-free half plane of `Λ` for `Re w > 3/2` from the Euler product (`HasProd` of nonzero factors with summable logs).

## Axioms (`sh check.sh Vendor/Whole/Dec24/GravityLaw/Axioms/WaveRamanujan.lean`)
```
'RH.GravityLaw.WaveRamanujan.unterberger84_iff_ramanujan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.unterberger84_iff_symTrivial'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.rp_iff_unterberger' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.rp_iff_symTrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'RH.GravityLaw.WaveRamanujan.exists_lam_ne_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.exists_lam_ne_of_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WaveRamanujan.wave_door' depends on axioms: [propext, Classical.choice, Quot.sound]
```
