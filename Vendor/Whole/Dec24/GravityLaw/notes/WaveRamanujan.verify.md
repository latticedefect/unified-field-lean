# WaveRamanujan — verification (2026-12-24, third pass)

Files read in full: `WaveRamanujan.lean`, `WaveRamanujan/{Door,Erh,MultOne,MultOneFull,SymSq,Zeros,ZeroFree}.lean`,
`Axioms/WaveRamanujan.lean`, `notes/WaveRamanujan.md`, `Defs.lean`. The module does not use `RH.GravityLaw`'s
definitions: it rests on `RH.BilliardBound.HeckeWave` (`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`).

## Compile
- `sh scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.WaveRamanujan`: exit 0, `Build completed successfully (16563 jobs).`
  (`compute/sage/gravity_law/WaveRamanujan/verify/build.out`).
- `sh scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/WaveRamanujan.lean`: exit 0. There are 34 `#print axioms` lines, and
  every one is `[propext, Classical.choice, Quot.sound]`. Two of them wrap over three lines
  (`compute/sage/gravity_law/WaveRamanujan/verify/axioms.out`).
- Forbidden scan (`sorry|axiom|native_decide|unsafe|implemented_by|admit|extern|#eval|partial def`) over the 9 Lean files:
  no hits.

## Domain and conventions
- `HeckeWave` is inhabited (`exists_heckeWave`, `exists_heckeWave_seq`), and both are used in the module. None of the
  hypothesis sets examined is contradictory.
- The centre is right. `HeckeWave.fe` gives `Λ(w) = −Λ(2 − w)`, so the centre line is `Re w = 1` and the critical strip is
  `½ < Re w < 3/2` (Zeros.lean:29,33).
- `euler_factor_ne_zero` (ZeroFree.lean:46). Quick test in `compute/sage/gravity_law/WaveRamanujan/verify/zerofree_check.py` (`.out`).
  It takes `p ∈ {2,3,5,7,11}`, `σ ∈ {1.0001, 1.1, 1.5}`, `|t| ≤ 20` and the extreme `b = ±(p+1)/√p`. The minimum of
  `|1 − b p^{−u} + p^{−2u}|` was ≥ 0.189 in every case, so it stays away from zero. This is consistent with the claim.
- The normalisation is consistent: `b(p) = λ_p/√p` and the factor is `1 − b(p)p^{−u} + p^{−2u}`. So `(Re λ_p)² ≤ 4p`
  is `|b(p)| ≤ 2` (`euler_check.py`, `.out`).

## Targets
1. **ok.** `unterberger84_iff_ramanujan` (Door.lean:60). From `HeckeWave`, a prime `p` and `ψ z₀ ≠ 0` it proves
   `Unterberger84 p ψ z₀ ↔ (lam p).re ^ 2 ≤ 4p`. There is no other hypothesis.
2. **RamanujanPetersson: missing.** It is a `def` (Door.lean:74) and is not proved. What is proved with no input:
   `rp_iff_unterberger` (:78), `rp_iff_symTrivial` (:90) and the `k = 1` case `symTrivial_one_wave` (:116).
   **The corollaries are conditional on `RamanujanPetersson`:** `wave_adelic_rp` (:126), `wave_adelic_of_rp` (:150) and
   `hy_level_waves` (:169). `hy_level_pages` (HYLevel.lean:206) is about `HalfStepFamily`, so the wave form is
   `hy_level_waves`.
3. **Conditional on `DedekindFactor` / `WaveZerosOnLine`.**
   - `WaveZerosOnLine` (Zeros.lean:44) is stated and not proved.
   - `all_zeros_on_line_of_dedekindFactor` (Erh.lean:31) proves every zero is on `Re w = 1`, using the tree's
     `RH.AlpogePortErh.erh` and `DedekindFactor ψ` (Zeros.lean:51). No wave is given a `DedekindFactor`.
   - New and proved from `HeckeWave` alone (ZeroFree.lean): `euler_factor_ne_zero`, `L_ne_zero`,
     `lambda_ne_zero_right`, `lambda_ne_zero_left`, and `zeros_in_strip` (every zero has `½ ≤ Re w ≤ 3/2`).
     `zeros_on_line_of_edge` (:183) needs two more hypotheses: the open-strip statement and no zero on `Re w = 3/2`.
   - `wave_L_inputs` (Zeros.lean:89) lists the inputs the wave's `L` has: entire `Λ`, the functional equation, a degree-2
     `HasProd` Euler product, the Mellin factorisation, absolute convergence, and Rankin–Selberg with a positive-residue
     pole.
   - `dedekindFactor_half` (Zeros.lean:114) shows that any witness `F` needs `ζ_F(½) = 0`. So `F = ℚ` is excluded,
     because `ζ(½) ≈ −1.46`.
   - The target asked for the missing inputs to be supplied. They are not.
4. **4a, entire symmetric square: missing.** `SymSqEntire` (SymSq.lean:102) is stated and not proved. `symSq_extend`
   (SymSq.lean:29) gives holomorphy only at `0`, at `1` and where `ξ ≠ 0`.
   **4b, SymTrivial at k = 2: conditional on `RamanujanPetersson`.** `symTrivial_two_rp` (Door.lean:109) takes `hRP`.
5. **ok.**
   - `multiplicityOne : MultiplicityOne` (MultOneFull.lean:107) has no hypothesis.
   - `exists_lam_ne_full` (:197) gives non-proportional waves a prime where their `λ_p` differ.
   - `exists_lam_ne_basis` (:204) applies this to the orthogonal family. It is not vacuous: the family exists, and
     `not_proportional_of_orth` (MultOne.lean:150) shows its members are not proportional.

## Defects
- Door.lean:74 — `RamanujanPetersson` (target 2) is not proved, and Door.lean:109,126,150,169 take it as a hypothesis.
- Zeros.lean:44 — `WaveZerosOnLine` (target 3) is not proved. It is reached only under `DedekindFactor` (Zeros.lean:51,
  Erh.lean:24,31), which no wave is given.
- ZeroFree.lean:183 — `zeros_on_line_of_edge` takes the edge statement (no zero on `Re w = 3/2`) as an unproved
  hypothesis.
- SymSq.lean:102 — `SymSqEntire` (target 4a) is not proved. `symSq_extend` leaves out the zeros of `ξ`.
- Door.lean:169 — the input-free `hy_level_pages` corollary of target 2 exists only as `hy_level_waves`, under `hRP`.

## Docstrings
No docstring claims more than its statement. The titles on `WaveZerosOnLine` and `SymSqEntire` now describe the Prop
being defined (Zeros.lean:41, SymSq.lean:99). The ZeroFree docstrings match their statements.

## Verdict
- Every file compiles and there are no forbidden constructs.
- All 34 axiom lines are standard.
- No target is weakened, vacuous, not_by_law or does_not_compile. Targets 1 and 5 are ok. Targets 2, 3 and 4 are missing
  or conditional on the named Props above.
- **pass = true.**
