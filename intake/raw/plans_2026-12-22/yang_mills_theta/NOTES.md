# yang_mills_theta (2026-12-22): SU(2) lattice Yang–Mills on the torus, and `ζ`

Tom, 2026-12-22: "we're not really doing RH lean now we're now trying to prove the phsyics and number theory".

The Lean is in the tree: `Vendor/Whole/Dec22/YangMillsTheta/{ContinuumLimit, AreaTransform, LatticeZeta}.lean`, namespace
`RH.YangMillsTheta`, 36 theorems. `Axioms.lean` prints the axioms of each into `axioms.out`: all
`[propext, Classical.choice, Quot.sound]`. No theorem has an open input.

## What it joins

The left side is a lattice gauge theory: `YMCentre.Toy2D.torusZ m n β tw`, the integral of the Wilson weight over product Haar
measure on the links of an `(m + 1) × (n + 1)` torus, SU(2) on each link (Seth Schultz's module, in the tree through
`RH.MigdalJoin`). The right side is Mathlib's `riemannZeta`.

1. **The weak-coupling rate** (`tendsto_weight`). `W_k(β) = I_{k+1}(β)/I_1(β)` is the spin-`k/2` weight, and
   `β (1 − W_k(β)) → k(k + 2)/2`, its Casimir. `k = 1` is the content: `y = β(1 − W_1)` has
   `(e^{2β}(y − 3/2))' = e^{2β}(1 − W_1)(y − 2) ≤ 0` by the Riccati equation (`gap_antitone`), with `y ≤ 2` from
   `W_2 ≤ W_1²` (`gap_le_two`) and `y ≥ 3W_1/(1 + W_1)` from `W_1' ≥ 0` (`le_gap`). The other `k` follow by the Bessel recursion.
2. **The continuum limit** (`tendsto_torus`, `tendsto_torus_twisted`, `tendsto_square`). If `β → ∞` and the number of plaquettes
   `A` has `A/(2β) → t > 0`, then `Z/Z_β^A → Σ_k e^{−k(k+2)t}`, and with one unit of 't Hooft flux `Σ_k (−1)^k e^{−k(k+2)t}`. Limit
   and sum are exchanged by `W_k^A ≤ (W_1^A)^k` (`RH.WilsonTorus.wilson_le_pow`, Seth's chain).
3. **The area transform** (`mellin_ymTorus`). `∫_0^∞ e^{−t} Z(t) t^{s−1} dt = Γ(s) ζ(2s)` for `Re s > 1/2`.
4. **The flux is a local factor** (`mellin_ymTorusTwisted`). In the twisted sector the transform is
   `(1 − 2^{1−2s}) Γ(s) ζ(2s)`: the centre `ℤ/2` of the gauge group acts at the prime 2.
5. **Area duality** (`area_duality`). `1 + 2e^{−t}Z(t) = √(π/t)(1 + 2e^{−π²/t}Z(π²/t))`: small and large area exchanged.
6. **The strip** (`mellin_ymRenorm`, through `mellin_strip` for any `WeakFEPair`). With the small-area divergence `√(π/t)/2`
   subtracted the transform converges for `0 < Re s < 1/2` and is `Γ(s) ζ(2s)` there.
7. **RH on the gauge theory** (`riemannHypothesis_iff_ymTorus`): `RiemannHypothesis` ⇔ that transform vanishes in the strip only
   on `Re s = 1/4`. With `RH.riemann_hypothesis`, it does (`ymTorus_zeros_on_line`). `lattice_yangMills_zeta` is the whole
   chain in one statement.

## Read with

- Migdal's solution of 2D Yang–Mills, its heat-kernel form, and theta's Mellin transform are classical. What is new to the
  record is the chain in Lean from the lattice integral to `ζ`. `paper/wilson_loops_2026-12-19.md` §8 had the
  heat-kernel weights as a reading, not in Lean.
- It is two-dimensional and on a torus. It says nothing about the mass gap or the limit in four dimensions.
- `Σ_k` runs over all spins. The transform's variable is `2s`, so the line `Re s = 1/4` is `ζ`'s line `1/2`.
- Searched before starting (`git grep` over every `*.lean`, `NOTES.md`, `READING.md`, `DICTIONARY.md`, `docs/`, `paper/`, `STATE.md`,
  `LIVE_PROOF.md`): Witten zeta, heat kernel with gauge / Yang–Mills / Casimir, Villain, Migdal, `torusZ`, continuum limit with
  theta / torus / zeta. Found: the reading above, Villain weights for `ℤ/N` (`ym_gap_wick_2026-12-14`), no continuum limit
  of `torusZ`.

`scratch/continuum_check.py`, `.out`: quick test, not a receipt. `b(1 − W_1)` = 1.45815, 1.49621, 1.49962, 1.49996 at
b = 10, 100, 1000, 10000; the lattice sum at t = 0.3 is 1.509012 at b = 2000 against 1.509171 in the continuum.

## Next on this line (not done)

- Closed surfaces of genus `g`: the weights become `(k + 1)^{2−2g} e^{−k(k+2)t}`, and at zero area the sum is `ζ(2g − 2)`.
  Needs the genus-`g` lattice, which is not in the tree.
- Matter or a character on the holonomy, to reach `L(s, χ)`: the `ℤ/N` Villain weights and `thetaChi5` in
  `ym_gap_wick_2026-12-14/YMGap/WilsonVillain.lean` are the start.
