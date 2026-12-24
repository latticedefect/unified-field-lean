# yang_mills_theta (2026-12-22): SU(2) lattice Yang–Mills on the torus, and `ζ`

Tom, 2026-12-22: "we're not really doing RH lean now we're now trying to prove the phsyics and number theory".

The Lean is in the tree: `Vendor/Whole/Dec22/YangMillsTheta/{ContinuumLimit, AreaTransform, LatticeZeta, HeckeLimit}.lean`,
namespace `RH.YangMillsTheta`, 50 theorems. `Axioms.lean` prints the axioms of each into `axioms.out`: all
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

## The Hecke side (`HeckeLimit.lean`; Tom, 2026-12-22: "Prove the link")

8. **The matched coupling** (`matched_weight`, `hecke_ratio_le_weight`). `matchedCoupling q = 2β*(q)` (`RH.ClassGaugeBridge`) is the
   coupling with `W_1 = 2√q/(q + 1)`, Ramanujan's bound over the trivial eigenvalue of a Hecke operator of degree `q + 1`.
9. **Its rate** (`tendsto_matchedCoupling_mul_sq`). `matchedCoupling q · (½ log q)² → 3` as `q → 1⁺`: `β(1 − W_1) → 3/2` against
   `(1 − sech η)/η² → 1/2`.
10. **`q → 1` is the continuum limit** (`tendsto_hecke_torus`, `tendsto_heckeSquare`). With `A (½ log q)²/6 → t` plaquettes the
    matched lattice torus converges to `ymTorus t`.
11. **Every prime** (`tendsto_prime_torus`). For real `p > 1`, the `(N + 1) × (N + 1)` torus matched to the degree `p^{1/(N + 1)}`
    converges to `ymTorus ((log p)²/24)`: the prime sets the area.
12. **The chain** (`hecke_gauge_zeta`): matched coupling, limit at every area, limit at every `p`, transform `Γ(s) ζ(2s)`, zeros on
    `Re s = 1/4`, in one statement.

What it does not say: `q` is a real parameter of the coupling. No Hecke operator of degree `q + 1` is in play for
non-integral `q`, and at an integral `q > 1` the lattice stays at a finite coupling. The area transform integrates over all areas,
not over the areas `(log p)²/24` of the primes.

`scratch/hecke_limit_check.py`, `.out`: quick test, not a receipt. At `p = 167` the square tori of side 4, 16, 64 give 1.046597,
1.038542, 1.038041 against 1.038007.

## Read with

- Migdal's solution of 2D Yang–Mills, its heat-kernel form, and theta's Mellin transform are classical. What is new to the
  record is the chain in Lean from the lattice integral to `ζ`. `paper/wilson_loops_2026-12-19.md` §8 had the
  heat-kernel weights as a reading, not in Lean.
- It is two-dimensional, on closed surfaces. It says nothing about the mass gap or the limit in four dimensions.
- `Σ_k` runs over all spins. The transform's variable is `2s`, so the line `Re s = 1/4` is `ζ`'s line `1/2`.
- Searched before starting (`git grep` over every `*.lean`, `NOTES.md`, `READING.md`, `DICTIONARY.md`, `docs/`, `paper/`, `STATE.md`,
  `LIVE_PROOF.md`): Witten zeta, heat kernel with gauge / Yang–Mills / Casimir, Villain, Migdal, `torusZ`, continuum limit with
  theta / torus / zeta. Found: the reading above, Villain weights for `ℤ/N` (`ym_gap_wick_2026-12-14`), no continuum limit
  of `torusZ`.

`scratch/continuum_check.py`, `.out`: quick test, not a receipt. `b(1 − W_1)` = 1.45815, 1.49621, 1.49962, 1.49996 at
b = 10, 100, 1000, 10000; the lattice sum at t = 0.3 is 1.509012 at b = 2000 against 1.509171 in the continuum.

## Next on this line (not done)

- Matter or a character on the holonomy, to reach `L(s, χ)`: the `ℤ/N` Villain weights and `thetaChi5` in
  `ym_gap_wick_2026-12-14/YMGap/WilsonVillain.lean` are the start.

## Genus `g` (`GenusGlue.lean`, `GenusZeta.lean`; Tom, 2026-12-23: "we have the geometry and the glueing of the flux", "Build genus g")

40 theorems in `RH.YangMillsTheta`, in `Axioms.lean` / `axioms.out` with the rest of the folder (169 theorems), all on
`[propext, Classical.choice, Quot.sound]` or fewer. No theorem has an open input.

1. **The lattice surface.** `disc β n` is `n + 1` plaquettes with the Wilson weight, each glued to the last along one link; `surface β (g + 1) n`
   glues a handle on `surface β g n`, two links `a, b` with holonomy `a b a⁻¹ b⁻¹`; `genusZ β g n tw` closes the loop on `±1`. All links are
   integrated over `sunHaar 2`. The closed surface has `n + 1` faces, `2g + n` links and one vertex.
2. **The gluing.** `∫ χ_j(U) χ_k(U⁻¹W) dU = δ_jk χ_k(W)/(k + 1)` (`chiK_glue`) and `∫∫ χ_k(a b a⁻¹ b⁻¹ W) = χ_k(W)/(k + 1)²` (`chiK_handle`), both from
   Schur's junction `schur_junction_native`. So surfaces glue along their loops, genera and plaquettes adding (`surface_glue`).
3. **Migdal's sum** (`genusZ_hasSum`): `Z/Z_β^{n+1} = Σ_k (−1)^{k tw} (k + 1)^{2−2g} κ_k^{n+1}`. At `g = 1` it is the lattice torus `torusZ` with the same
   number of plaquettes (`genusZ_one_eq_torusZ`), a different cell structure.
4. **The continuum limit** (`tendsto_genus`, `tendsto_genus_twisted`): `ymGenus g t = Σ_k (k + 1)^{2−2g} e^{−k(k+2)t}`.
5. **The transform** (`mellin_ymGenus`): `Γ(s) ζ(2s + 2g − 2)` for `Re s > max(0, 3/2 − g)`; with flux the factor `1 − 2^{3−2g−2s}`.
6. **The zeros.** For `g ≥ 2` the strip is outside the region where the integral converges, so the statement is for the analytic continuation, which is unique
   on the plane without the poles (`genus_continuation`). It vanishes in `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g` (`genus_zeros_on_line`), and for
   each `g` that is equivalent to `RiemannHypothesis` (`riemannHypothesis_iff_genus`). The input is the proved root: nothing here proves it from the
   gauge theory.
7. **Zero area** (`tendsto_zero_area`): `ζ(2g − 2)` for `g ≥ 2`; `π²/6` in genus two (`tendsto_zero_area_two`).

`scratch/genus_check.py`, `.out`: quick test, not a receipt. The lattice integral of `genusZ` sampled from Haar measure against the sum of 3, in eight
cases with `g = 0, …, 3`: all within 1.1 standard errors.

Not covered: SU(3). Four dimensions, where the fluxes through the faces of each cube are tied, is `RH.CubeGlue` (`plans_2026-12-23/cube_glue/`).

## What the record had before genus `g`

Searched after building, over the same places as in `plans_2026-12-23/rotor_lee_yang/NOTES.md`: Migdal, Witten zeta, 2D Yang–Mills, heat kernel with gauge or surface, genus with gauge or
moduli, `2g − 2`, pair of pants, flat connections, closed surface, commutator with Haar or character, handle, `a b a⁻¹ b⁻¹`, `ζ(2s ± …)`, `ζ(2g − 2)`.

- Genus one is the record's: Schultz's `torusZ`, `RH.MigdalJoin.migdal_torus`, and 1–12 above. Genus `g` was only in this file, as the next step with its weights and `ζ(2g − 2)`.
- `chiK_glue` and `chiK_handle` rest on Schultz's `schur_junction_native` and `char_orthonormal`; gluing one plaquette on is his `absorb` (`TorusRing.lean`).
- Fusing links of a closed surface, for any gauge group with scalar commutant in the defining representation, is `SphereFusion.integral_fuse` and `SphereRun.Chain.value` of `ym_gap`.
- Not found: a surface of genus `g ≥ 2` or `g = 0`, `surface_glue`, `genusZ_hasSum`, `mellin_ymGenus`, `genus_zeros_on_line`, `tendsto_zero_area`.

## SU(3) (`SU3Torus.lean`; Tom, 2026-12-22: "Try SU(3)")

`Vendor/Whole/Dec22/YangMillsTheta/SU3Torus.lean`, namespace `RH.SU3Torus`, 23 theorems; in `Axioms.lean` / `axioms.out` with the
rest of the folder, all on `[propext, Classical.choice, Quot.sound]` or fewer (`eisNorm_comm`: `[propext]`).

The continuum SU(3) torus of area `t` is defined by its heat-kernel sum over the irreps `(a, b)`, `Σ e^{−C₂(a,b) t}`
(`su3Torus`). The lattice limit is not done for SU(3): the record's lattice measure is SU(2) only.

1. **The Casimir is the Eisenstein norm** (`casimir_shift`): `C₂(a, b) + 1 = (m² + mn + n²)/3`, `m = a + 1`, `n = b + 1`: the norm
   form of `ℤ[ω]`.
2. **The area transform** (`mellin_su3Torus`): `Γ(s) 3^s Σ_{m,n ≥ 1} (m² + mn + n²)^{−s}`, `Re s > 1`.
3. **The `ℤ/3` flux sees the prime 3** (`three_dvd_eisNorm_iff`, `omega_pair`, `mellin_su3TorusTwisted`): with one unit of flux each
   irrep carries `ω` to its triality `a + 2b`; `3 ∣ N` exactly at triality zero, and the transform is `Γ(s) 3^s Σ w(N) N^{−s}`,
   `w = 1` on `3 ∣ N`, `−½` otherwise.
4. **The Eisenstein count** `EisensteinCount`: `Σ_{m,n ≥ 1} N^{−s} = ζ(s) L(s, χ₋₃) − ζ(2s)`, i.e.
   `#{m, n ≥ 1 : m² + mn + n² = N} = Σ_{d ∣ N} χ₋₃(d) − [N square]`. With it (`mellin_su3Torus_of_count`) the transform is
   `Γ(s) 3^s (Leta0 s − ζ(2s))`, `Leta0 = ζ · L(χ₋₃)` the record's `RH.PhotonSector.Leta0`. Proved in `EisensteinCount.lean`
   (below).
5. `su3_torus_eisenstein`: 1–4 in one statement.

What SU(3) adds over SU(2): SU(2)'s transform is `ζ(2s)` alone; SU(3)'s is the Dedekind zeta function of `ℚ(√−3)`, whose Euler
factor at `p` depends on `p mod 3` (split for `p ≡ 1`, inert for `p ≡ 2`). With flux, SU(2) gave the factor `1 − 2^{1−2s}` at 2;
SU(3) gives `½[(3^{1−s} − 1) ζ(s) L(s, χ₋₃) + (1 − 3^{1−2s}) ζ(2s)]`, a factor at 3 (proved in `EisensteinCount.lean`, below).

The SU(3) lattice measure and its limit are not in Lean.

`scratch/su3_check.py`, `.out`: quick test, not a receipt. The Casimir shift on `0 ≤ a, b ≤ 30`; the cone count against
`Σ_{d|N} χ₋₃(d) − [N square]` for every `N < 400`; `E(2) = 0.20286764` against `0.20286772`, `E(3)` equal to 8 digits; the twisted sum
`0.09272161` at `s = 2`, which the closed form above gives as `0.0927216`.

## The Eisenstein count (`EisensteinCount.lean`; Tom, 2026-12-22: "Prove the count")

`Vendor/Whole/Dec22/YangMillsTheta/EisensteinCount.lean`, namespace `RH.EisensteinCount`, 56 theorems; in `Axioms.lean` /
`axioms.out` with the rest of the folder (129 theorems), all on `[propext, Classical.choice, Quot.sound]` or fewer.
`RH.EisensteinCount.eisensteinCount : RH.SU3Torus.EisensteinCount`, and `mellin_su3Torus_eq`: the area transform of the
continuum SU(3) torus is `Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))` for `Re s > 1`, with no hypothesis.

For any `K` with `IsCyclotomicExtension {3} ℚ K` (instantiated at Mathlib's `CyclotomicField 3 ℚ`):

1. **`ζ_K = ζ · L(χ₋₃)`** (`dedekindZeta_eq_leta0`): OpenAI's Dedekind Euler product
   (`OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`), regrouped by the rational prime below each prime of `𝓞 K`, against
   the Euler products of `ζ` and `L(χ₋₃)`; the local factors agree by the splitting of `p` in `K` (`eis_splitting`: 3 ramified with
   `f = 1`, `p ≡ 1 mod 3` two primes of norm `p`, `p ≡ 2 mod 3` one of norm `p²`). The same route as
   `RH.ShtukaRH.dedekindZeta_eq_gaussLFun` for `ℚ(i)`.
2. **Ideals of norm `N` are the points of a sector** (`card_ideals_eq`, `N ≥ 1`): `ε = 1 + ζ₃` is a primitive sixth root of unity,
   `𝓞 K = ℤ + ℤε`, `N(m + nε) = m² + mn + n²` (`norm_pt`, via the matrix of multiplication on the basis `1, ζ₃`), the units are
   `ε^k`, `k < 6` (`unit_eq_eps_pow`, from Mathlib's `IsCyclotomicExtension.Rat.Three.Units.mem`), multiplying by `ε` is
   `(m, n) ↦ (−n, m + n)` (`pt_mul_eps`), and every nonzero point has exactly one of its six rotations in `{m ≥ 1, n ≥ 0}`
   (`exists_rot`, `rot_unique`). Ideals are principal (Mathlib's `three_pid`).
3. **`ζ_K` is the sector sum** (`hasSum_sec_dedekindZeta`): Mathlib's `dedekindZeta` is the `L`-series of the ideal counts; the
   sector sum converges (`summable_sec`, `m² + mn + n² ≥ m(n + 1)`), its fibres are finite (`fiber_finite`), and each fibre sums to the
   `N`-th term (`hasSum_fiber`).
4. **The sector is the cone plus its edge** (`tsum_sec_eq`): the edge `n = 0` has norm `m²` and sums to `ζ(2s)`; the rest is
   `eisSum`.

One snag: the import closure makes `Classical.decEq` the `DecidableEq (Fin 2)` instance, so `Matrix.det_fin_two` does not match
the norm's determinant directly; `norm_elt` restates it under that instance (`hdet`, by `convert`).

**One unit of `ℤ/3` flux** (Tom, 2026-12-22: "Prove the flux closed form"). `twisted_eq`: for `Re s > 1`,
`Σ_{m,n ≥ 1} w(N) N^{−s} = ½[(3^{1−s} − 1) ζ(s) L(s, χ₋₃) + (1 − 3^{1−2s}) ζ(2s)]`, `w(N) = 1` if `3 ∣ N` and `−½` otherwise; and
`mellin_su3TorusTwisted_eq`: the area transform of the SU(3) torus with one unit of flux is `Γ(s) 3^s` times that. Since
`w = (3/2)·[3 ∣ N] − ½`, it is `(3/2) A − ½ Σ_cone N^{−s}` with `A` the cone's norms divisible by 3:

5. **Ideals of norm `3M` are `(λ)` times those of norm `M`** (`card_ideals_three_mul`), `λ = 1 + ε`, `N(λ) = 3`: `(m + nε)λ =
   (m − n) + (m + 2n)ε` (`pt_mul_lam`), and `3 ∣ m² + mn + n²` forces `3 ∣ m − n`, so `λ` divides every element of norm
   divisible by 3 (`exists_mul_lam`); ideals are principal, and `(λ)` cancels.
6. **The sector's norms divisible by 3 sum to `3^{−s} ζ_K`** (`hasSum_sec_d3`): fibre by fibre the weighted sector sum is the
   `L`-series of `[3 ∣ N]·#{I : N(I) = N}`, whose `3M`-th term is `3^{−s}` times the `M`-th term of `ζ_K` (`term_three_mul`).
7. **The edge's** sum to `3^{−2s} ζ(2s)` (`hasSum_edge_d3`): `3 ∣ m²` exactly when `3 ∣ m`.
8. `tsum_cone_d3`: `A = 3^{−s} ζ L(χ₋₃) − 3^{−2s} ζ(2s)`, by the split of the sector (`tsum_split`, any summable function on it).

