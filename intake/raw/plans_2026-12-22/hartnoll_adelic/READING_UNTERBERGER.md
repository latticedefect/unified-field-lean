# A. Unterberger's Ramanujan scheme, read in full, and what it is on Hartnoll–Yang's wave

Tom, 2026-12-22: "Build Unterberger's proof on our wave and update the viewr"; then, on hearing the proof is withdrawn,
"maybe we can fix it", "the bost decay".

## 1. The sources and their status

| arXiv | Title | Version read | Status |
|---|---|---|---|
| 2001.10956 | Ramanujan–Petersson and Selberg conjectures for Maass forms | v17, 21 Oct 2026, 60 pp., all pages; references past [18] not read | **Withdrawn by the author**, v18 of 26 Oct 2026. Comment, checked on the abs page 2026-12-22: Proposition 8.4 is false and kills the proof; the wrong proof he had in mind would also have disproved RH. |
| 2004.00284 | A unified scheme of approach to Ramanujan conjectures | v12, 22 Mar 2026, 19 pp., all pages | Not withdrawn. Proves the holomorphic case (Deligne's bound, weight `m + 1`, `SL₂(ℤ)`), not the Maass case. Its §4 is, in its words, an exact replica of the Maass paper's Hecke algebra (v17 §6); its analysis (§5) is different. Written before the withdrawal. |

Correction in place: `NOTES.md`, `LINEUP.md` and `dag/STATE.md` said both preprints claimed the Maass case and were
unchecked. The Maass paper is withdrawn by its author; 2004.00284 is the holomorphic case.

## 2. The Maass paper, section by section (v17)

- **§1–3.** Automorphic distributions: tempered distributions on `ℝ²` invariant under `SL₂(ℤ)` acting linearly. The pair
  `2iπℰ = x∂ₓ + ξ∂_ξ + 1` (Euler, commutes with `SL₂(ℝ)`) and `2iπℰ♮ = x∂ₓ − ξ∂_ξ` (eq. 1.4). The Hecke operator in the
  plane is `T_p^plane = p^{−½+iπℰ♮} + p^{½−iπℰ♮} σ₁` (1.6), `σ_r 𝔖(x, ξ) = p^{−r} ∑_{b mod p^r} 𝔖(x + bξ/p^r, ξ)` (1.7).
- **§4.** The map `Θ𝔖(z) = ⟨𝔖, exp(−π|x − zξ|²/Im z)⟩` to functions on `ℍ` (4.1), intertwining the linear action with the
  Möbius action; `Θ(π²ℰ²𝔖) = (Δ − ¼)Θ𝔖` (4.2); `Θ(p^{2iπℰ♮}𝔖)(z) = Θ𝔖(p²z)` (p. 11). The Weyl calculus `Ψ` (4.5–4.6).
- **§5.** Hecke distributions `𝔑_{χ,iλ}` (5.1), with `Θ𝔑 = 𝒩` a Hecke–Maass form (5.13, 5.20); `T_p^plane 𝔑 = b_p 𝔑` (5.25),
  so Ramanujan is `|b_p| ≤ 2` (Hecke normalisation, `T_k f = k^{−½} ∑_{ad=k, b mod d} f((az + b)/d)`, 5.8).
- **§6.** `T = R + R⁻¹σ₁ = R + σ₁^{(1)}R⁻¹` with `R = p^{−½+iπℰ♮}` (6.19). Lemma 6.2: on distributions of period one
  (`Inv(1)`), `R^ℓσ_r ~ σ_{ℓ+r}R^ℓ`, `R^{−ℓ}σ_r ~ σ_r^{(ℓ)}R^{−ℓ}`, `σ_rR⁻¹σ₁ ~ R⁻¹σ_{r+1}`. **Prop. 6.3**: `T^k =
  ∑_{ℓ≤k} R^{k−2ℓ}(α⁽⁰⁾_{k,ℓ} I + ⋯ + α⁽ℓ⁾_{k,ℓ} σ_ℓ)` with nonnegative integers, `∑_r α⁽ʳ⁾_{k,ℓ} = C(k, ℓ)`, and
  `α⁽ʳ⁾_{k,ℓ} ≠ 0 ⇒ 2ℓ − k − r ≤ 0` (6.20).
- **§7.** The generating object `𝔅 = ½ ∑_{g∈Γ/N} 𝔰¹₁ ∘ g⁻¹` (Poincaré series), its spectral decomposition (7.5): every Hecke
  distribution occurs with weight `Γ(j ∓ iλ_r/2)/‖𝒩^{r,ι}‖²`.
- **§8.** The Weyl calculus applied to `𝔅`. Thm 8.1 (the operator with symbol `𝔅_{a,c}` factorises), Cor. 8.2 (`ℰ⁴𝔅` converges),
  Lemma 8.3 (covariance). **Theorem 8.4**: with `𝔅^{[4]} = ℰ⁴𝔅`, `p` prime and `q = pⁿ`, `n ∈ ℤ`, the distributions
  `q^{1−2iπℰ♮} σ_r 𝔅^{[4]}` stay in a weakly bounded subset of `𝒮'(ℝ²)`, uniformly in `n ∈ ℤ` and `r ≥ 0`. This is the
  step the withdrawal calls Proposition 8.4 (v17 has no Proposition 8.4; its 8.4 is this theorem). Its proof splits into four
  cases by `|a|` against `|c|` and `q` against 1; the last case (`q > 1`, `|a| ≥ 4|c|`) rests on Lemma 8.5 and the remark after
  (8.35) that the factor `q` disappears.
- **§9.** Thm 9.2: Prop. 6.3 plus Theorem 8.4 give `2^{−2N}(T_p^plane)^{2N}𝔅` bounded, since `∑_ℓ C(2N, ℓ) = 2^{2N}`. Prop. 9.3
  (Eisenstein part), 9.4 (spectral localisation by `Φ_N(2iπℰ)`), **Theorem 9.5**: `|b_p| ≤ 2δ` for every `δ > 1`, so `|b_p| ≤ 2`.
- **§10.** The holomorphic case by a transfer `Λ` (the same as 2004.00284). **§11–12.** Selberg's conjecture for `Γ₀(M)` by the
  same scheme with `q^{2iπℰ}` in place of the Hecke powers (Prop. 11.1, Thm 11.2), printed twice.

## 3. 2004.00284 (holomorphic), section by section

§2: the representation `Ω` on `𝒮'(ℝ²)`, `Θ_m` onto the discrete series `𝒟_{m+1}` (Prop. 2.1), Poincaré series `𝔗_M`
(2.19). §3: `ℛ⁴𝔗_M` converges (Thm 3.1). §4: `T̃ = p^{−m/2}T_p^plane = H + σ₁^{(1)}H⁻¹ = H + H⁻¹σ₁`, `H = p^{−½−iπℰ}`
(4.13), and Thm 4.3, the same expansion as Prop. 6.3. §5: Thm 5.1, `q^{−1−2iπℰ}σ_r 𝔗_M` bounded uniformly in `n, r` (the
analogue of Theorem 8.4, by a different estimate, (5.7)–(5.10)). §6: Thm 6.1, `|b_p| ≤ 2p^{m/2}`, using that cusp forms of
weight `m + 1` are finite combinations of Poincaré series. §7: the comparison with the Maass case.

## 4. The scheme on the half plane, in Lean (`Vendor/Whole/Dec22/HartnollAdelic/UnterbergerTower.lean`)

Under `Θ`, `p^{iπℰ♮}` is `z ↦ pz` and `τ[γ]` is `z ↦ z + γ`, so on functions of the half plane

- `R = boostOp`: `(RF)(z) = p^{−½}F(pz)`, the boost of rapidity `η = ½ log p` with weight `p^{−½} = e^{−η}`
  (`RH.BoostRotation.rapidity`, `exp_neg_rapidity`);
- `R⁻¹σ₁ = lowerOp`: `(UF)(z) = p^{−½}∑_{j<p}F((z + j)/p)`, Atkin's `U_p`;
- `heckeOp_eq_boost_add_lower`: `RH.BilliardBound.heckeOp p = √p (R + U)`; `lowerOp_boostOp`: `UR = 1` on functions of
  period one (`Per`).

His `σ_r` is `R^rU^r` there (his Lemma 6.2), so each term `R^{k−2ℓ}σ_r` of Prop. 6.3 is a reduced word `R^jU^i` with
`j = k − 2ℓ + r ≥ 0` (condition (ii)). The Lean states Prop. 6.3 in that form:

- `bicyclic_pow`: in any ring with `ur = 1`, `(r + u)^k = ∑_{w ∈ {r,u}^k} r^{j_w}u^{i_w}`; `nf_le`: `j_w + i_w ≤ k`;
  `nf_balance`: `j_w − i_w` = (number of `r`) − (number of `u`). The words with `ℓ` letters `u` number `C(k, ℓ)`: his `α`.
- `Unterberger84 p F z₀`: for every `δ > 1`, `‖R^jU^iF(z₀)‖ ≤ C_δ δ^{j+i}`, the weak form of Theorem 8.4 that Theorem 9.5 uses.
- `unterberger_door` (his 9.2 + 9.5): `Per F`, `T_pF = λF`, `F(z₀) ≠ 0`, `Unterberger84` ⇒ `|λ| ≤ 2√p`.

## 5. The boost decay (Tom: "the bost decay")

On an eigenfunction the reduced terms are computed exactly:

- `lowerOp_pow_tower`: `U^{i+1}F = c_{i+1}F − c_iRF`, `c_k = a_k/√p^k`, `a_k = RH.BoostRotation.heckePow p λ k`. So
  `R^jU^{i+1}F(z₀) = c_{i+1}·p^{−j/2}F(p^jz₀) − c_i·p^{−(j+1)/2}F(p^{j+1}z₀)`.
- `towerC_rotation`: under Ramanujan `λ = 2√p cos θ` and `c_k = χ_k(θ)`, the `SU(2)` character, `|χ_k| ≤ k + 1`.
  `towerC_boost`: above it `λ = 2√p cosh η` and `c_k = B_k(η)`, which grows like `e^{kη}`.
- `unterberger84_iff`: if `F` decays along the boost at `z₀` (`BoostDecay`: `‖R^jF(z₀)‖ ≤ C_δ δ^j`; it holds for any bounded
  `F`, `boostDecay_of_bounded`), the weak Theorem 8.4 at `z₀` holds **exactly when** `λ² ≤ 4p`.
- `wave_unterberger`: the same for Hartnoll–Yang's wave of `exists_hecke_wave`.

So on the wave the bound Unterberger needs splits into two directions. Along the boost (`j`, toward the cusp) it is the wave's
own decay, which holds for a cusp form. Along the down-steps (`i`) it is the Hecke tower at `p`, a rotation exactly under
Ramanujan and a boost above it. The weak Theorem 8.4 on the wave is Ramanujan at `p`, not a route around it: the boost
direction cannot fix it, because the boost direction is not where the growth is.

**The other direction of the boost, toward the boundary.** `R` is an isometry of `L²(Γ_∞\ℍ, dx dy/y²)` (the strip
`0 ≤ x < 1`): `w = pz` maps the strip onto `p` strips and the measure is invariant. `U` is its adjoint there. So
`T_p/√p = R + R*` has norm at most 2 on that space, and Ramanujan would follow for any eigenfunction of finite mass on the
strip. The wave does not have finite mass there: its horocycle mass `m(y) = ∫₀¹|ψ(x + iy)|²dx` tends to `(3/π)‖ψ‖²` as
`y → 0` (equidistribution of long closed horocycles, Zagier, Sarnak), so `∫ m(y) dy/y²` diverges. With the weight `y^s`,
`‖R‖ = p^{−s/2}`, `‖U‖ = p^{s/2}`, the mass is finite only for `s > 1`, and the bound is `|b_p| ≤ p^{s/2} + p^{−s/2}`: Hecke's
trivial bound. This paragraph is derived here, not in Lean.

**Quick test** (`scratch/unterberger_boost.py`, `.out`; LMFDB `1.0.1.1.1`, the first odd level-1 Maass form,
`R = 9.53369526135`, 1000 coefficients in `scratch/maass_1.0.1.1.1.csv`; no receipt):

- `T_2ψ = b_2ψ` at `z₀ = 0.1234 + 0.9i` with `b_2 = −1.06833355122` (a rotation, `θ = 2.1343`, `|c_k| ≤ 1.1829`).
- `U^iψ(z₀)` computed directly from `2^i` values of `ψ` agrees with `c_{i+1}ψ(z₀) − c_iRψ(z₀)` for `i = 1, …, 6`, differences
  below `3.2 × 10⁻¹⁹` on values near `10⁻⁷`.
- `|R^jU^iψ(z₀)|` on `j, i ≤ 8`: bounded in `i` (the rotation), and falling from `~10⁻⁷` at `j = 0, 1` to `~10⁻¹³` at `j = 2`
  and `~10⁻²²` at `j = 3`: the decay toward the cusp.
- Horocycle mass `m(y)`: `2.91e-15` (`y = 1`), `2.37e-14` (0.2), `1.87e-14` (0.1), `1.77e-14` (0.05), `1.675e-14` (0.02),
  `1.678e-14` (0.01), `1.61e-14` (0.005, truncated at 1000 terms): no decay toward the boundary.

## 6. What it joins, and what is left

- Joins Unterberger's Prop. 6.3 and Theorems 9.2, 9.5 to `RH.BilliardBound.heckeOp` and to `RH.BoostRotation` (the boost `R`
  has `RH.BoostRotation`'s rapidity; the tower in the other direction is its `heckePow`, `su2Char`, `boostChar`).
- Names the hypothesis of `RH.Glue.wave_adelic` as Unterberger's (weak) Theorem 8.4 on the wave, and shows the two are
  equivalent given decay toward the cusp. The door gives `λ_p² ≤ 4p`; `wave_adelic` takes `λ_p² < 4p`.
- Left: an independent bound on `U^iψ`, the Hecke tower at `p`. Theorem 8.4 claimed one for the whole Poincaré series `𝔅`, and
  that claim is withdrawn. Proved since (Tom: "Bound the Hecke tower at p for the wave?", `TowerBound.lean`): the tower is at
  most the vacuum's, `|a_k| ≤ 1 + p + ⋯ + p^k`, from `‖T_p‖ ≤ p + 1` on the table (`norm_Hop_le`, `wave_tower_le_vacuum`).
