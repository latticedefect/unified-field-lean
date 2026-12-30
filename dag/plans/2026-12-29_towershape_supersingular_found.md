# Supersingular curves over 𝔽_q, p ≥ 5: found-table and build plan (2026-12-29)

Piece of `dag/plans/2026-12-29_towershape_route.md` (step 3's counting inputs, step 4). `K = GaloisField p n`, `q = pⁿ`,
models `(A, B) ∈ K²` with `4A³ + 27B² ≠ 0`, `a(A, B) = (shortW A B).traceOfFrobenius` (FLT's `#K + 1 − #E(K)`).

## What the tree already gives, and what it changes in the route

The Fermat tree has the two facts the route was going to get by counting:

* **every supersingular `j` has `j^{p²} = j`**: `ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet` (over any algebraically
  closed field of characteristic `p`). So the supersingular `j` are in `𝔽_{p²}` with no counting and no Hasse polynomial
  dividing `X^{p²} − X`;
* **there are exactly `d_p = ⌊p/12⌋ + [p ≡ 2 (3)] + [p ≡ 3 (4)]` of them**: `ModularCurve.card_eq_of_ssJSet`.

So for `n` even the number `M_q` of supersingular `j` in `𝔽_q` is `d_p`, and for `n` odd every supersingular `j ∈ 𝔽_q`
is in `𝔽_p` and `M_q = M_p`. Step 3 still needs Kronecker–Hurwitz to make the ordinary upper bounds equalities, but no
longer to locate the supersingular `j`.

The supersingular traces come out for every `j` at once, with no twist cases and no Jacobi sums. FLT gives a power of
Frobenius that is an integer on the points over `𝔽̄_q`:
`WeierstrassCurve.exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero`, `σ^N = [c]`. FLT's Tate module gives
`tr σ = a` and `σ² − aσ + q = 0`. These make `α^N = β^N` for the roots of `X² − aX + q`, so `ζ = α/β` is a root of unity.
Then `ζ + ζ⁻¹ = (a² − 2q)/q` is a rational algebraic integer (Mathlib's `IsIntegral.exists_int_iff_exists_rat`, in
`NumberTheory/Niven.lean`), of absolute value at most `2`. Hence

  **`a² = (k + 2) q`, `k ∈ {−2, …, 2}`, i.e. `a² ∈ {0, q, 2q, 3q, 4q}`.**

For `q = p^{2m}` the values `2q` and `3q` are not squares, so `a² ∈ {0, q, 4q}` (step 4). For `q = p^{2m+1}`, `p ≥ 5`, only
`0` is a square, so `a = 0` (the `n` odd case of step 3, with no weight-2 argument).

## Hits (read), and how each is used

### (a) Hasse over 𝔽_q

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/FLT/Definitions/Def_WeierstrassCurve_HasseInvariant.lean:11` | `WeierstrassCurve.hasseInvariant q W` | `[x^{q−1}] (twoTorsionPolynomial W)^{(q−1)/2}`. For `shortW A B` the 2-torsion polynomial is `4(x³ + Ax + B)`, so this is `4^{(p−1)/2} H_p(A, B)` | the Hasse invariant used throughout |
| `Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean:72` | `WeierstrassCurve.traceOfFrobenius` | `(Nat.card F : ℤ) + 1 − W.card`, `W.card = Nat.card W.toAffine.Point` | `a(A, B)` |
| `Vendor/Whole/Dec14/FreyStitch/Deuring.lean:140` | `RH.FreyStitch.natCard_points` | `K` finite, `ringChar K ≠ 2`, `W` elliptic: `((Nat.card W.toAffine.Point : ℕ) : K) = 1 − W.hasseInvariant (Fintype.card K)` | `(a : K) = H_q(W)`, so `p ∣ a ↔ H_q(W) = 0` |
| `Vendor/Whole/Dec14/FreyStitch/Deuring.lean:170,193` | `noTorsion_of_hasse_eq_zero`, `ssJSetHasse_subset_ssJSet` | `H_{#K}(W) = 0 ⇒` no nonzero `K`-rational `p`-torsion; `ssJSetHasse #K K ⊆ ssJSet p K` | read; not used (rational torsion over a finite `K` is not supersingularity, see the remark below) |
| `Vendor/Whole/Dec23/DeuringBridge/HasseForms.lean:40` | `RH.OggShtuka.hasseInvariant_map` | `(W.map f).hasseInvariant q = f (W.hasseInvariant q)` | copied (8 lines). HasseForms' import cone has 3899 modules |
| `Vendor/Whole/Dec23/DeuringBridge/HasseForms.lean:54,113` | `hasseInvariant_pow_succ`, `hasseInvariant_pow` | for `W` over `ZMod p`: `H_{pⁿ} = H_pⁿ` (via `ZMod.expand_card`) | generalized to any `CommRing R` of characteristic `p`: `H_{p^{n+1}} = H_p · H_{pⁿ}^p`, by the same coefficient argument with Mathlib's `Polynomial.map_frobenius_expand` in place of `ZMod.expand_card` |
| `Vendor/Whole/Dec23/DeuringBridge/HasseForms.lean:163` | `hasse_eq_zero_iff_noTorsion` | over `ZMod p`: `H_p = 0 ↔` no `p`-torsion over every finite extension | read; replaced by the FLT statement over the algebraic closure (next row) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero.lean:9` | `WeierstrassCurve.forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero` | `K` algebraically closed, char `q ≠ 2`, `W` elliptic: `(∀ P, q • P = 0 → P = 0) ↔ W.hasseInvariant q = 0` | `H_p(W) = 0 ↔` no `p`-torsion over `𝔽̄_q` (cone 28) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_hasseInvariant_pow_mul_delta_pow_eq_of_j_eq.lean:10` | `WeierstrassCurve.hasseInvariant_pow_mul_delta_pow_eq_of_j_eq` | `F` separably closed, char `q`, `W.j = W'.j`: `H(W)^{12} Δ'^{q−1} = H(W')^{12} Δ^{q−1}` | `H_p = 0` depends only on `j` over `𝔽̄_q` (cone 7) |
| `Vendor/FLT/Theorems/Thm_ModularCurve_ssJSet_eq_ssJSetHasse.lean:10` | `ModularCurve.ssJSet_eq_ssJSetHasse` | `K` algebraically closed, char `q ≠ 2`: `ssJSet q K = ssJSetHasse q K` | `H_p(W) = 0 ↔ j(W) ∈ ssJSet` over `𝔽̄_q` (cone 35) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_hasseInvariant_variableChange.lean:8` | `hasseInvariant_variableChange` | `(v • W).hasseInvariant q = (u⁻¹)^{q−1} · W.hasseInvariant q` | read; alternative to the previous row with Mathlib's `exists_variableChange_of_j_eq` (`IsomOfJ.lean:333`) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_coeff_invariantDifferential_eq_hasseInvariant.lean:9` | `coeff_invariantDifferential_eq_hasseInvariant` | `ω.coeff (q − 1) = W.hasseInvariant q` for the formal invariant differential | read; not used |
| `Vendor/Whole/Dec29/DeuringCount/LatticeProof.lean:63`, `WeilES/DeuringSelberg.lean:63,76` | `eq_zero_of_dvd`, `sq_ne_four_mul_prime`, `trace_mem_hasseRange` | over `𝔽_p`: `t² < 4p`, `p ∣ t ⇒ t = 0` | for the assembly at `n = 1`: supersingular over `𝔽_p` ⇔ `t = 0`, so `M_p = H(4p)/2` from `deuringCount_proved` |

Remark. `ModularCurve.ssJSet p K` (`Def_ModularCurve_SupersingularModuli.lean:7`) quantifies over the curves with
`W.j = j` and the `K`-rational points only. For finite `K` it is larger than the supersingular set: an ordinary curve
can have no `K`-rational `p`-torsion in any twist. So supersingularity of `j ∈ 𝔽_q` is read in `AlgebraicClosure 𝔽_q`.

### (b) Supersingular `j`, the fibres of `j`, the count

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/FLT/Theorems/Thm_ModularCurve_card_eq_of_ssJSet.lean:10` | `ModularCurve.card_eq_of_ssJSet` | `K` algebraically closed, char `q ≥ 5`, `S` a Finset with `S = ssJSet q K`: `S.card = q/12 + [q%3=2] + [q%4=3]` | `M_q ≤ d_p`, and `= d_p` for `n` even (cone 86) |
| `Vendor/FLT/Theorems/Thm_ModularCurve_ssJSet_finite.lean:10` | `ModularCurve.ssJSet_finite` | `(ssJSet q K).Finite` | the Finset `S` |
| `Vendor/FLT/Theorems/Thm_ModularCurve_card_eq_of_ssJSetHasse.lean:8` | `card_eq_of_ssJSetHasse` | the same count for `ssJSetHasse` | read; equivalent |
| `Vendor/FLT/Theorems/Thm_ModularCurve_zero_mem_ssJSet_iff.lean:10`, `…ofNat1728_mem_ssJSet_iff.lean:10` | `zero_mem_ssJSet_iff`, `ofNat1728_mem_ssJSet_iff` | `0 ∈ ssJSet ↔ q % 3 = 2`; `1728 ∈ ssJSet ↔ q % 4 = 3` | the special `j`: `0 ∈ ssJ ↔ p ≡ 2 (3)`, `1728 ∈ ssJ ↔ p ≡ 3 (4)` |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_hasseInvariant_jFamily.lean:13` | `WeierstrassCurve.hasseInvariant_jFamily` | `q ≥ 5`, `12m + 4e₄ + 6e₆ = q − 1`: Hasse invariant of `⟨1, 0, 0, −36t, −t⟩` over `k[t]` is `(1 + 1728t)^{2m+e₄+e₆} · Π_{a ∈ ss ∖ {0,1728}} (1 + (1728 − a)t)` | read; not used. The family has `c₄ = 1 + 1728t`, `Δ = t(1 + 1728t)²`, `j = 1728 + 1/t`; the factor `(1 + 1728t)` is where the family degenerates, not `j = 0` |
| `…natDegree_hasseInvariant_jFamily.lean:10` | `natDegree_hasseInvariant_jFamily` | `natDegree = (q − 1)/4`, constant coefficient `1` | read; not used |
| `…rootMultiplicity_hasseInvariant_jFamily_eq_one.lean:13` | `rootMultiplicity_…_eq_one` | each `a ∈ ss ∖ {0,1728}` gives a simple root `t = (a − 1728)⁻¹` | read; not used |
| `…mem_ssJSet_of_eval_hasseInvariant_jFamily_eq_zero.lean:13`, `…eval_…_of_mem_ssJSet.lean:13` | the two directions | root `t₀` with `1 + 1728t₀ ≠ 0` ⇔ `1728 + t₀⁻¹ ∈ ssJSet`, for `a ≠ 1728` | read; not used |
| `Vendor/FLT/Theorems/Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces.lean:15`, `Def_ModularCurve_EichlerMass.lean:8,11`, `…ssCountFormula_eq_genus.lean:10` | Eichler's count | `#ssPlaces q N k = ssCountFormula N q = g(Nq) − 2g(N) + 1` | read; at level 1 it is `d_p`; `card_eq_of_ssJSet` is the direct form |
| `Vendor/FLT/Theorems/Thm_Polynomial_card_roots_toFinset_deuringPolynomial_map.lean:7`, `…ssJSetHasse_eq_image_legendreJ.lean:9` | Deuring's polynomial in `λ` | `(q − 1)/2` distinct roots; `ssJSetHasse = legendreJ '' roots` | read; not used |
| `Vendor/Whole/Dec29/WeilFamily/JLine.lean:139` | `RH.WeilFamily.sum_generic` | `(λ, c) ↦ (λ²c, λ³c)` is a bijection `F^× × {c ≠ 0, 4c + 27 ≠ 0} → {ab ≠ 0, Δ ≠ 0}`, inverse `(a, b) ↦ (b/a, a³/b²)`, as a sum identity | the same bijection gives the fibre count `q − 1` at generic `j`. Copied: JLine's cone has 1835 modules |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/TowerCancellation.lean:156,161` | `RH.TowerCancellation.shortW`, `towerSum` | `⟨0, 0, 0, A, B⟩`; `towerSum` over `GaloisField p n` with `Fintype.ofFinite`, `Classical.decEq` | the models (cone 338) |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/RankinPower.lean:287` | `RH.RankinPower.isElliptic_shortW` | `2 ≠ 0`, `4A³ + 27B² ≠ 0 ⇒ (shortW A B).IsElliptic` | copied (5 lines; cone 1694) |
| Mathlib `AlgebraicGeometry/EllipticCurve/Weierstrass.lean:385,448,470` | `WeierstrassCurve.j`, `(W.map f).IsElliptic`, `map_j` | `j = Δ'⁻¹ c₄³`; base change is elliptic; `(W.map f).j = f W.j` | `j(shortW A B) = 6912A³/(4A³ + 27B²)`; transport of `j` |
| Mathlib `…/EllipticCurve/ModelsWithJ.lean:134,182` | `WeierstrassCurve.ofJ`, `ofJ_j` | a curve with any given `j` | the witness in `mem_ssJ_map_iff` |

### (c) Supersingular `j` lie in 𝔽_{p²}

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/FLT/Theorems/Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet.lean:9` | `ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet` | `K` algebraically closed, char `q`, `a ∈ ssJSet q K ⇒ a^{q²} = a` | `j^{p²} = j` for `j ∈ ssJ`, through `algebraMap K K̄` (cone 22) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_j_pow_q_sq_eq_j_of_forall_q_zsmul_eq_zero.lean:8` | `j_pow_q_sq_eq_j_of_forall_q_zsmul_eq_zero` | the same for one curve with no `q`-torsion | the input of the previous row |
| `Vendor/Whole/Dec12/VonKoch/FFFrobenius.lean:87` | `RH.FFFrobenius.pow_eq_self_iff_mem_range` | `ι : GaloisField p m →ₐ[ZMod p] K`: `z^{p^m} = z ↔ z ∈ range ι` | `z^{#F} = z ⇒ z ∈ F` in `F̄`; generalized to any finite `F` (same 25 lines), or used as is for `F = GaloisField p n` (cone 1) |
| `Vendor/Whole/Dec12/VonKoch/FFFrobenius.lean:75` | `nonempty_galoisField_algHom` | `GaloisField p m ↪ K` when `m ∣ M` | read; optional |
| `Vendor/FLT/Theorems/Thm_ModularCurve_mem_ssJSet_map_of_isAlgClosed.lean:18` | `mem_ssJSet_map_of_isAlgClosed` | `θ : k₀ →+* k` between algebraically closed fields keeps `ssJSet` | read; not needed (transport between `𝔽_p` and `𝔽_q` goes through `hasseInvariant_map`) |
| `…mem_ssJSet_algebraMap_of_pow_eq_of_ne_two.lean:14`, `…_of_ne_zero_of_ne_1728.lean:18` | `mem_ssJSet_algebraMap_of_pow_eq_…` | needs every `x ∈ K` with some `x^{q^n} = x` in `k`, so `k` is essentially `𝔽̄_q` | read; not usable for finite `k` |
| `…pow_mem_ssJSet_iff.lean:7` | `pow_mem_ssJSet_iff` | `a^q ∈ ssJSet ↔ a ∈ ssJSet` (perfect `K`) | read; not needed |
| `Vendor/Whole/Dec23/FltInputs/DeuringDescent.lean:259,227,392` | `exists_frobenius_model`, `map_frobenius_eq_smul`, `deuringFrobenius` | a supersingular `j` over `𝔽̄_p` has a model over a finite `K` with Frobenius a scalar; Deuring's criterion with no hypothesis | read; uses the same FLT `exists_iterate_frobenius_eq_smul…` as (d) below |
| `Vendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean:142,200,520` | `exists_rational_iso_of_j_eq`, `frob_supersingular`, `frob_iso_sq` | equal `j` gives a rational isomorphism; after any `μ : X^{(p)} ≅ X`, `(μ ∘ Frob)² = −p` at `p ≥ 5` | read; Deuring's `j^p = j` criterion, route (ii) of (d); not needed |
| `Vendor/Whole/Dec23/DeuringBridge/DeuringEnd.lean`, `PizerRamified.lean` | `deuringEnd_every_prime`, `deuringFrobenius_every_prime` | `End` of a supersingular curve is a maximal order; Frobenius criterion at every prime | read; not needed |
| `Vendor/FLT/Theorems/Thm_ModularCurve_PlaceSpecialization_frobOnPlacesGeomLevel_frobOnPlacesGeomLevel_eq_self_of_mem_ssPlaces.lean:21` | `frobOnPlacesGeomLevel ∘ frobOnPlacesGeomLevel = id` on `ssPlaces` | the place-level form of `j^{p²} = j` | read; not needed |

### (d), (e) Supersingular traces

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero.lean:13` | `WeierstrassCurve.exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero` | `F` finite, char `p`, `k ⊇ F` algebraically closed and algebraic, `σ x = x^{#F}`, no `p`-torsion in `(W⁄k).Point`: `∃ N > 0, ∃ c : ℤ, ∀ P, (Point.map σ)^[N] P = c • P` | `σ^N = [c]` (cone 9) |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.lean:16` | `trace_frobenius_tateModule_eq_card_add_one_sub` | over every finite `F`: `tr(rep σ | T_ℓ) = #F + 1 − #W(F)` | `tr T = a` (cone 142) |
| `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.lean:33,53,25` | `TraceFrobeniusTateModuleAux.rep_sq_sub_smul_add_eq_zero`, `.frobCharEqOnPoints`, `.intCast_padicInt_smul_apply` | `T² − aT + q = 0` on `T_ℓ` from `FrobCharEqOnPoints`; that relation for the `#F`-Frobenius; `((c : ℤ_ℓ) • x) n = c • x n` | `T² = aT − q`; `T^N = c • 1` |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_det_frobenius_tateModule_eq_card.lean:16` | `det_frobenius_tateModule_eq_card` | `det(rep σ) = #F` | read; not needed (`c² = q^N` follows from the traces of `T^N` and `T^{2N}`) |
| `Vendor/FLT/Definitions/Def_EllipticCurve_TateModule.lean:174,622,626,630` | `TateModule.rep`, `free`, `finite`, `finrank_eq_two` | `rep g x n = g • x n` (monoid hom); free of rank 2 given `#W[ℓⁿ] = ℓ^{2n}` | traces of powers; `tr(c • 1) = 2c` |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_card_torsion_of_isAlgClosed.lean:9` | `card_torsion_of_isAlgClosed` | `#(W⁄K)[n] = n²` for `(n : K) ≠ 0` | the hypothesis of `finrank_eq_two` |
| `Definitions/Def_FLTPrelim_GaloisRep.lean:69` | `Point.algEquiv_smul_def` | `σ • P = Point.map σ.toAlgHom P` (`rfl`) | `(σ^N) • P = (Point.map σ)^[N] P` |
| `Vendor/Whole/Dec25/CurveZeta/PointCounts.lean:46,52,64,146` | `RH.CurveZeta.powerSum`, `powerSum_eq`, `exists_roots`, `count_eq` | `s₀ = 2, s₁ = a, s_{m+2} = a s_{m+1} − q s_m`; `= αᵐ + βᵐ`; the roots in `ℂ`; the `key` induction `tr(Tᵐ) = sₘ` over `ZMod p` | used by name; the `key` induction is restated for a general finite `F` |
| Mathlib `NumberTheory/Niven.lean:34` | `IsIntegral.exists_int_iff_exists_rat` | `x` integral over `ℤ` in a char-0 division ring: `(∃ q : ℚ, x = q) ↔ ∃ k : ℤ, x = k` | `ζ + ζ⁻¹ ∈ ℤ` |
| Mathlib `RingTheory/IntegralClosure/IsIntegral/Basic.lean:127` | `IsIntegral.of_pow` | `0 < n`, `xⁿ` integral `⇒ x` integral | `ζ^N = 1 ⇒ ζ` integral |
| Mathlib `Algebra/Polynomial/Expand.lean:264` | `Polynomial.map_frobenius_expand` | `map (frobenius R p) (expand R p f) = f ^ p` | the Hasse product formula in (a) |
| `Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:93,113,130` | `RH.FreyStitch.spin_circle`, `hasse_bound`, `card_tower` | any finite `k`: `α` with `‖α‖ = √q`, `α + ᾱ = a`, `#W(𝔽_{q^m}) = q^m + 1 − (α^m + ᾱ^m)`; `a² ≤ 4q` | route (i) input; `hasse_bound` not needed in route (iii) |
| `Vendor/Whole/Dec29/WeilFamily/TowerOrbits.lean:67` | `RH.WeilFamily.traceOfFrobenius_map_of_card` | `σ : F →+* K`, `#K = #F^m`: `(W.map σ).traceOfFrobenius = powSum a_W #F m` | route (i) input: the trace over `𝔽_q` of a model over `𝔽_{p²}`. Not in `Vendor.lean` (its file imports the AxiomWeil port); copy the 30-line proof if route (i) is ever wanted |
| `Vendor/Whole/Dec29/WeilFamily/JLine.lean:73,84,101,255,268` | `traceOfFrobenius_shortW`, `_scale`, `_twist`, `trace_jZero`, `trace_j1728` | `a = −Σ χ(x³ + ax + b)`; `(u⁴a, u⁶b)` keeps `a`; `(u²a, u³b)` multiplies it by `χ(u)`; `q ≡ 2 (3) ⇒ a(0, b) = 0`; `q ≡ 3 (4) ⇒ a(a, 0) = 0` | route (i) inputs; read, not used |
| `Vendor/Whole/Dec22/HartnollAdelic/FluxCornerSupersingular.lean:192`, `SchwarzschildSupersingular.lean:124`, `Dec25/GaussianFrobenius/GaussianFrobenius.lean:173` | `flux_trace_eq_zero`, `schwarzschild_trace_eq_zero`, `trace_eq_zero_of_mod_four` | `j = 0` at `p ≡ 2 (3)`, `j = 1728` at `p ≡ 3 (4)`, trace `0` over `𝔽_p` / `𝔽_q` with `q ≡ 3 (4)` | read; special cases of (e) |
| Mathlib `NumberTheory/JacobiSum/Basic.lean:203` | `jacobiSum_mul_jacobiSum_inv` | `J(χ, φ) J(χ⁻¹, φ⁻¹) = q` | route (i) at `j = 0, 1728`; not used |
| `Vendor/Whole/Dec29/WeilES/EisensteinWeights.lean:38,41`, `Dec18/TurokCmHartnollMp/LefschetzTau.lean:33` | `symTrace_two`, `symTrace_four`, `RH.LefschetzTau.symTrace` | `h₂ = t² − q`, `h₄ = t⁴ − 3qt² + q²`; the recursion of `h_k` | `h₁₀ = 2q⁴h₂ + q³h₄` on `t² ∈ {0, q, 4q}` (checked: `−q⁵`, `−q⁵`, `11q⁵` on both sides) |

### Patterns that found nothing (Vendor, Theorems, Definitions, Mathlib)

| looked for | patterns |
|---|---|
| supersingular trace values over `𝔽_q` (`a² ∈ {0, q, 4q}`, Waterhouse) | `Waterhouse`, `traceOfFrobenius \^ 2 = `, `supersingular.*trace`, `trace.*supersingular` (hits are `a = 0` over `𝔽_p` or at fixed `j` only) |
| `H_{pⁿ} = 0 ↔ H_p = 0` over a field that is not `𝔽_p` | `hasseInvariant \(.*\^ ?\(n` (only HasseForms, over `ZMod p`) |
| number of models with a given `j`, `j` of `shortW` | `shortW_j`, `j_shortW`, `card.*fib.*j`, `orbitEquiv` (named in JLine's docstring, not a declaration), `modelsWithJ` |
| a counted set of supersingular `j` over a finite field | `IsSSJ`, `ssJ_card`, `card_ssJ` |
| `z^{#F} = z ⇒ z ∈ F` inside an extension, for general `F` | `pow_card.*range`, `range.*pow_card`, Lean Finder query; only FFFrobenius (for `GaloisField p m`) |
| traces of powers of Frobenius on `T_ℓ` over a general finite field | `trace_rep_pow`, `rep_frobN` (CurveZeta, over `ZMod p` only); `Dec28/FrobeniusCount/TateTrace.lean` is over `ZMod p` |
| twists of order 3, 4, 6, Jacobi sums with `p` inert | `sextic` (no elliptic-curve hits), `quartic twist`, `jacobiSum` (one use, `Dec25/CongruentNumbers/TernaryFF.lean`, not elliptic) |

## Build plan: `Vendor/Whole/Dec29/SupersingularQ/`, namespace `RH.SupersingularQ`

Route for (d): **(iii)**, a power of Frobenius is an integer (FLT), the Tate-module trace (FLT), integrality of
`ζ + ζ⁻¹` (Mathlib). Why: one argument for every `j` and every `n`, and it gives (e) at no extra cost. Its inputs are
already in the record and light (cone of about 150 FLT modules). Route (i) needs the
base-change trace (`traceOfFrobenius_map_of_card`, in a file outside `Vendor.lean`), an
`𝔽_{p²}`-model of each `j ≠ 0, 1728`, and, for `j = 0, 1728`, sextic and quartic twists and Jacobi sums in `ℤ[ζ₃]`,
`ℤ[i]` with `p` inert. The tree has none of the last part. Route (ii) (`[p] = ε ∘ Frob²` composed to `Frob_q = u ∘ [p^{n/2}]`)
needs `Aut(E)` and the trace of `u` on `T_ℓ`. Route (iii) replaces both with `σ^N = [c]`.

Every file: `set_option autoImplicit false`, `noncomputable section`. Fields carrying FLT's Tate module are in `Type`
(FLT's `{k : Type}`). For `AlgebraicClosure F`, `open scoped Classical` (decidable equality) and
`haveI : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p`.

### 1. `Hasse.lean`: (a)

Imports: `Vendor.Whole.Dec14.FreyStitch.Deuring`, `Vendor.FLT.Definitions.Def_FLTPrelim_Modularity`,
`Vendor.FLT.Theorems.Thm_WeierstrassCurve_forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero`,
`Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse`,
`Vendor.FLT.Theorems.Thm_WeierstrassCurve_hasseInvariant_pow_mul_delta_pow_eq_of_j_eq` (local cone 47).

```lean
theorem hasseInvariant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (W : WeierstrassCurve R) (q : ℕ) :
    (W.map f).hasseInvariant q = f (W.hasseInvariant q)
-- copy of RH.OggShtuka.hasseInvariant_map

theorem hasseInvariant_pow_succ {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve R) (n : ℕ) :
    W.hasseInvariant (p ^ (n + 1)) = W.hasseInvariant p * W.hasseInvariant (p ^ n) ^ p
-- f^{(p^{n+1}−1)/2} = g · h^p, g = f^{(p−1)/2}, h = f^{(pⁿ−1)/2}; h^p = map (frobenius R p) (expand R p h)
-- (Polynomial.map_frobenius_expand, ExpChar from CharP); coefficient at p^{n+1} − 1 sees only g's coefficient at p − 1
-- (deg g ≤ 3(p−1)/2 < 2p − 1), as in RH.OggShtuka.hasseInvariant_pow_succ; coeff of map frobenius = (·)^p

theorem hasseInvariant_pow_eq_zero_iff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve K) {n : ℕ} (hn : 1 ≤ n) :
    W.hasseInvariant (p ^ n) = 0 ↔ W.hasseInvariant p = 0

theorem intCast_traceOfFrobenius {K : Type*} [Field K] [Fintype K] (hK : ringChar K ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ((W.traceOfFrobenius : ℤ) : K) = W.hasseInvariant (Fintype.card K)
-- RH.FreyStitch.natCard_points, (Nat.card K : K) = 0

theorem dvd_traceOfFrobenius_iff {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (p : ℤ) ∣ W.traceOfFrobenius ↔ W.hasseInvariant p = 0
-- CharP.intCast_eq_zero_iff, FiniteField.card K p (#K = p^n, n ≥ 1), hasseInvariant_pow_eq_zero_iff

theorem hasse_eq_zero_iff_of_j_eq {L : Type*} [Field L] [IsSepClosed L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (W W' : WeierstrassCurve L) [W.IsElliptic] [W'.IsElliptic] (h : W.j = W'.j) :
    W.hasseInvariant p = 0 ↔ W'.hasseInvariant p = 0
-- WeierstrassCurve.hasseInvariant_pow_mul_delta_pow_eq_of_j_eq, Δ ≠ 0

theorem hasse_eq_zero_iff_noTorsion {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    W.hasseInvariant p = 0 ↔
      ∀ P : (W.baseChange (AlgebraicClosure K)).toAffine.Point, p • P = 0 → P = 0
-- hasseInvariant_map, algebraMap injective, WeierstrassCurve.forall_nsmul_eq_zero_iff_hasseInvariant_eq_zero

theorem hasse_eq_zero_iff_mem_ssJSet {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    W.hasseInvariant p = 0 ↔
      algebraMap K (AlgebraicClosure K) W.j ∈ ModularCurve.ssJSet p (AlgebraicClosure K)
-- ModularCurve.ssJSet_eq_ssJSetHasse; (→) hasse_eq_zero_iff_of_j_eq against W.baseChange K̄ (map_j);
-- (←) the definition of ssJSetHasse at W.baseChange K̄
```

### 2. `SsJ.lean`: (b) the count, (c) the location

Imports: `SupersingularQ.Hasse`, `Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet`,
`…Thm_ModularCurve_card_eq_of_ssJSet`, `…Thm_ModularCurve_ssJSet_finite`, `…Thm_ModularCurve_zero_mem_ssJSet_iff`,
`…Thm_ModularCurve_ofNat1728_mem_ssJSet_iff` (with file 1: local cone about 140).

```lean
variable {F : Type} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The supersingular `j` in `F`, read in `F̄`. -/
def ssJ : Finset F :=
  Finset.univ.filter fun j => algebraMap F (AlgebraicClosure F) j ∈ ModularCurve.ssJSet p (AlgebraicClosure F)

/-- `d_p`, FLT's count. -/
def ssCount (p : ℕ) : ℕ := p / 12 + (if p % 3 = 2 then 1 else 0) + (if p % 4 = 3 then 1 else 0)

theorem mem_ssJ_iff_hasse (hp2 : p ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    W.j ∈ ssJ (F := F) p ↔ W.hasseInvariant p = 0                     -- hasse_eq_zero_iff_mem_ssJSet

theorem pow_p_sq_of_mem_ssJ {j : F} (hj : j ∈ ssJ (F := F) p) : j ^ (p ^ 2) = j
-- ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet, algebraMap injective

theorem mem_ssJ_map_iff (hp2 : p ≠ 2) {L : Type} [Field L] [Fintype L] [CharP L p] (e : F →+* L) (j : F) :
    e j ∈ ssJ (F := L) p ↔ j ∈ ssJ (F := F) p
-- W = WeierstrassCurve.ofJ j; (W.map e).j = e j (map_j); hasseInvariant_map; e injective

theorem mem_range_of_pow_card_eq {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {z : L}
    (hz : z ^ Fintype.card F = z) : z ∈ Set.range (algebraMap F L)
-- RH.FFFrobenius.pow_eq_self_iff_mem_range's argument: X^{#F} − X has ≤ #F roots in L, the image of F gives #F

theorem card_ssJ_le (hp5 : 5 ≤ p) : (ssJ (F := F) p).card ≤ ssCount p
-- image under algebraMap ⊆ (ModularCurve.ssJSet_finite p F̄).toFinset; ModularCurve.card_eq_of_ssJSet

theorem card_ssJ_of_even (hp5 : 5 ≤ p) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Even n) (hn0 : n ≠ 0) :
    (ssJ (F := F) p).card = ssCount p
-- every s ∈ ssJSet p F̄ has s^{p²} = s, so s^{pⁿ} = s, so s ∈ range (mem_range_of_pow_card_eq): the image is all of it

theorem mem_range_of_mem_ssJ_of_odd {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Odd n) {j : F}
    (hj : j ∈ ssJ (F := F) p) : j ∈ Set.range (ZMod.castHom (dvd_refl p) F)
-- j^{p²} = j and j^{pⁿ} = j, n = 2m + 1, give j^p = j; mem_range_of_pow_card_eq with F := ZMod p

theorem card_ssJ_of_odd (hp5 : 5 ≤ p) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Odd n) :
    (ssJ (F := F) p).card = (ssJ (F := ZMod p) p).card
-- ZMod.castHom is a bijection ssJ (ZMod p) → ssJ F: mem_ssJ_map_iff, mem_range_of_mem_ssJ_of_odd

theorem zero_mem_ssJ_iff (hp5 : 5 ≤ p) : (0 : F) ∈ ssJ (F := F) p ↔ p % 3 = 2          -- zero_mem_ssJSet_iff
theorem ofNat1728_mem_ssJ_iff (hp5 : 5 ≤ p) : (1728 : F) ∈ ssJ (F := F) p ↔ p % 4 = 3  -- ofNat1728_mem_ssJSet_iff
```

### 3. `Models.lean`: (b) the fibres of `j` on the models

Imports: `SupersingularQ.SsJ`, `Vendor.Whole.Dec18.TurokCmHartnollMp.TowerCancellation` (`shortW`; cone 338).

```lean
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def jAB (A B : F) : F := 6912 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2)
def models (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0

theorem isElliptic_shortW (h2 : (2 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortW A B).IsElliptic                                      -- copy of RH.RankinPower.isElliptic_shortW

theorem j_shortW (h2 : (2 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    @WeierstrassCurve.j F _ (shortW A B) (isElliptic_shortW h2 h) = jAB A B
-- c₄ = −48A, Δ = −16(4A³ + 27B²)

theorem card_fibre_jAB (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j₀ : F) :
    ((models F).filter fun ab => jAB ab.1 ab.2 = j₀).card = Fintype.card F - 1
-- j₀ = 0: A = 0, B ≠ 0.  j₀ = 1728: 6912 = 4·1728, so jAB = 1728 ↔ 1728·27·B² = 0 ↔ B = 0; A ≠ 0.
-- otherwise: A, B ≠ 0 and A³/B² = c := 27 j₀ / (4 (1728 − j₀)); Fˣ ≃ fibre, λ ↦ (λ²c, λ³c), inverse (A, B) ↦ B/A
-- (the bijection of RH.WeilFamily.sum_generic)

theorem dvd_trace_shortW_iff {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) {A B : F}
    (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (p : ℤ) ∣ (shortW A B).traceOfFrobenius ↔ jAB A B ∈ ssJ (F := F) p
-- dvd_traceOfFrobenius_iff, mem_ssJ_iff_hasse, j_shortW

theorem card_ssModels {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) :
    ((models F).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius).card =
      (Fintype.card F - 1) * (ssJ (F := F) p).card
-- Finset.card_eq_sum_card_fiberwise over ab ↦ jAB ab.1 ab.2 into ssJ, card_fibre_jAB

-- optional, the brief's normalization:
theorem hasseInvariant_shortW {p : ℕ} (A B : F) :
    (shortW A B).hasseInvariant p = 4 ^ ((p - 1) / 2) * ((X ^ 3 + C A * X + C B) ^ ((p - 1) / 2)).coeff (p - 1)
```

### 4. `Traces.lean`: (d), (e)

Imports: `SupersingularQ.Hasse`, `Vendor.Whole.Dec25.CurveZeta.PointCounts` (brings the FLT trace theorem, the Sol
lemmas, `card_torsion_of_isAlgClosed`), `Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero`
(local cone 145). Mathlib's `NumberTheory.Niven` comes with `import Mathlib`.

```lean
variable {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
-- σF := FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F);  T := TateModule.rep ℓ (W⁄F̄).Point _ σF

theorem trace_rep_pow (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) (m : ℕ) :
    LinearMap.trace ℤ_[ℓ] _
        ((TateModule.rep ℓ (W⁄AlgebraicClosure F).Point (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σF) ^ m) =
      ((RH.CurveZeta.powerSum W.traceOfFrobenius (Fintype.card F) m : ℤ) : ℤ_[ℓ])
-- the `key` induction of RH.CurveZeta.count_eq with F in place of ZMod p: rep_sq_sub_smul_add_eq_zero +
-- frobCharEqOnPoints, trace_frobenius_tateModule_eq_card_add_one_sub, TateModule.finrank_eq_two

theorem rep_pow_eq_smul_one (W : WeierstrassCurve F) (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} {c : ℤ}
    (hN : ∀ P : (W⁄AlgebraicClosure F).Point, (Point.map (W' := W) σF.toAlgHom)^[N] P = c • P) :
    (TateModule.rep ℓ (W⁄AlgebraicClosure F).Point _ σF) ^ N = (c : ℤ_[ℓ]) • 1
-- map_pow, algEquiv_smul_def / mul_smul, TateModule.rep_apply, intCast_padicInt_smul_apply

theorem exists_powerSum_eq (W : WeierstrassCurve F) [W.IsElliptic]
    (hss : ∀ P : (W⁄AlgebraicClosure F).Point, p • P = 0 → P = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ℤ,
      RH.CurveZeta.powerSum W.traceOfFrobenius (Fintype.card F) N = 2 * c ∧
      RH.CurveZeta.powerSum W.traceOfFrobenius (Fintype.card F) (2 * N) = 2 * c ^ 2
-- exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero, rep_pow_eq_smul_one, trace_rep_pow at N and 2N,
-- tr((c • 1)^k) = 2c^k, Int.cast_injective into ℤ_[ℓ]; ℓ a prime > p (Nat.exists_infinite_primes)

theorem pow_eq_pow_of_powerSum {a q c : ℤ} {N : ℕ} (h1 : RH.CurveZeta.powerSum a q N = 2 * c)
    (h2 : RH.CurveZeta.powerSum a q (2 * N) = 2 * c ^ 2) {α β : ℂ} (hs : α + β = a) (hm : α * β = q) :
    α ^ N = β ^ N
-- powerSum_eq: (α^N + β^N)² = α^{2N} + β^{2N} + 2q^N gives c² = q^N, then (α^N − β^N)² = 4c² − 4q^N = 0

theorem sq_eq_of_pow_eq_pow {a q : ℤ} (hq : q ≠ 0) {α β : ℂ} (hs : α + β = a) (hm : α * β = q) {N : ℕ}
    (hN : 0 < N) (h : α ^ N = β ^ N) : ∃ k : ℤ, |k| ≤ 2 ∧ a ^ 2 = (k + 2) * q
-- ζ = α/β, ζ^N = 1; IsIntegral.of_pow; ζ⁻¹ = ζ^{N−1}; x = ζ + ζ⁻¹ = (a² − 2q)/q;
-- IsIntegral.exists_int_iff_exists_rat; ‖ζ‖ = 1 (pow_eq_one_iff_of_nonneg) so |k| ≤ 2

theorem trace_sq_of_noTorsion (W : WeierstrassCurve F) [W.IsElliptic]
    (hss : ∀ P : (W⁄AlgebraicClosure F).Point, p • P = 0 → P = 0) :
    ∃ k : ℤ, |k| ≤ 2 ∧ W.traceOfFrobenius ^ 2 = (k + 2) * Fintype.card F

theorem trace_sq_of_dvd (hp2 : p ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h : (p : ℤ) ∣ W.traceOfFrobenius) :
    ∃ k : ℤ, |k| ≤ 2 ∧ W.traceOfFrobenius ^ 2 = (k + 2) * Fintype.card F
-- dvd_traceOfFrobenius_iff, hasse_eq_zero_iff_noTorsion

theorem trace_sq_of_even (hp5 : 5 ≤ p) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Even n)
    (W : WeierstrassCurve F) [W.IsElliptic] (h : (p : ℤ) ∣ W.traceOfFrobenius) :
    W.traceOfFrobenius ^ 2 = 0 ∨ W.traceOfFrobenius ^ 2 = (p : ℤ) ^ n ∨ W.traceOfFrobenius ^ 2 = 4 * (p : ℤ) ^ n
-- a² = 2b², b = p^{n/2} odd: impossible (a even, then b even); a² = 3b², 3 ∤ b: impossible

theorem trace_eq_zero_of_odd (hp5 : 5 ≤ p) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Odd n)
    (W : WeierstrassCurve F) [W.IsElliptic] (h : (p : ℤ) ∣ W.traceOfFrobenius) : W.traceOfFrobenius = 0
-- a² = u pⁿ, u ∈ {1, 2, 3, 4}: padicValNat p of the left side is even, of the right side n (p ∤ u), odd
```

### 5. `Tower.lean`: the inputs of the assembly, on `GaloisField p n`

Imports: `SupersingularQ.Models`, `SupersingularQ.Traces`. Instances as in `towerSum` (`Fintype.ofFinite`,
`Classical.decEq`). The statements hold for any instances, so the `card` lemmas transfer by `convert`.

```lean
variable (p n : ℕ) [Fact p.Prime]

theorem card_ssModels_even (hp5 : 5 ≤ p) (hn : Even n) (hn0 : n ≠ 0) :
    ((models (GaloisField p n)).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius).card =
      (p ^ n - 1) * ssCount p
theorem card_ssModels_odd (hp5 : 5 ≤ p) (hn : Odd n) :
    ((models (GaloisField p n)).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius).card =
      (p ^ n - 1) * (ssJ (F := ZMod p) p).card
theorem trace_sq_shortW_of_even (hp5 : 5 ≤ p) (hn : Even n) {A B : GaloisField p n} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hd : (p : ℤ) ∣ (shortW A B).traceOfFrobenius) :
    (shortW A B).traceOfFrobenius ^ 2 = 0 ∨ (shortW A B).traceOfFrobenius ^ 2 = (p : ℤ) ^ n ∨
      (shortW A B).traceOfFrobenius ^ 2 = 4 * (p : ℤ) ^ n
theorem trace_shortW_of_odd (hp5 : 5 ≤ p) (hn : Odd n) {A B : GaloisField p n} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hd : (p : ℤ) ∣ (shortW A B).traceOfFrobenius) : (shortW A B).traceOfFrobenius = 0
theorem symTrace_ten_of_supersingular (t q : ℤ) (ht : t ^ 2 = 0 ∨ t ^ 2 = q ∨ t ^ 2 = 4 * q) :
    RH.LefschetzTau.symTrace 10 t q =
      2 * q ^ 4 * RH.LefschetzTau.symTrace 2 t q + q ^ 3 * RH.LefschetzTau.symTrace 4 t q
```

For the assembly at `n` odd: `(ssJ (F := ZMod p) p).card = H(4p)/2`. Over `𝔽_p` a model has `p ∣ t ↔ t = 0`
(`hasse_bound`, `sq_ne_four_mul_prime`, `eq_zero_of_dvd`). Then `card_ssModels` at `F = ZMod p` and `DeuringCount p` at
`t = 0` (`deuringCount_proved`, `card_modelsWithTrace`) give `(p − 1)·M_p = (p − 1)/2 · H(4p)`.

Then `Axioms/SupersingularQ.lean` (`#print axioms` for every theorem, as in `Dec29/HurwitzP2/Axioms/`), and the
imports added to `Vendor.lean` by hand (not `mk_roots.sh`), `git diff Vendor.lean` checked.

Order and size: `Hasse` (about 150 lines), `SsJ` (about 150), `Traces` (about 250; the Tate-module part is the
`count_eq` proof restated), `Models` (about 200; the fibre count is the longest part), `Tower` (about 80). `Hasse` and
`Traces` are independent of `Models`.

## Risks

* **FLT global instances.** The FLT definitions in these cones add `WeierstrassCurve.instIsEllipticBaseChange`
  (`Def_WeierstrassCurve_EDSEngine.lean:39`), `Univ.*` instances, `Point.instFinite`, the Galois action
  `instDistribMulActionAlgEquiv`, and `Def_Compat_Mathlib430`'s `instance : Group (AddAut A)`, which duplicates Mathlib's.
  The FLT files themselves erase the first group. `IsElliptic` and `Finite` are Prop-valued, so they cannot cause
  diamonds. If instance search slows, copy the `attribute [-instance] …` line of
  `Vendor/Whole/Dec29/DeuringCount/FixedLift.lean:30`. Keep `AddAut` out of the statements.
* **Heavy cones not to import.** `HasseForms` (3899 local modules), `RankinPower` (1694), `JLine` (1835),
  `TowerOrbits` (1912, imports the AxiomWeil port, not in `Vendor.lean`), `DeuringFrobenius`/`DeuringEnd`/`PizerRamified`
  (1660–2670), `DeuringCount.DeuringClosed` (11983). The lemmas taken from them are copied (each under 30 lines). The
  five new files together load 570 local modules plus Mathlib, all built (oleans of Dec 13–29 present). FLT theorem
  files import all of `Mathlib`, so Mathlib is loaded whole whatever we do.
* **`ssJSet` over a finite field is not supersingularity** (remark under (a)). Every count goes through
  `AlgebraicClosure F`.
* **Decidable equality on `AlgebraicClosure F`.** `ssJSet` and the point group depend on the instance. FLT's theorems take
  it as an argument, so any instance works. Use one (`open scoped Classical`) throughout a file.
* **Universe.** FLT's Tate-module theorems take `{k : Type}`. State with `F : Type` (`GaloisField p n`, `ZMod p` are in
  `Type`).
* **`Nat.card` / `Fintype.card`.** `traceOfFrobenius` uses `Nat.card F`, `natCard_points` uses `Fintype.card K`;
  `Nat.card_eq_fintype_card` bridges them.
* **No Lean was run in this phase.** Every name above was read in source. Signatures were checked against the source
  text, not elaborated.
