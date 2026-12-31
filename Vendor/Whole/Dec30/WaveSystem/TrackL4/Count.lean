import Vendor.Whole.Dec30.WaveSystem.TrackL2.Statement
import Vendor.Whole.Dec30.WaveSystem.TrackL3.Bessel
import Vendor.Whole.Dec30.WaveSystem.TrackJ1.CuspInvariant

/-!
# Wave system, track L4 (L6d): Selberg's even count

Wave plan `dag/plans/2026-12-30_wave_system.md`, section "L6: Selberg's even count", step L6d. Tom, 2026-12-30: "what about
selberg?", then "Build it: Truncated Laplacian on the even sector, box bracketing, minus φ's winding: infinitely many even cusp
forms".

## Same as (searched before any Lean)

**What it does, in one sentence.** Among the `≍ T²` walled modes of energy below `T²` on the modular table, the continuous
spectrum (the Eisenstein series on the critical line) can carry at most `≪ T log T` orthonormal directions, so the rest,
`≥ c T² − C T log T − 1` of them, have a nonzero cusp part: the even cusp forms of `SL₂(ℤ)` are infinite in number.

**Formula.** `dim S ≥ c T² − C T log T − 1`, `S = P_cusp(span{tvec v : energy ≤ T²})`, from
`¾ · #(Hc-part) ≤ (1/2π) ∫_{−2T}^{2T} Σ_j |⟪w_j, E(·, ½ + it)⟫|² dt ≤ (1/2π) C · 2T log 2T`.

**Shape** (`docs/SEARCH_VOCABULARY.md`, entry `@waves`, "Maass cusp forms, odd and even; Hecke eigenforms of weight zero";
`@surface` for the Eisenstein side): a dimension count in `H = L²(tile)`, `cusp` a closed subspace, a Weyl-law lower bound.

**Searched.** `sh scripts/search_tree.sh @waves 'cusp ≠ ⊥|cusp_ne_bot|FiniteDimensional ℂ cusp|finrank ℂ S|even_cusp_count|
cusp_infinite|SelbergEven|infinitely many even'` (634 statements; read the 24 best and the 10 files where most names meet);
`rg --no-ignore --hidden -n -e 'cusp ≠ ⊥' -e 'cusp_ne_bot' -e 'cusp = ⊥' -e 'FiniteDimensional ℂ (RH.WaveSystem.)?cusp'
-e 'even_cusp_count' -e 'cusp_infinite' -e 'TrackL4' -e "Selberg.s even count"` over the whole folder (Lean and notes);
`rg -n finrank Vendor/Whole/Dec30/WaveSystem`. No proof of `cusp ≠ ⊥` or of an even count exists on disk: the hits are the
plan, the named statement `SelbergEven` and the consumers below, which take it as input.

| file:line | name | what it states | how used here |
|---|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/TrackL1/TestSpace.lean:633` | `even_test_space_below_one` | `c > 0`, `T₀`; for `T ≥ T₀` an orthonormal `e : Fin N → H`, `N ≥ c T²`, every `x` in its span is `tvec 10 (modeSet 10 20 T²) v` with `tenergy ≤ T² ‖x‖²`, support in the table below height `1` | the test space `V` |
| `TrackL1/TestSpace.lean:369` | `coeFn_tvec` | `tvec M A v = cut M (md M) A v ∘ xy` a.e. on the tile | `pairE_tvec`, `belowHeight_tvec` |
| `TrackL2/Statement.lean:52` | `test_transform` | for `tvec v ∈ Hc`: `‖tvec v‖² = (1/2π) ∫ |F|²`, `(1/2π) ∫_{|t|>R} |F|² ≤ tenergy/(¼ + R²)` | the window `[−2T, 2T]` carries `≥ ¾` |
| `TrackL2/TestPlancherel.lean:182` | `integrable_norm_sq_testF` | `|F|²` is integrable for `tvec v ∈ Hc` | splitting the integral; the sum is integrable |
| `TrackL2/TestPlancherel.lean:134` | `testF_eq` | `F(t) = ∫_tile conj E(z, ½ + it) f(z) dμ` | `pairE_tvec` |
| `TrackL2/Statement.lean:40` | `mem_Hc_of_cusp_eq_bot` | `cusp = ⊥ → ⟪1, x⟫ = 0 → x ∈ Hc` | the same join without the hypothesis: `mem_Hc_of_proj` (`P_cusp x = 0`) |
| `TrackL3/Bessel.lean:43,46` | `pairE`, `BelowHeight` | `⟪f, E(·, s)⟫ = ∫_tile E(z, s) conj f(z)`; `f = 0` above height `a` | the pairing of L3 |
| `TrackL3/Bessel.lean:77` | `integral_bessel_le` | `∃ C, ∀ T ≥ 8`, orthonormal below height `a`: `∫_{−T}^{T} Σ_i |⟪f_i, E(½ + it)⟫|² ≤ C T log T` | the continuous share, at `a = 1`, `2T` |
| `TrackC2/Symmetry.lean:139` | `Es_coe` | `Es s z = eisCont z s` | `pairE_tvec` |
| `TrackE1/Decomp.lean:40,43,45` | `Kc`, `Hc`, `mem_Hc` | `Hc = closure(span Ψ) ⊓ (ℂ·1)ᗮ` | `mem_Hc_of_proj` |
| `Plancherel.lean:116` | `cusp` | `cusp = (span Ψ)ᗮ` | `cuspᗮ = Kc` (`orthogonal_cusp`) |
| `TrackJ1/CuspInvariant.lean:181` | `instHasOrthogonalProjectionCusp` | `cusp` has an orthogonal projection | `P_cusp = cusp.starProjection` |
| `EvenSector.lean:72` | `SelbergEven` | named statement `∃ f ∈ cusp, KopE f ≠ 0` | consumer (L6e), not proved here |
| `TrackK2/Exists.lean:166` | `exists_evenWave` | an even Hecke–Maaß wave from `f ∈ cusp`, `KopE f ≠ 0` | consumer (L6e) |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/OnTable.lean:33` | `table_weyl_law` | the odd count `T²/24 ± 23 T^{5/3}` | the odd half of Selberg's count; this file is the even half (lower bound) |
| Mathlib | `LinearMap.finrank_range_add_finrank_ker`, `Submodule.starProjection_apply_eq_zero_iff`, `Submodule.orthogonal_orthogonal_eq_closure`, `stdOrthonormalBasis`, `finrank_span_eq_card`, `integral_add_compl`, `intervalIntegral.integral_finsetSum`, `Submodule.finrank_mono` | rank–nullity; `P_K x = 0 ↔ x ∈ Kᗮ`; `Kᗮᗮ = closure K`; Gram–Schmidt; dimension of a span; splitting an integral; sum under the integral; monotone dimension | the assembly |

## The argument (Lax–Phillips, Colin de Verdière; Selberg 1956)

Fix `T ≥ max(T₀, 4)` and take `e : Fin N → H` from L1, `V = span e`, `dim V = N ≥ c T²`. Let `P = P_cusp` and `S = P(V)`, a
finite-dimensional subspace of `cusp`. The linear map `L : V → ℂ × S`, `x ↦ (⟪1, x⟫, P x)` has rank `≤ 1 + dim S`, so its kernel
`K` has dimension `≥ N − 1 − dim S` (rank–nullity). A vector of `K` is orthogonal to `1` and has `P x = 0`, i.e. `x ∈ cuspᗮ =
closure(span Ψ)`: so `K ⊆ Hc`. Take an orthonormal basis `w_1, …, w_k` of `K`; each `w_j = tvec v_j` with `tenergy ≤ T²`. By L2,
`1 = (1/2π) ∫ |F_j|²` and `(1/2π) ∫_{|t|>2T} |F_j|² ≤ T²/(¼ + 4T²) ≤ ¼`, so `(1/2π) ∫_{−2T}^{2T} |F_j|² ≥ ¾`. The `w_j` vanish
above height `1` and `|⟪w_j, E(·, ½ + it)⟫| = |F_j(t)|`, so L3 bounds the sum: `¾ k ≤ (1/2π) C · 2T log 2T ≤ C′ T log T`. Hence
`dim S ≥ N − 1 − k ≥ c T² − C′ T log T − 1`, which tends to infinity: `cusp` is infinite-dimensional, in particular `cusp ≠ ⊥`.

## Here

* `orthogonal_cusp` (`cuspᗮ = Kc`), `mem_Hc_of_proj`, `belowHeight_tvec`, `pairE_tvec` (`⟪tvec v, E(½ + it)⟫ = conj F(t)`).
* **`cont_share`**: an orthonormal family of `k` test vectors in `Hc` of energy `≤ T²` below height `1` has `k ≤ C′ T log T`.
* **`even_cusp_count_test`**: for `T ≥ T₁`, a subspace `S ≤ cusp`, finite-dimensional, `dim S ≥ c T² − C T log T − 1`, every
  element of which is the cusp part of a test vector `x = tvec v` with `tenergy v ≤ T² ‖x‖²`.
* **`even_cusp_count`**: the same without the last clause.
* **`cusp_infinite`**: `¬ FiniteDimensional ℂ cusp`: infinitely many even cusp forms (in `L²`).
* **`cusp_ne_bot`**, `exists_cusp_ne_zero`: an even cusp form exists.

## What it teaches

The even and odd sectors see the same `≍ T²` walled modes; what the even sector adds is one channel, the Eisenstein series, and
below a fixed height that channel is one vector `Λ^1 E(·, ½ + it)` per frequency, of norm `≪ log t` on average (φ's winding,
which is `ζ` on the line `Re s = 1` through `Λ′/Λ(1 + 2it)`). A channel of width `log t` swallows at most `T log T` of the
`T²` dimensions, so the cusp forms keep the rest: Selberg's count is Weyl's law minus the winding of the scattering phase.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL4

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real InnerProductSpace
open RH.BilliardBound (H tile table)
open RH.WaveSystem (cusp)
open RH.WaveSystem.TrackD1 (oneH)
open RH.WaveSystem.TrackE1 (Hc Kc)
open RH.GravityLaw.WeylLaw (Ix cut md xy)
open RH.WaveSystem.TrackL1 (tvec tenergy modeSet)
open RH.WaveSystem.TrackL2 (testF)
open RH.WaveSystem.TrackL3 (pairE BelowHeight)

/-! ## 1. Joins -/

/-- **`cuspᗮ = closure(span Ψ)`**: a vector orthogonal to every even cusp form is a limit of pseudo-Eisenstein series. -/
theorem orthogonal_cusp : cuspᗮ = Kc := by
  rw [cusp, Submodule.orthogonal_orthogonal_eq_closure]
  rfl

/-- A vector with no cusp part and orthogonal to the constants lies in the continuous subspace. -/
theorem mem_Hc_of_proj {x : H} (hP : cusp.starProjection x = 0) (h1 : inner ℂ oneH x = 0) : x ∈ Hc := by
  rw [TrackE1.mem_Hc]
  refine ⟨?_, h1⟩
  rw [← orthogonal_cusp]
  exact (Submodule.starProjection_apply_eq_zero_iff cusp).1 hP

/-- A test vector whose support lies below height `a` vanishes above height `a` on the tile. -/
theorem belowHeight_tvec {M : ℕ} {A : Finset Ix} {v : Ix → ℂ} {a : ℝ}
    (h : ∀ p ∈ tsupport (cut M (md M) A v), p.2 ≤ a) : BelowHeight a (tvec M A v) := by
  filter_upwards [RH.WaveSystem.TrackL1.coeFn_tvec M A v] with z hz hza
  rw [hz]
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h2 : z.im ≤ a := h _ hmem
  exact absurd h2 (not_le.2 hza)

/-- **The pairing of a test vector with the Eisenstein series is the conjugate of its transform**:
`⟪tvec v, E(·, ½ + it)⟫ = conj F(t)`. -/
theorem pairE_tvec (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (t : ℝ) :
    pairE (tvec M A v) ((1 / 2 : ℂ) + t * I) = conj (testF M A v t) := by
  rw [RH.WaveSystem.TrackL2.testF_eq, ← integral_conj, pairE]
  refine integral_congr_ae ?_
  filter_upwards [RH.WaveSystem.TrackL1.coeFn_tvec M A v] with z hz
  rw [hz, map_mul, Complex.conj_conj, RH.WaveSystem.TrackC2.Es_coe]

theorem norm_pairE_tvec (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (t : ℝ) :
    ‖pairE (tvec M A v) ((1 / 2 : ℂ) + t * I)‖ = ‖testF M A v t‖ := by
  rw [pairE_tvec, Complex.norm_conj]

/-! ## 2. The continuous share -/

/-- **One window carries three quarters.** A unit test vector in `Hc` of energy `≤ T²` has
`(1/2π) ∫_{−2T}^{2T} |F|² ≥ ¾`. -/
theorem window_ge {T : ℝ} (hT : 0 ≤ T) (v : Ix → ℂ) (hx : tvec 10 (modeSet 10 20 (T ^ 2)) v ∈ Hc)
    (hn : ‖tvec 10 (modeSet 10 20 (T ^ 2)) v‖ = 1) (hen : tenergy 10 (modeSet 10 20 (T ^ 2)) v ≤ T ^ 2) :
    3 / 4 ≤ 1 / (2 * π) * ∫ t in (-(2 * T))..(2 * T), ‖testF 10 (modeSet 10 20 (T ^ 2)) v t‖ ^ 2 := by
  obtain ⟨-, hpl, -, -, htail⟩ := RH.WaveSystem.TrackL2.test_transform (by norm_num : 0 < 10) 20 (T ^ 2) v hx
  rw [hn, one_pow] at hpl
  have ht := htail (2 * T) (by linarith)
  have hint := RH.WaveSystem.TrackL2.integrable_norm_sq_testF
    (fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα) v hx
  have hmeas : MeasurableSet {t : ℝ | 2 * T < |t|} := measurableSet_lt measurable_const measurable_abs
  have hsplit := integral_add_compl hmeas hint
  have hcompl : {t : ℝ | 2 * T < |t|}ᶜ = Icc (-(2 * T)) (2 * T) := by
    ext t
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, mem_Icc, abs_le]
  rw [hcompl] at hsplit
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hω : 0 < 1 / 4 + (2 * T) ^ 2 := by positivity
  have hen' : tenergy 10 (modeSet 10 20 (T ^ 2)) v / (1 / 4 + (2 * T) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hω]
    nlinarith
  have e : 1 / (2 * π) * ∫ t, ‖testF 10 (modeSet 10 20 (T ^ 2)) v t‖ ^ 2 =
      1 / (2 * π) * (∫ t in {t : ℝ | 2 * T < |t|}, ‖testF 10 (modeSet 10 20 (T ^ 2)) v t‖ ^ 2) +
        1 / (2 * π) * ∫ t in Icc (-(2 * T)) (2 * T), ‖testF 10 (modeSet 10 20 (T ^ 2)) v t‖ ^ 2 := by
    rw [← hsplit]
    ring
  linarith

/-- **The continuous share is `O(T log T)`.** There is `C′` such that, for `T ≥ 4`, an orthonormal family of `k` test vectors
in `Hc` of energy `≤ T²`, supported below height `1`, has `k ≤ C′ T log T`. -/
theorem cont_share : ∃ C : ℝ, ∀ T : ℝ, 4 ≤ T → ∀ (k : ℕ) (w : Fin k → H) (v : Fin k → Ix → ℂ),
    Orthonormal ℂ w →
    (∀ j, tvec 10 (modeSet 10 20 (T ^ 2)) (v j) = w j) →
    (∀ j, w j ∈ Hc) →
    (∀ j, tenergy 10 (modeSet 10 20 (T ^ 2)) (v j) ≤ T ^ 2) →
    (∀ j, ∀ p ∈ tsupport (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) (v j)), p.2 ≤ 1) →
    (k : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨C, hC⟩ := RH.WaveSystem.TrackL3.integral_bessel_le (le_refl (1 : ℝ))
  refine ⟨8 * |C| / (3 * π), fun T hT k w v hw hv hHc hen hht => ?_⟩
  have hx : ∀ j, tvec 10 (modeSet 10 20 (T ^ 2)) (v j) ∈ Hc := fun j => by rw [hv j]; exact hHc j
  have hint : ∀ j, Integrable fun t => ‖testF 10 (modeSet 10 20 (T ^ 2)) (v j) t‖ ^ 2 := fun j =>
    RH.WaveSystem.TrackL2.integrable_norm_sq_testF (fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα) (v j) (hx j)
  have hwin : ∀ j, 3 / 4 ≤ 1 / (2 * π) *
      ∫ t in (-(2 * T))..(2 * T), ‖testF 10 (modeSet 10 20 (T ^ 2)) (v j) t‖ ^ 2 := fun j =>
    window_ge (by linarith) (v j) (hx j) (by rw [hv j]; exact hw.1 j) (hen j)
  have hpair : ∀ j (t : ℝ), ‖pairE (w j) ((1 / 2 : ℂ) + t * I)‖ ^ 2 =
      ‖testF 10 (modeSet 10 20 (T ^ 2)) (v j) t‖ ^ 2 := fun j t => by
    rw [← hv j, norm_pairE_tvec]
  have hbelow : ∀ j, BelowHeight 1 (w j) := fun j => by
    rw [← hv j]; exact belowHeight_tvec (hht j)
  have hII : IntervalIntegrable
      (fun t : ℝ => ∑ j ∈ Finset.univ, ‖pairE (w j) ((1 / 2 : ℂ) + t * I)‖ ^ 2) volume (-(2 * T)) (2 * T) := by
    simp_rw [hpair]
    exact (integrable_finsetSum _ fun j _ => hint j).intervalIntegrable
  have hB := hC (2 * T) (by linarith) Finset.univ w hw hbelow hII
  simp_rw [hpair] at hB
  rw [intervalIntegral.integral_finsetSum fun j _ => (hint j).intervalIntegrable] at hB
  have hsum : (k : ℝ) * (3 / 4) ≤
      1 / (2 * π) * ∑ j, ∫ t in (-(2 * T))..(2 * T), ‖testF 10 (modeSet 10 20 (T ^ 2)) (v j) t‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc (k : ℝ) * (3 / 4) = ∑ _j : Fin k, (3 / 4 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hwin j
  have hπ : 0 < π := Real.pi_pos
  have hlog2 : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ T)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hCabs : C * (2 * T) * Real.log (2 * T) ≤ |C| * (2 * T) * (2 * Real.log T) := by
    have h2 : 0 ≤ 2 * T := by linarith
    calc C * (2 * T) * Real.log (2 * T) ≤ |C| * (2 * T) * Real.log (2 * T) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * (2 * T) * (2 * Real.log T) := by gcongr
  have hκ : 0 < 1 / (2 * π) := by positivity
  have key : (k : ℝ) * (3 / 4) ≤ 1 / (2 * π) * (|C| * (2 * T) * (2 * Real.log T)) :=
    hsum.trans (mul_le_mul_of_nonneg_left (hB.trans hCabs) hκ.le)
  have e : 8 * |C| / (3 * π) * T * Real.log T = 4 / 3 * (1 / (2 * π) * (|C| * (2 * T) * (2 * Real.log T))) := by
    field_simp
    ring
  rw [e]
  linarith

/-! ## 3. Selberg's even count -/

/-- **Selberg's even count, with the test vectors kept.** There are `c > 0`, `C`, `T₁` such that for every `T ≥ T₁` there is a
finite-dimensional subspace `S` of the even cusp forms with `dim S ≥ c T² − C T log T − 1`, every element of which is the cusp
part `P_cusp x` of a test vector `x = tvec v` (a combination of walled modes) of energy `≤ T² ‖x‖²`. -/
theorem even_cusp_count_test : ∃ c : ℝ, 0 < c ∧ ∃ C T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
    ∃ S : Submodule ℂ H, S ≤ cusp ∧ FiniteDimensional ℂ S ∧
      c * T ^ 2 - C * T * Real.log T - 1 ≤ Module.finrank ℂ S ∧
      ∀ y ∈ S, ∃ x : H, cusp.starProjection x = y ∧ ∃ v : Ix → ℂ,
        tvec 10 (modeSet 10 20 (T ^ 2)) v = x ∧ tenergy 10 (modeSet 10 20 (T ^ 2)) v ≤ T ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨c, hc, T₀, hL1⟩ := RH.WaveSystem.TrackL1.even_test_space_below_one
  obtain ⟨C, hC⟩ := cont_share
  refine ⟨c, hc, C, max T₀ 4, fun T hT => ?_⟩
  obtain ⟨N, e, hN, he, hrep⟩ := hL1 T (le_of_max_le_left hT)
  have hT4 : 4 ≤ T := le_of_max_le_right hT
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  let P : H →ₗ[ℂ] H := (cusp.starProjection : H →L[ℂ] H)
  let S : Submodule ℂ H := V.map P
  have hSc : S ≤ cusp := by
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.starProjection_apply_mem cusp x
  let f1 : V →ₗ[ℂ] ℂ := (innerₛₗ ℂ oneH) ∘ₗ V.subtype
  let f2 : V →ₗ[ℂ] S := LinearMap.codRestrict S (P ∘ₗ V.subtype) fun x => Submodule.mem_map_of_mem x.2
  let L : V →ₗ[ℂ] ℂ × S := f1.prod f2
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hV : Module.finrank ℂ V = N := by
    rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
  have hR : Module.finrank ℂ (LinearMap.range L) ≤ 1 + Module.finrank ℂ S := by
    have := Submodule.finrank_le (LinearMap.range L)
    rwa [Module.finrank_prod, Module.finrank_self] at this
  let K : Submodule ℂ V := LinearMap.ker L
  have hrank' : Module.finrank ℂ (LinearMap.range L) + Module.finrank ℂ K = N := by rw [← hV]; exact hrank
  let b := stdOrthonormalBasis ℂ K
  let w : Fin (Module.finrank ℂ K) → H := fun j => ((b j : V) : H)
  have hw : Orthonormal ℂ w :=
    (b.orthonormal.comp_linearIsometry K.subtypeₗᵢ).comp_linearIsometry V.subtypeₗᵢ
  have hker : ∀ j, inner ℂ oneH (w j) = 0 ∧ cusp.starProjection (w j) = 0 := by
    intro j
    have h : L (b j : V) = 0 := (b j).2
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : ℂ × S => ((p.2 : S) : H)) h
    exact ⟨h1, h2⟩
  have hHc : ∀ j, w j ∈ Hc := fun j => mem_Hc_of_proj (hker j).2 (hker j).1
  have hrepw : ∀ j, ∃ v : Ix → ℂ, tvec 10 (modeSet 10 20 (T ^ 2)) v = w j ∧
      tenergy 10 (modeSet 10 20 (T ^ 2)) v ≤ T ^ 2 * ‖w j‖ ^ 2 ∧
      ∀ p ∈ tsupport (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v), p.2 ≤ 1 := by
    intro j
    obtain ⟨v, h1, h2, -, -, -, h6, -⟩ := hrep (w j) (b j : V).2
    exact ⟨v, h1, h2, h6⟩
  choose v hv1 hv2 hv3 using hrepw
  have hk := hC T hT4 _ w v hw hv1 hHc (fun j => by
    have := hv2 j
    rwa [hw.1 j, one_pow, mul_one] at this) hv3
  refine ⟨S, hSc, inferInstance, ?_, ?_⟩
  · have h1 : N ≤ 1 + Module.finrank ℂ S + Module.finrank ℂ K := by omega
    have h1' : (N : ℝ) ≤ 1 + Module.finrank ℂ S + Module.finrank ℂ K := by exact_mod_cast h1
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, h1, h2, -⟩ := hrep x hx
    exact ⟨x, rfl, v, h1, h2⟩

/-- **Selberg's even count** (L6d). There are `c > 0`, `C`, `T₁` such that for every `T ≥ T₁` the even cusp forms contain a
finite-dimensional subspace of dimension at least `c T² − C T log T − 1`. -/
theorem even_cusp_count : ∃ c : ℝ, 0 < c ∧ ∃ C T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
    ∃ S : Submodule ℂ H, S ≤ cusp ∧ FiniteDimensional ℂ S ∧
      c * T ^ 2 - C * T * Real.log T - 1 ≤ Module.finrank ℂ S := by
  obtain ⟨c, hc, C, T₁, h⟩ := even_cusp_count_test
  exact ⟨c, hc, C, T₁, fun T hT => by
    obtain ⟨S, h1, h2, h3, -⟩ := h T hT
    exact ⟨S, h1, h2, h3⟩⟩

/-- **Infinitely many even cusp forms**: the even cuspidal subspace of `L²(SL₂(ℤ)\ℍ)` is infinite-dimensional. -/
theorem cusp_infinite : ¬ FiniteDimensional ℂ cusp := by
  intro hfin
  obtain ⟨c, hc, C, T₁, h⟩ := even_cusp_count
  set d : ℝ := (Module.finrank ℂ cusp : ℝ) with hd
  set u : ℝ := max (max 1 T₁) ((2 * |C| + d + 2) / c) with hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
  have huT : T₁ ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have huc : (2 * |C| + d + 2) / c ≤ u := le_max_right _ _
  have hT : T₁ ≤ u ^ 2 := by nlinarith
  obtain ⟨S, hS, -, hb⟩ := h (u ^ 2) hT
  have hle : (Module.finrank ℂ S : ℝ) ≤ d := by
    rw [hd]
    exact_mod_cast Submodule.finrank_mono hS
  have hlog : Real.log (u ^ 2) ≤ 2 * u := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < u)
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log (u ^ 2) := Real.log_nonneg (by nlinarith)
  have hCT : C * u ^ 2 * Real.log (u ^ 2) ≤ |C| * u ^ 2 * (2 * u) := by
    calc C * u ^ 2 * Real.log (u ^ 2) ≤ |C| * u ^ 2 * Real.log (u ^ 2) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * u ^ 2 * (2 * u) := by gcongr
  have hcu : 2 * |C| + d + 2 ≤ c * u := by
    rw [div_le_iff₀ hc] at huc
    linarith
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hd0 : 0 ≤ d := by rw [hd]; exact Nat.cast_nonneg _
  have key : (2 * |C| + d + 2) * u ^ 3 ≤ c * (u ^ 2) ^ 2 := by
    have e : c * (u ^ 2) ^ 2 = (c * u) * u ^ 3 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hcu (by positivity)
  have h5 : d + 2 ≤ (d + 2) * u ^ 3 := by nlinarith
  have hCu : 0 ≤ |C| * u ^ 3 := by positivity
  have e2 : |C| * u ^ 2 * (2 * u) = 2 * (|C| * u ^ 3) := by ring
  have e3 : (2 * |C| + d + 2) * u ^ 3 = 2 * (|C| * u ^ 3) + (d + 2) * u ^ 3 := by ring
  linarith

/-- **An even cusp form exists** (Selberg): `cusp ≠ ⊥`. -/
theorem cusp_ne_bot : cusp ≠ ⊥ := by
  intro h
  apply cusp_infinite
  rw [h]
  infer_instance

/-- **A nonzero even cusp form.** -/
theorem exists_cusp_ne_zero : ∃ f ∈ cusp, f ≠ 0 :=
  (Submodule.ne_bot_iff cusp).1 cusp_ne_bot

end RH.WaveSystem.TrackL4
