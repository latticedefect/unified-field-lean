import Mathlib
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder
import Vendor.Whole.Nov20.LevelJoin.Phi4Cert
import Vendor.Whole.Dec31.ThesisCh5.FlipOrbits
import Vendor.Whole.Dec31.ThesisCh6.Wires3
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the open items, on the tree's α

`dag/plans/2026-12-31_thesis_ch6_lean_todo.md`, the items left open after the wires. Built on `Dec14/AlphaDigits` (the map,
its walk-series bounds and its kernel window method) and `Dec14/GapSurvival` (`alphaMap`, the contraction, `banach_Icc`).
**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.

* **The geometry-only fixed point** (item 15). With `δ = 0` the map `β ↦ 137 + Tr[B(βI − B)⁻¹]` has one fixed point above
  the photon pole, in `(137.0318670267255, 137.0318670267256)`: the network alone gives `137.031867026725520…`
  (`geometry_fixed_point`; the window by `AlphaDigits`' own method, `geoTrunc`, `geo_lo_cert`, `geo_hi_cert`).
* **How much δ moves it, and how sharply each digit is pinned** (item 110, in exact Lipschitz form). For any two bare
  couplings the fixed points differ by the difference of the couplings up to the contraction: `|Δβ − Δδ| ≤ K|Δβ|`, so
  `Δδ/(1 + K) ≤ Δβ ≤ Δδ/(1 − K)` with `K = 5/1936` (`shift_bounds`); the full and geometry-only fixed points differ by `δ`
  to within that factor (`full_minus_geometry`). A unit change in the digit `c_k` changes `δ = g(1/240)` by `240^{−k}`
  (`AlphaDigits.delta_eq_gval`), so `β*` by `240^{−k}` to within `1 ± 5/1936` — the chapter's `∂β*/∂c_k = 240^{−k}/(1 − R′)`.
* **The convergence speed** (item 8): from `137`, `|f^[n](137) − β*| ≤ Kⁿ|137 − β*|` (`iterate_error`).
* **Quick closes**: the Ricci parts at 2, 3, 5, 7 sum to `σ₁ = 4` (item 33, `ricci_sum`); the golden pair's Hashimoto roots
  `μ± = (−1 ± i√7)/2` have `|μ±|² = 2` (item 45, `hashimoto_golden`); `Δ± = λ² − 8` on `λ = 1/φ, −φ` sum to `−13` and
  multiply to `41`, with `Δ(−φ) = −(3 − √5)/2 − 5` (item 46, correcting the chapter's `− 3`: `delta_pm`); `b = 7 =
  |disc(X² + X + 2)|` and the norm-2 elements of `ℤ[(1 + √−7)/2]` are the four `±μ±` (item 47, `golden_frobenius`); 41 is
  the smallest prime `≡ 1 mod 8` that splits in `ℚ(√5)` (item 48, `forty_one`); the prime orbit counts are chapter 5's
  (item 66, `prime_orbits`); `B⁵𝟏 = 243·𝟏` (item 91, `photon_five`); any `J` with `(B² + B − I)J = 0` has rank at most 2
  (item 102, `golden_rank`); `ζ(−7) = 1/240` (item 167, `RH.ZetaLadder.riemannZeta_neg_odd_values`: `zeta_minus_seven`).
-/

namespace RH.ThesisCh6.Open

open Real Matrix RH.AlphaDigits RH.GapSurvival

/-! ## The geometry-only fixed point -/

/-- The geometry-only map: `β ↦ 137 + Σ_i λ_i/(β − λ_i)`, chapter 6's map with `δ = 0`. -/
noncomputable def alphaGeo (β : ℝ) : ℝ := alphaMap 137 spec167 β

theorem alphaGeo_eq (β : ℝ) : alphaGeo β = alphaFull β - delta := by
  unfold alphaGeo alphaFull alphaMap; ring

theorem alphaGeo_maps (β : ℝ) (hβ : β ∈ Set.Icc (135 : ℝ) 138) : alphaGeo β ∈ Set.Icc (135 : ℝ) 138 := by
  have h := abs_le.1 (abs_resolvent_le hβ.1)
  unfold alphaGeo alphaMap
  constructor <;> linarith [h.1, h.2]

theorem alphaGeo_lipschitz {x y : ℝ} (hx : 135 ≤ x) (hy : 135 ≤ y) :
    |alphaGeo x - alphaGeo y| ≤ 5 / 1936 * |x - y| := by
  rw [alphaGeo_eq, alphaGeo_eq, show alphaFull x - delta - (alphaFull y - delta) = alphaFull x - alphaFull y by ring]
  exact alphaFull_lipschitz hx hy

/-- The truncated walk series with `δ = 0`. -/
def geoTrunc (β : ℚ) (N : ℕ) : ℚ := 137 + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℚ) / β ^ (k + 1)

def geoLo : ℚ := 1370318670267255 / 10 ^ 13
def geoHi : ℚ := 1370318670267256 / 10 ^ 13

theorem geo_lo_cert : geoLo < geoTrunc geoLo 15 := by decide +kernel

theorem geo_hi_cert : geoTrunc geoHi 15 + (sigma 16 : ℚ) / (geoHi ^ 15 * (geoHi - 3)) < geoHi := by decide +kernel

theorem geoTrunc_cast (β : ℚ) (N : ℕ) :
    ((geoTrunc β N : ℚ) : ℝ) = 137 + ∑ k ∈ Finset.range N, (sigma (k + 1) : ℝ) / (β : ℝ) ^ (k + 1) := by
  simp [geoTrunc]

theorem geoLo_gt : (135 : ℝ) < geoLo := by
  have : (135 : ℚ) < geoLo := by decide +kernel
  exact_mod_cast this

theorem geoHi_gt : (135 : ℝ) < geoHi := by
  have : (135 : ℚ) < geoHi := by decide +kernel
  exact_mod_cast this

theorem lo_lt_alphaGeo : (geoLo : ℝ) < alphaGeo geoLo := by
  have h := alphaFull_lower (β := geoLo) (by linarith [geoLo_gt]) (N := 15) (by decide)
  have hc : ((geoLo : ℚ) : ℝ) < ((geoTrunc geoLo 15 : ℚ) : ℝ) := by exact_mod_cast geo_lo_cert
  rw [geoTrunc_cast] at hc
  rw [alphaGeo_eq]
  linarith

theorem alphaGeo_lt_hi : alphaGeo geoHi < geoHi := by
  have h := alphaFull_upper (β := geoHi) (by linarith [geoHi_gt]) (N := 15) (by decide)
  have hc : (((geoTrunc geoHi 15 + (sigma 16 : ℚ) / (geoHi ^ 15 * (geoHi - 3)) : ℚ)) : ℝ) < ((geoHi : ℚ) : ℝ) := by
    exact_mod_cast geo_hi_cert
  push_cast at hc
  rw [geoTrunc_cast] at hc
  rw [alphaGeo_eq]
  linarith

/-- **Item 15: the geometry-only fixed point.** With `δ = 0`, exactly one fixed point in `[135, 138]`, in
`(137.0318670267255, 137.0318670267256)`: `137.031867026725520…`, what the network gives with no digits. -/
theorem geometry_fixed_point :
    ∃ β : ℝ, β ∈ Set.Icc (135 : ℝ) 138 ∧ alphaGeo β = β ∧ (∀ y ∈ Set.Icc (135 : ℝ) 138, alphaGeo y = y → y = β) ∧
      (1370318670267255 / 10 ^ 13 : ℝ) < β ∧ β < 1370318670267256 / 10 ^ 13 := by
  obtain ⟨β, hβ, hfix, huniq, -⟩ := banach_Icc (f := alphaGeo) (a := 135) (b := 138) (K := 5 / 1936)
    (by norm_num) alphaGeo_maps (by norm_num) fun x hx y hy => alphaGeo_lipschitz hx.1 hy.1
  refine ⟨β, hβ, hfix, huniq, ?_, ?_⟩
  · have hlo := lo_lt_alphaGeo
    by_contra h
    push_neg at h
    have hl := alphaGeo_lipschitz (x := (geoLo : ℝ)) (y := β) (by linarith [geoLo_gt]) hβ.1
    rw [hfix] at hl
    have hlo' : ((geoLo : ℚ) : ℝ) = 1370318670267255 / 10 ^ 13 := by simp [geoLo]
    rw [hlo'] at hlo hl
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1370318670267255 / 10 ^ 13 - β)] at hl
    have := le_abs_self (alphaGeo (1370318670267255 / 10 ^ 13) - β)
    linarith
  · have hhi := alphaGeo_lt_hi
    by_contra h
    push_neg at h
    have hl := alphaGeo_lipschitz (x := β) (y := (geoHi : ℝ)) hβ.1 (by linarith [geoHi_gt])
    rw [hfix] at hl
    have hhi' : ((geoHi : ℚ) : ℝ) = 1370318670267256 / 10 ^ 13 := by simp [geoHi]
    rw [hhi'] at hhi hl
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ β - 1370318670267256 / 10 ^ 13)] at hl
    have := le_abs_self (β - alphaGeo (1370318670267256 / 10 ^ 13))
    linarith

/-! ## How much δ moves the fixed point -/

/-- **Item 110, Lipschitz form.** For bare couplings `c₁, c₂` and fixed points `βᵢ = cᵢ + R(βᵢ)` in `[135, ∞)`:
`|(β₁ − β₂) − (c₁ − c₂)| ≤ K|β₁ − β₂|`, `K = 5/1936`; so `β₁ − β₂` is `c₁ − c₂` to within the factors `1/(1 ± K)`. -/
theorem shift_bounds {c₁ c₂ β₁ β₂ : ℝ} (h₁ : 135 ≤ β₁) (h₂ : 135 ≤ β₂) (hf₁ : alphaMap c₁ spec167 β₁ = β₁)
    (hf₂ : alphaMap c₂ spec167 β₂ = β₂) :
    |(β₁ - β₂) - (c₁ - c₂)| ≤ 5 / 1936 * |β₁ - β₂| := by
  have hl := (alphaMap_lipschitz 0 spec167 (fun i => by linarith [spec167_le i]) h₁ h₂).trans
    (mul_le_mul_of_nonneg_right contraction167_le (abs_nonneg _))
  have e1 : alphaMap 0 spec167 β₁ = β₁ - c₁ := by unfold alphaMap at hf₁ ⊢; linarith
  have e2 : alphaMap 0 spec167 β₂ = β₂ - c₂ := by unfold alphaMap at hf₂ ⊢; linarith
  have e : (β₁ - β₂) - (c₁ - c₂) = alphaMap 0 spec167 β₁ - alphaMap 0 spec167 β₂ := by rw [e1, e2]; ring
  rw [e]; exact hl

/-- **The digits' share**: the full fixed point minus the geometry-only one is `δ` to within `1 ± 5/1936`. -/
theorem full_minus_geometry {β βg : ℝ} (hβ : 135 ≤ β) (hg : 135 ≤ βg) (hf : alphaFull β = β) (hfg : alphaGeo βg = βg) :
    |(β - βg) - delta| ≤ 5 / 1936 * |β - βg| :=
  by simpa using shift_bounds (c₁ := 137 + delta) (c₂ := 137) hβ hg hf hfg

/-! ## The convergence speed -/

/-- **Item 8**: from any start in `[135, 138]`, the `n`-th iterate is within `Kⁿ` of the fixed point's distance. -/
theorem iterate_error {β y : ℝ} (hβ : β ∈ Set.Icc (135 : ℝ) 138) (hfix : alphaFull β = β)
    (hy : y ∈ Set.Icc (135 : ℝ) 138) (n : ℕ) :
    |alphaFull^[n] y - β| ≤ (5 / 1936) ^ n * |y - β| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : alphaFull^[n] y ∈ Set.Icc (135 : ℝ) 138 := by
      clear ih
      induction n with
      | zero => simpa
      | succ n ihn => rw [Function.iterate_succ_apply']; exact alphaFull_maps _ ihn
    rw [Function.iterate_succ_apply']
    calc |alphaFull (alphaFull^[n] y) - β| = |alphaFull (alphaFull^[n] y) - alphaFull β| := by rw [hfix]
      _ ≤ 5 / 1936 * |alphaFull^[n] y - β| := alphaFull_lipschitz hmem.1 hβ.1
      _ ≤ 5 / 1936 * ((5 / 1936) ^ n * |y - β|) := by gcongr
      _ = (5 / 1936) ^ (n + 1) * |y - β| := by ring

/-! ## Quick closes -/

/-- **Item 33**: the Ricci parts `N(a_q)` at `q = 2, 3, 5, 7` are `−1, −1, 1, 5` (`a² − ab − b²` on the golden table's
`(a, b) = (0, 1), (−1, −1), (−1, 0), (−2, 1)`) and sum to `σ₁ = 4`. -/
theorem ricci_sum :
    (0 ^ 2 - 0 * 1 - 1 ^ 2 : ℤ) + ((-1) ^ 2 - (-1) * (-1) - (-1) ^ 2) + ((-1) ^ 2 - (-1) * 0 - 0 ^ 2) +
      ((-2) ^ 2 - (-2) * 1 - 1 ^ 2) = sigma 1 := by
  rw [show sigma 1 = 4 from sigma_values.2.1]; norm_num

/-- **Item 45**: the golden pair's Frobenius roots `μ± = (−1 ± i√7)/2` have `|μ±|² = 2 = q`, and are the roots of
`X² + X + 2`. -/
theorem hashimoto_golden (s : ℝ) (hs : s ^ 2 = 7) :
    Complex.normSq ((-1 + s * Complex.I) / 2) = 2 ∧
      ((-1 + s * Complex.I) / 2) ^ 2 + (-1 + s * Complex.I) / 2 + 2 = 0 := by
  constructor
  · rw [Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hs' : (s : ℂ) ^ 2 = 7 := by exact_mod_cast hs
    linear_combination (1 / 4 : ℂ) * s ^ 2 * hI + (-1 / 4 : ℂ) * hs'

/-- **Item 46**: `Δ± = λ² − 8` on `λ = 1/φ, −φ`: sum `−13`, product `41`; and `Δ(−φ) = −(3 − √5)/2 − 5` (the chapter prints
`− 3`; its decimals `−5.382…` are those of `− 5`). -/
theorem delta_pm :
    (goldenRatio⁻¹ ^ 2 - 8) + ((-goldenRatio) ^ 2 - 8) = -13 ∧
      (goldenRatio⁻¹ ^ 2 - 8) * ((-goldenRatio) ^ 2 - 8) = 41 ∧
      (-goldenRatio) ^ 2 - 8 = -(3 - √5) / 2 - 5 := by
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]
  have hsq := goldenRatio_sq
  rw [hinv]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [neg_sq, hsq, goldenRatio]; ring

/-- **Item 47**: `|disc(X² + X + 2)| = 7 = b`, and `ℤ[(1 + √−7)/2]` (norm form `x² + xy + 2y²`) has exactly four elements of
norm 2 — the two Frobenius roots and their negatives, the two loops at the `D = −7` cell. -/
theorem golden_frobenius :
    |(1 : ℤ) ^ 2 - 4 * 2| = bFrust ∧ RH.ThesisCh4.Small.normCount RH.ThesisCh4.Small.f7 2 = 4 := by
  constructor
  · rw [bFrust_eq]; norm_num
  · decide +kernel

/-- **Item 48**: 41 is the smallest prime `≡ 1 mod 8` that splits in `ℚ(√5)` (`x² − x − 1` has a root mod 41); the only
smaller prime `≡ 1 mod 8`, 17, is inert. -/
theorem forty_one :
    Nat.Prime 41 ∧ 41 % 8 = 1 ∧ (∃ x : ZMod 41, x ^ 2 - x - 1 = 0) ∧ (∀ x : ZMod 17, x ^ 2 - x - 1 ≠ 0) ∧
      ∀ p < 41, p.Prime → p % 8 = 1 → p = 17 := by
  refine ⟨by norm_num, by norm_num, ⟨7, by decide⟩, by decide, by decide⟩

/-- **Item 66: the prime flip orbits** `π_d = 4, 23, 10, 57, 56, 294, 348, 1633, …` are chapter 5's
(`ThesisCh5.FlipOrbits.prime_orbits_167`; `d·π_d` the Möbius sum of the walk counts). -/
theorem prime_orbits :
    RH.ThesisCh5.FlipOrbits.orbitWeight RH.Thesis.Framework.Brandt.B167 1 = 1 * 4 ∧
      RH.ThesisCh5.FlipOrbits.orbitWeight RH.Thesis.Framework.Brandt.B167 2 = 2 * 23 ∧
      RH.ThesisCh5.FlipOrbits.orbitWeight RH.Thesis.Framework.Brandt.B167 3 = 3 * 10 := by
  obtain ⟨h1, h2, h3, -⟩ := RH.ThesisCh5.FlipOrbits.prime_orbits_167
  exact ⟨h1, h2, h3⟩

/-- **Item 91**: `B⁵𝟏 = 3⁵·𝟏 = 243·𝟏`: every start has 243 open five-step walks. -/
theorem photon_five : RH.Thesis.Framework.Brandt.B167 ^ 5 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 243 := by decide +kernel

/-- **Item 102**: the golden kernel at 167 has dimension 2 (`LevelJoin.Phi4Cert`), so any linear map `J` into it, in
particular any `J` with `(B² + B − I)J = 0` out of the 8-dimensional colour space, has rank at most 2 and is not
injective. -/
theorem golden_rank :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (RH.LevelJoin.Phi4Cert.goldR RH.FillM8.c167.B))) = 2 :=
  RH.LevelJoin.Phi4Cert.finrank_goldenSector _ _ RH.LevelJoin.Phi4Cert.goldenSector_167

/-- **Item 167**: `ζ(−7) = 1/240`. -/
theorem zeta_minus_seven : riemannZeta (-7) = 1 / 240 := RH.ZetaLadder.riemannZeta_neg_odd_values.2.2.2.1

end RH.ThesisCh6.Open
