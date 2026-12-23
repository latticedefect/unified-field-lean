import Vendor.Whole.Dec22.HartnollAdelic.HalfColdRung
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy

/-!
# The thermodynamics of the half

Rung `D` is the Kerr hole `M = D/4`, `a = √(D − 1)/2`, the photon hole of `q = D − 1`; the rapidity is `η = ½ log q`.

* `kap_eq_omg_mul_sinh`, `kap_eq_omg_mul_tR`, `omg_mul_cosh`: **Hawking's temperature is the angular velocity times the
  right temperature**, `κ(D) = Ω(D) sinh η`, i.e. `κ/2π = Ω T_R` with `2πT_R = sinh η` (`RH.KerrCFT.photon_temps`), and
  `Ω(D) cosh η = 1/q`.
* `twoPi_tL_rpow`: the left temperature of the hole of `λ = q^s + q^{1−s}` is `2πT_L = cosh((s − ½) log q)`, least
  (`= 1`) exactly at `s = ½`: Hartnoll–Yang's `s − ½` is the left temperature's rapidity.
* `mp_ratio`, `mp_half_iff`: the Myers–Perry ratio `r₊²/(r₊² + a²)` of rung `D` is `(D − 1)/D`, and it is `½` exactly at
  `D = 2`.
* `norm_cpow_neg_lt_iff`, `gas_half_line`: Hartnoll's one-prime gas of a matter eigenvalue `2√q cos θ` converges at
  `ρ = q^{−s}` when `|ρ| < 1/√q`, which is `Re s > ½` (`RH.FabricEntropy.gas_matter`).
* `turok_cold_iff`: Turok's universe `(λ, κ, r)` with horizons (`4λr ≤ (3κ)²`) has zero surface gravity exactly at the
  Einstein static universe `(3κ)² = 4λr`, where `λr/(3κ)² = (spinAxis 2)² = ¼` (`RH.HartnollTurok.einstein_static_bottom`).
* `cold_rung_wired`: for `D ≥ 2` zero temperature, zero right temperature, Myers–Perry ratio `½`, meeting horizons and spin
  axis `½` are each `D = 2`; there the Frobenius swap is time reversal exactly on `Re s = ½`, the line where every matter
  gas converges from the right.

On the proof path: the left-over `½` of each dimension (`RH.HawkingRungs.half_is_cold_rung`) carries the thermodynamics:
the cold rung, Turok's static universe and the edge of Hartnoll's gas are the same `½`.
-/

set_option autoImplicit false

namespace RH.HawkingRungs

open RH.FoldOrbits (spinAxis)
open RH.OpenAIERH.Tensor (kerrRm kerrRp rungMass rungSpin rung_horizons)
open RH.BoostRotation (rapidity)

/-! ## 1. Hawking's temperature is `Ω` times the right temperature -/

/-- `κ(D) = Ω(D) sinh(½ log(D − 1))` for `D ≥ 2`. -/
theorem kap_eq_omg_mul_sinh {D : ℝ} (hD : 2 ≤ D) : kap D = omg D * Real.sinh (rapidity (D - 1)) := by
  have hq : 0 < D - 1 := by linarith
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt hq.le
  rw [RH.BoostRotation.sinh_rapidity hq]
  unfold kap omg
  rw [show D - 1 - 1 = D - 2 by ring, div_mul_div_comm,
    show D * Real.sqrt (D - 1) * (2 * Real.sqrt (D - 1)) = 2 * (D * (D - 1)) by linear_combination 2 * D * hs,
    mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- `Ω(D) cosh(½ log(D − 1)) = 1/(D − 1)` for `D ≥ 2`. -/
theorem omg_mul_cosh {D : ℝ} (hD : 2 ≤ D) : omg D * Real.cosh (rapidity (D - 1)) = 1 / (D - 1) := by
  have hq : 0 < D - 1 := by linarith
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt hq.le
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 hq
  have hD0 : 0 < D := by linarith
  rw [RH.BoostRotation.cosh_rapidity hq]
  unfold omg
  rw [div_mul_div_comm, show D - 1 + 1 = D by ring,
    div_eq_div_iff (mul_pos (mul_pos hD0 hs0) (mul_pos two_pos hs0)).ne' hq.ne']
  linear_combination (-2 * D) * hs

/-- **Hawking's temperature is the angular velocity times the right temperature**: for `D > 2`,
`κ(D) = Ω(D) · 2πT_R` with `T_R` the right temperature of the rung's hole (`RH.KerrCFT.tR`). -/
theorem kap_eq_omg_mul_tR {D : ℝ} (hD : 2 < D) :
    kap D = omg D * (2 * Real.pi * RH.KerrCFT.tR (D / 4) (Real.sqrt (D - 1) / 2)) := by
  have h := (RH.KerrCFT.photon_temps (q := D - 1) (by linarith)).2
  rw [show D - 1 + 1 = D by ring] at h
  rw [h, kap_eq_omg_mul_sinh hD.le]

/-- The right temperature `sinh(½ log(D − 1))` vanishes exactly at `D = 2`, for `D ≥ 2`. -/
theorem sinh_rapidity_eq_zero_iff {D : ℝ} (hD : 2 ≤ D) : Real.sinh (rapidity (D - 1)) = 0 ↔ D = 2 := by
  have hq : 0 < D - 1 := by linarith
  have hs0 : 0 < Real.sqrt (D - 1) := Real.sqrt_pos.2 hq
  rw [RH.BoostRotation.sinh_rapidity hq, div_eq_zero_iff, or_iff_left (mul_pos two_pos hs0).ne']
  constructor <;> intro h <;> linarith

/-- **The left temperature's rapidity is `s − ½`**: for `q > 1` and real `s`, the hole of `λ = q^s + q^{1−s}` has
`2πT_L = cosh((s − ½) log q)`, and this is `1`, its least value, exactly at `s = ½`. -/
theorem twoPi_tL_rpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    2 * Real.pi * RH.KerrCFT.tL ((q ^ s + q ^ (1 - s)) / 4) (Real.sqrt q / 2) = Real.cosh ((s - 1 / 2) * Real.log q) ∧
      (2 * Real.pi * RH.KerrCFT.tL ((q ^ s + q ^ (1 - s)) / 4) (Real.sqrt q / 2) = 1 ↔ s = 1 / 2) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  set L := Real.log q with hL
  have h1 : 2 * Real.pi * RH.KerrCFT.tL ((q ^ s + q ^ (1 - s)) / 4) (Real.sqrt q / 2) =
      Real.cosh ((s - 1 / 2) * L) := by
    rw [RH.KerrCFT.twoPi_tL_hole hq0, Real.cosh_eq, Real.sqrt_eq_rpow]
    simp only [Real.rpow_def_of_pos hq0]
    rw [← hL, div_eq_div_iff (by positivity) two_ne_zero]
    have e1 : Real.exp ((s - 1 / 2) * L) * Real.exp (L * (1 / 2)) = Real.exp (L * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-((s - 1 / 2) * L)) * Real.exp (L * (1 / 2)) = Real.exp (L * (1 - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (-2) * e1 + (-2) * e2
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro h
    by_contra hs
    have hy : (s - 1 / 2) * L ≠ 0 := mul_ne_zero (sub_ne_zero.2 hs) hlog.ne'
    have := Real.one_lt_cosh.2 hy
    linarith
  · intro h
    rw [h, sub_self, zero_mul, Real.cosh_zero]

/-! ## 2. The Myers–Perry half -/

/-- **The Myers–Perry ratio of rung `D`**: `r₊²/(r₊² + a²) = (D − 1)/D` for `D ≥ 2`. -/
theorem mp_ratio {D : ℝ} (hD : 2 ≤ D) :
    kerrRp (rungMass D) (rungSpin D) ^ 2 / (kerrRp (rungMass D) (rungSpin D) ^ 2 + rungSpin D ^ 2) = (D - 1) / D := by
  have hq : 0 < D - 1 := by linarith
  have hD0 : 0 < D := by linarith
  have hs : rungSpin D ^ 2 = (D - 1) / 4 := by
    unfold rungSpin; rw [div_pow, Real.sq_sqrt hq.le]; norm_num
  rw [(rung_horizons hD).2, hs, show ((D - 1) / 2) ^ 2 + (D - 1) / 4 = (D - 1) * D / 4 by ring,
    div_eq_div_iff (div_pos (mul_pos hq hD0) four_pos).ne' hD0.ne']
  ring

/-- **The Myers–Perry ratio is `½` exactly at the cold rung**: for `D ≥ 2`, `r₊²/(r₊² + a²) = ½` iff `D = 2`. -/
theorem mp_half_iff {D : ℝ} (hD : 2 ≤ D) :
    kerrRp (rungMass D) (rungSpin D) ^ 2 / (kerrRp (rungMass D) (rungSpin D) ^ 2 + rungSpin D ^ 2) = 1 / 2 ↔ D = 2 := by
  have hD0 : 0 < D := by linarith
  rw [mp_ratio hD, div_eq_div_iff hD0.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-! ## 3. Hartnoll's gas converges to the right of the half line -/

/-- `|q^{−s}| < 1/√q` iff `Re s > ½`, for `q > 1`. -/
theorem norm_cpow_neg_lt_iff {q : ℝ} (hq : 1 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ < 1 / Real.sqrt q ↔ 1 / 2 < s.re := by
  have hq0 : 0 < q := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hq0.le,
    Real.rpow_lt_rpow_left_iff hq]
  constructor <;> intro h <;> linarith

/-- **Hartnoll's one-prime gas on the half plane**: for a matter eigenvalue `2√q cos θ` the gas converges at `ρ = q^{−s}` for
every `Re s > ½` to `1/(1 − 2√q cos θ q^{−s} + q q^{−2s})`. -/
theorem gas_half_line {q : ℝ} (hq : 1 < q) (θ : ℝ) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (RH.FabricEntropy.gas ((Real.sqrt q : ℂ) * Complex.exp (θ * Complex.I))
        ((Real.sqrt q : ℂ) * Complex.exp (-(θ * Complex.I))) ((q : ℂ) ^ (-s)))
      (1 / (1 - ((2 * Real.sqrt q * Real.cos θ : ℝ) : ℂ) * (q : ℂ) ^ (-s) + (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2)) :=
  RH.FabricEntropy.gas_matter (by linarith) θ ((norm_cpow_neg_lt_iff hq s).2 hs)

/-! ## 4. Turok's static universe is cold -/

/-- **Turok's universe with horizons is cold exactly at the Einstein static universe**: for `λ, κ > 0`, `r ≥ 0` and
`4λr ≤ (3κ)²`, the surface gravity of the hole `M = 3κ/(4λ)`, `a = √(r/λ)/2` (`RH.SheetSwap.turning_kerr`) is `0` iff
`(3κ)² = 4λr`. -/
theorem turok_cold_iff {lam κ r : ℝ} (hl : 0 < lam) (hκ : 0 < κ) (hr : 0 ≤ r) (hsub : 4 * lam * r ≤ (3 * κ) ^ 2) :
    RH.KerrComplexTime.kp ((3 * κ / lam) / 4) (Real.sqrt (r / lam) / 2) = 0 ↔ (3 * κ) ^ 2 = 4 * lam * r := by
  set M := (3 * κ / lam) / 4 with hM
  set a := Real.sqrt (r / lam) / 2 with ha
  have hM0 : 0 < M := by rw [hM]; exact div_pos (div_pos (by linarith) hl) four_pos
  have ha2 : a ^ 2 = r / lam / 4 := by
    rw [ha, div_pow, Real.sq_sqrt (div_nonneg hr hl.le)]; norm_num
  have hdisc : M ^ 2 - a ^ 2 = ((3 * κ) ^ 2 - 4 * lam * r) / (16 * lam ^ 2) := by
    rw [ha2, hM]
    field_simp
    ring
  have h16 : 0 < 16 * lam ^ 2 := by have := pow_pos hl 2; linarith
  set d := Real.sqrt (M ^ 2 - a ^ 2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hkp : RH.KerrComplexTime.kp M a = 2 * d / (2 * ((M + d) ^ 2 + a ^ 2)) := by
    unfold RH.KerrComplexTime.kp RH.KerrComplexTime.rp RH.KerrComplexTime.rm RH.KerrComplexTime.D
    rw [← hd]
    ring
  have hMd : 0 < M + d := add_pos_of_pos_of_nonneg hM0 hd0
  have hden : 0 < 2 * ((M + d) ^ 2 + a ^ 2) := by
    have := pow_pos hMd 2; have := sq_nonneg a; linarith
  rw [hkp, div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right (two_ne_zero' ℝ), hd,
    Real.sqrt_eq_zero', hdisc, div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro h
    right
    exact ⟨by linarith, h16.le⟩

/-! ## 5. The half, wired -/

/-- **The cold rung, wired**: for `D ≥ 2`, the Hawking temperature `κ(D)`, the right temperature `sinh(½ log(D − 1))`,
`r₊ − r₋`, `r₊²/(r₊² + a²) − ½` and `spinAxis D − ½` each vanish exactly at `D = 2`, and `κ(D) = Ω(D) sinh(½ log(D − 1))`;
at `D = 2` the Frobenius swap `s ↦ 1 − s` is time reversal exactly on `Re s = ½`, and every matter gas `2√q cos θ` (`q > 1`)
converges at `q^{−s}` exactly where `|q^{−s}| < 1/√q`, that is on `Re s > ½`. -/
theorem cold_rung_wired :
    (∀ {D : ℝ}, 2 ≤ D →
      kap D = omg D * Real.sinh (rapidity (D - 1)) ∧
      (kap D = 0 ↔ D = 2) ∧ (Real.sinh (rapidity (D - 1)) = 0 ↔ D = 2) ∧
      (kerrRp (rungMass D) (rungSpin D) = kerrRm (rungMass D) (rungSpin D) ↔ D = 2) ∧
      (kerrRp (rungMass D) (rungSpin D) ^ 2 / (kerrRp (rungMass D) (rungSpin D) ^ 2 + rungSpin D ^ 2) = 1 / 2 ↔
        D = 2) ∧
      (spinAxis D = 1 / 2 ↔ D = 2)) ∧
    (∀ s : ℂ, 1 - s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) ∧
    ∀ {q : ℝ}, 1 < q → ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ < 1 / Real.sqrt q ↔ 1 / 2 < s.re := by
  refine ⟨fun {D} hD => ?_, half_is_cold_rung.2.2.2.2.1, fun {q} hq s => norm_cpow_neg_lt_iff hq s⟩
  obtain ⟨h1, h2, h3⟩ := half_cold_rung_iff hD
  exact ⟨kap_eq_omg_mul_sinh hD, h1, sinh_rapidity_eq_zero_iff hD, h2, mp_half_iff hD, h3⟩

end RH.HawkingRungs
