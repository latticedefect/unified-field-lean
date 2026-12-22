import Vendor.Whole.Dec21.FrontierDeSitter.VacuumUniverse
import Vendor.Whole.Dec21.FrontierDeSitter.HeckeWell
import Vendor.Whole.Dec18.TurokCmHartnollMp.TurokRecent
import Vendor.Whole.Dec21.BilliardBound.HeckeWave

/-!
# The vacuum on Hartnoll's waves, Turok's universes and Myers–Perry's holes

The volume potential of `RH.DeSitterWell` is `xⁿ(A − Bx + Cx²)`. Its quadratic is Boyle–Turok's Friedmann polynomial
(`RH.SheetSwap.turning`) with dark energy `C`, curvature `3κ = B` and radiation `A` (`pot_turning`). So what
`RH.HartnollTurok` says about a universe and a wave holds of a vacuum, with the eigenvalue `s(1 − s) = AC/B²`.

* **The sign of the vacuum energy is Selberg's trichotomy** (`vacuum_selberg`): at a well the energy is positive exactly
  when `s = ½ + iε` with `ε ≠ 0`, zero exactly at the bottom `¼` of the spectrum, negative exactly when `s` is real and
  off the line.
* **The window starts at `¼`** (`window_selberg`): a well of positive energy exists exactly when
  `¼ < AC/B² < ¼ + 1/(4n(n + 2))`; for the paper, `¼ < AC/B² < ¼ + 1/192`. On the line this is `0 < ε² < 1/(4n(n + 2))`
  (`window_weight`). It lies below every wave on Hartnoll–Yang's table, whose eigenvalue is at least `4π²`
  (`window_below_waves`).
* **Myers–Perry** (`pot_myersPerry`, `vacuum_myersPerry`): the quadratic is the horizon function of the five-dimensional
  hole with mass `A + B + C` and spins `√A`, `√C`, and the energy is positive exactly when that hole has no horizon.

For the certified vacuum of `RH.ReferenceWell`, with energy `λ`:

* `certified_holes`: its universes are close to flat, static or far from flat exactly as the hole of
  `RH.SheetSwap.turning_kerr` has no, one double, or two horizons.
* `certified_waves`: for a Hecke wave on the table and every curvature `κ ≠ 0` there is a radiation `r` whose universe has
  the wave's eigenvalue, `s(1 − s) = λr/(3κ)²`; it is close to flat, and on the table when `λ/(2π) < 3κ < λ`.
* `certified_mirror`: Boyle–Turok's black-mirror equation with `H² = λ/3` is the horizon function `kerrDelta` minus
  `H²r⁴`, and without mass and charge its horizon is at `r = 1/H`, between `2.06·10¹⁷` and `2.08·10¹⁷`.

Why it is here: it puts the vacuum on the one quadratic shared by `RH.HartnollTurok`, `RH.SheetSwap`,
`RH.SelbergHalf` and `RH.HorizonFreeEnergy.mp5`.
-/

set_option autoImplicit false

namespace RH.HartnollTurokVacuum

open Real RH.DeSitterWell RH.HeckeHoles
open RH.SheetSwap (turning)
open RH.SelbergHalf (lap)
open RH.HartnollTurok (cay)
open RH.CMCorners (turokX)
open RH.HorizonFreeEnergy (mp5)
open RH.FriedmannBilliard (pt)

/-! ## 1. The potential is the Friedmann polynomial -/

/-- **The volume potential is `xⁿ` times Boyle–Turok's Friedmann polynomial**, with dark energy `C`, curvature `B/3` and
radiation `A`. -/
theorem pot_turning (n : ℕ) (A B C x : ℝ) : pot n A B C x = x ^ n * turning C (B / 3) A x := by
  unfold pot turning
  ring

/-- **The sign of the vacuum energy is Selberg's trichotomy.** At a well, for a weight `s` with `s(1 − s) = AC/B²`: the
energy is positive exactly when `s = ½ + iε`, `ε ≠ 0`; zero exactly when `s(1 − s) = ¼`; negative exactly when `s` is real
and off the line. -/
theorem vacuum_selberg {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (h : IsLocalMin (pot n A B C) x) {s : ℂ} (hs : lap 2 s = ((A * C / B ^ 2 : ℝ) : ℂ)) :
    (0 < pot n A B C x ↔ s.re = 1 / 2 ∧ s.im ≠ 0) ∧ (pot n A B C x = 0 ↔ A * C / B ^ 2 = 1 / 4) ∧
      (pot n A B C x < 0 ↔ s.im = 0 ∧ s.re ≠ 1 / 2) := by
  have hB := ((exists_well_iff hn hA hC).1 ⟨x, hx, h⟩).1
  obtain ⟨e1, e2, e3⟩ := energy_sign hn hA hC hx h
  have h3 : 3 * (B / 3) = B := by ring
  have hs' : lap 2 s = ((C * A / (3 * (B / 3)) ^ 2 : ℝ) : ℂ) := by rw [hs, h3, mul_comm A C]
  obtain ⟨-, t1, t2⟩ := RH.HartnollTurok.turok_eq6_wdw hC hA (by positivity : B / 3 ≠ 0) hs'
  rw [h3] at t1 t2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, ← t1]
    constructor <;> intro h <;> linarith
  · rw [e2, div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [e3, ← t2]
    constructor <;> intro h <;> linarith

/-- **The window starts at Selberg's `¼`**: for `A, B, C > 0` a well of positive energy exists exactly when
`¼ < AC/B² < ¼ + 1/(4n(n + 2))`. -/
theorem window_selberg {n : ℕ} (hn : 1 ≤ n) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∃ x > 0, IsLocalMin (pot n A B C) x ∧ 0 < pot n A B C x) ↔
      1 / 4 < A * C / B ^ 2 ∧ A * C / B ^ 2 < 1 / 4 + 1 / (4 * (n * (n + 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB2 : 0 < B ^ 2 := by positivity
  have hN : (0 : ℝ) < 4 * (n * (n + 2)) := by positivity
  have e : (1 : ℝ) / 4 + 1 / (4 * (n * (n + 2))) = (n + 1) ^ 2 / (4 * (n * (n + 2))) := by
    field_simp
    ring
  rw [exists_deSitter_iff hn hA hC, e, lt_div_iff₀ hB2, div_lt_div_iff₀ hB2 hN, mul_pow]
  constructor
  · rintro ⟨-, h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hB, ?_, ?_⟩ <;> linarith

/-- On the critical line the window is `0 < ε² < 1/(4n(n + 2))`, with `s = ½ + iε` the weight of the vacuum. -/
theorem window_weight {n : ℕ} (hn : 1 ≤ n) {A B C ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hε : A * C / B ^ 2 = 1 / 4 + ε ^ 2) :
    lap 2 (1 / 2 + ε * Complex.I) = ((A * C / B ^ 2 : ℝ) : ℂ) ∧
      ((∃ x > 0, IsLocalMin (pot n A B C) x ∧ 0 < pot n A B C x) ↔ 0 < ε ^ 2 ∧ ε ^ 2 < 1 / (4 * (n * (n + 2)))) := by
  constructor
  · rw [hε]
    unfold lap
    push_cast
    linear_combination (-(ε : ℂ) ^ 2) * Complex.I_sq
  · rw [window_selberg hn hA hB hC, hε]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The window lies below every wave on the table.** A nonzero finite-energy wave that vanishes on Hartnoll–Yang's three
walls has an eigenvalue above every `AC/B²` that gives a well of positive energy. -/
theorem window_below_waves {n : ℕ} (hn : 1 ≤ n) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : ∃ x > 0, IsLocalMin (pot n A B C) x ∧ 0 < pot n A B C x) {ψ : ℂ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ RH.BilliardBound.upper) (hw : RH.BilliardBound.Walls ψ)
    (hE : MeasureTheory.IntegrableOn (RH.BilliardBound.energy ψ) RH.BilliardBound.table)
    (hne : ∃ q ∈ RH.BilliardBound.table, ψ (q.1 + q.2 * Complex.I) ≠ 0) {l : ℂ}
    (hl : ∀ q ∈ RH.BilliardBound.table,
      RH.Paths.Scattering.hypLap ψ (q.1 + q.2 * Complex.I) = l * ψ (q.1 + q.2 * Complex.I)) :
    A * C / B ^ 2 < l.re := by
  have h1 := ((window_selberg hn hA hB hC).1 h).2
  have h0 := (RH.BilliardBound.eigenvalue_ge hψ hw hE hne hl).2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / (4 * ((n : ℝ) * (n + 2))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith [pi_gt_three]

/-! ## 2. Myers–Perry -/

/-- **The quadratic is the horizon function of a five-dimensional Myers–Perry hole** of mass `A + B + C` and spins `√A`,
`√C`. -/
theorem pot_myersPerry (n : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (B x : ℝ) :
    C * pot n A B C x = x ^ n * mp5 (A + B + C) (√A) (√C) (C * x) := by
  have h : (√A * √C) ^ 2 = A * C := by rw [mul_pow, sq_sqrt hA, sq_sqrt hC]
  rw [pot_hecke, RH.HorizonFreeEnergy.mp5_eq_hecke, h, sq_sqrt hA, sq_sqrt hC]
  ring

/-- **The vacuum energy is positive exactly when the Myers–Perry hole has no horizon**, `A + B + C < (√A + √C)²`. -/
theorem vacuum_myersPerry {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (h : IsLocalMin (pot n A B C) x) :
    (0 < pot n A B C x ↔ ¬∃ y : ℝ, 0 < y ∧ mp5 (A + B + C) (√A) (√C) y = 0) ∧
      (0 < pot n A B C x ↔ A + B + C < (√A + √C) ^ 2) := by
  have hB := ((exists_well_iff hn hA hC).1 ⟨x, hx, h⟩).1
  have e1 := (energy_sign hn hA hC hx h).1
  have ha := sqrt_pos.2 hA
  have hc := sqrt_pos.2 hC
  have h2 : 0 < pot n A B C x ↔ A + B + C < (√A + √C) ^ 2 := by
    rw [e1, add_sq, sq_sqrt hA.le, sq_sqrt hC.le]
    have h3 : B ^ 2 < 4 * (A * C) ↔ B < 2 * (√A * √C) := by
      have e : 4 * (A * C) = (2 * (√A * √C)) ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt hA.le, sq_sqrt hC.le]; ring
      rw [e]
      exact pow_lt_pow_iff_left₀ hB.le (by positivity) two_ne_zero
    rw [h3]
    constructor <;> intro h <;> linarith
  refine ⟨?_, h2⟩
  rw [h2, RH.HorizonFreeEnergy.mp5_pos_root_iff (mul_pos ha hc).ne', abs_of_pos ha, abs_of_pos hc, not_le]

/-! ## 3. The certified vacuum -/

/-- **The universes of the certified vacuum are holes**, with `M = 3κ/(4λ)` and `a = √(r/λ)/2`: close to flat, static or far
from flat exactly as the hole has no horizon, one double horizon, or two. -/
theorem certified_holes : ∃ p : Fin 11 → ℝ, IsLocalMin RH.ReferenceWell.potential p ∧ 0 < RH.ReferenceWell.potential p ∧
    ∀ κ r : ℝ, 0 ≤ r →
      ((3 * κ) ^ 2 < 4 * RH.ReferenceWell.potential p * r ↔ ∀ ρ : ℝ,
        kerrDelta ((3 * κ / RH.ReferenceWell.potential p) / 4) (√(r / RH.ReferenceWell.potential p) / 2) ρ ≠ 0) ∧
      ((3 * κ) ^ 2 = 4 * RH.ReferenceWell.potential p * r ↔ ∃ r₀ : ℝ, ∀ ρ,
        kerrDelta ((3 * κ / RH.ReferenceWell.potential p) / 4) (√(r / RH.ReferenceWell.potential p) / 2) ρ =
          (ρ - r₀) ^ 2) ∧
      (4 * RH.ReferenceWell.potential p * r < (3 * κ) ^ 2 ↔ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
        kerrDelta ((3 * κ / RH.ReferenceWell.potential p) / 4) (√(r / RH.ReferenceWell.potential p) / 2) r₁ = 0 ∧
        kerrDelta ((3 * κ / RH.ReferenceWell.potential p) / 4) (√(r / RH.ReferenceWell.potential p) / 2) r₂ = 0) := by
  obtain ⟨p, h1, h2, -⟩ := RH.ReferenceWell.exists_deSitter_minimum
  have hl : 0 < RH.ReferenceWell.potential p := lt_trans (by norm_num) h2
  exact ⟨p, h1, hl, fun κ r hr => ⟨RH.SheetSwap.close_to_flat_iff hl hr, RH.SheetSwap.einstein_static_iff hl hr,
    RH.SheetSwap.far_from_flat_iff hl hr⟩⟩

/-- For a weight on the line above the bottom of the table's spectrum, a dark energy `λ` and a curvature `κ ≠ 0`, the
radiation `r = (3κ)²(¼ + (Im s)²)/λ` gives a close-to-flat universe with the eigenvalue of `s`; it is on the table when
`λ/(2π) < 3κ < λ`. -/
theorem universe_of_weight {lam κ : ℝ} (hl : 0 < lam) (hκ : κ ≠ 0) {s : ℂ} (hre : s.re = 1 / 2)
    (him : 4 * π ^ 2 - 1 / 4 ≤ s.im ^ 2) : ∃ r : ℝ, 0 < r ∧ (3 * κ) ^ 2 < 4 * lam * r ∧
      lap 2 s = ((lam * r / (3 * κ) ^ 2 : ℝ) : ℂ) ∧ turokX (cay s) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) ∧
      (lam < 2 * π * (3 * κ) → 3 * κ < lam → ((pt lam κ r).re, (pt lam κ r).im) ∈ RH.BilliardBound.table) := by
  have hk : 0 < (3 * κ) ^ 2 := by positivity
  have hE : 4 * π ^ 2 ≤ 1 / 4 + s.im ^ 2 := by linarith
  have hE0 : 0 < 1 / 4 + s.im ^ 2 := by positivity
  have hr : 0 < (3 * κ) ^ 2 * (1 / 4 + s.im ^ 2) / lam := by positivity
  have hlr : lam * ((3 * κ) ^ 2 * (1 / 4 + s.im ^ 2) / lam) = (3 * κ) ^ 2 * (1 / 4 + s.im ^ 2) := by field_simp
  have hs : lap 2 s = ((lam * ((3 * κ) ^ 2 * (1 / 4 + s.im ^ 2) / lam) / (3 * κ) ^ 2 : ℝ) : ℂ) := by
    rw [hlr, mul_div_cancel_left₀ _ hk.ne']
    have e : ((2 - 1 : ℝ) : ℂ) = 1 := by norm_num
    unfold lap
    rw [e]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, hre]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_im, hre]
      ring
  have hpi := pi_gt_three
  have hcf : (3 * κ) ^ 2 < 4 * lam * ((3 * κ) ^ 2 * (1 / 4 + s.im ^ 2) / lam) := by
    rw [mul_assoc, hlr]
    have h9 : 1 < 1 / 4 + s.im ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left h9 hk]
  refine ⟨_, hr, hcf, hs, (RH.HartnollTurok.turok_eq6_wdw hl hr hκ hs).1, fun h1 h2 => ?_⟩
  have hκ0 : 0 < κ := by
    by_contra hc
    push Not at hc
    nlinarith [pi_pos]
  refine (RH.VacuumUniverse.mem_table hl hcf).2 ⟨hκ0, h2, ?_⟩
  rw [lt_div_iff₀ hl]
  calc lam * lam < (2 * π * (3 * κ)) * (2 * π * (3 * κ)) := mul_self_lt_mul_self hl.le h1
    _ = (3 * κ) ^ 2 * (4 * π ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hk.le

/-- **Hartnoll–Yang's Hecke wave as universes of the certified vacuum.** There are a local minimum of the reference
potential with energy `λ > 0` and a nonzero Hecke wave `ψ` on the table, of weight `s` on the critical line, such that for
every curvature `κ ≠ 0` some radiation `r > 0` makes `(λ, κ, r)` close to flat with `s(1 − s) = λr/(3κ)²`, and on the table
when `λ/(2π) < 3κ < λ`. -/
theorem certified_waves : ∃ (p : Fin 11 → ℝ) (ψ : ℂ → ℂ) (s : ℂ) (a : ℕ → ℂ),
    IsLocalMin RH.ReferenceWell.potential p ∧ 0 < RH.ReferenceWell.potential p ∧ RH.BilliardBound.Walls ψ ∧
    (∃ q ∈ RH.BilliardBound.table, ψ (q.1 + q.2 * Complex.I) ≠ 0) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = lap 2 s * ψ z) ∧
    (∀ l : ℕ, l.Prime → ∀ z : UpperHalfPlane, ψ (l * z) + ∑ j ∈ Finset.range l, ψ ((z + j) / l) = a l * ψ z) ∧
    s.re = 1 / 2 ∧ ∀ κ : ℝ, κ ≠ 0 → ∃ r : ℝ, 0 < r ∧ (3 * κ) ^ 2 < 4 * RH.ReferenceWell.potential p * r ∧
      lap 2 s = ((RH.ReferenceWell.potential p * r / (3 * κ) ^ 2 : ℝ) : ℂ) ∧
      turokX (cay s) = (((3 * κ) ^ 2 / (RH.ReferenceWell.potential p * r) : ℝ) : ℂ) ∧
      (RH.ReferenceWell.potential p < 2 * π * (3 * κ) → 3 * κ < RH.ReferenceWell.potential p →
        ((pt (RH.ReferenceWell.potential p) κ r).re, (pt (RH.ReferenceWell.potential p) κ r).im) ∈
          RH.BilliardBound.table) := by
  obtain ⟨p, h1, h2, -⟩ := RH.ReferenceWell.exists_deSitter_minimum
  have hl : 0 < RH.ReferenceWell.potential p := lt_trans (by norm_num) h2
  obtain ⟨ψ, s, a, -, w1, -, w2, -, -, w3, w4, w5, w6, -, -⟩ := RH.BilliardBound.exists_hecke_wave
  exact ⟨p, ψ, s, a, h1, hl, w1, w2, w3, w6, w4, fun κ hκ => universe_of_weight hl hκ w4 w5⟩

/-- **Boyle–Turok's black mirror in the certified vacuum** (`RH.TurokRecent.mirror_radial` at `Λ = H² = λ/3`): the radial
equation is `kerrDelta m q r − H²r⁴`. With no mass and no charge its only horizon at `r > 0` is `1/H`, which lies between
`2.06·10¹⁷` and `2.08·10¹⁷`. -/
theorem certified_mirror : ∃ p : Fin 11 → ℝ, IsLocalMin RH.ReferenceWell.potential p ∧ ∃ H : ℝ, 0 < H ∧
    H ^ 2 = RH.ReferenceWell.potential p / 3 ∧ 2.06 * 10 ^ 17 < 1 / H ∧ 1 / H < 2.08 * 10 ^ 17 ∧
    (∀ m q r : ℝ, r ≠ 0 →
      r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - H ^ 2 * r ^ 2) = kerrDelta m q r - H ^ 2 * r ^ 4) ∧
    ∀ r : ℝ, 0 < r → (kerrDelta 0 0 r - H ^ 2 * r ^ 4 = 0 ↔ r = 1 / H) := by
  obtain ⟨p, h1, h2, h3, -⟩ := RH.ReferenceWell.exists_deSitter_minimum
  have hl : 0 < RH.ReferenceWell.potential p := lt_trans (by norm_num) h2
  obtain ⟨b1, b2⟩ := RH.VacuumUniverse.hubble h2 h3
  have hH : 0 < √(RH.ReferenceWell.potential p / 3) := sqrt_pos.2 (by positivity)
  refine ⟨p, h1, _, hH, sq_sqrt (by positivity), ?_, ?_, fun m q r hr => (RH.TurokRecent.mirror_radial hr m q _).1,
    fun r hr => ?_⟩
  · rw [lt_div_iff₀ hH]
    norm_num at b2 ⊢
    linarith
  · rw [div_lt_iff₀ hH]
    norm_num at b1 ⊢
    linarith
  · generalize √(RH.ReferenceWell.potential p / 3) = H at hH ⊢
    have e : kerrDelta 0 0 r - H ^ 2 * r ^ 4 = r ^ 2 * ((1 + H * r) * (1 - H * r)) := by unfold kerrDelta; ring
    have hp : 1 + H * r ≠ 0 := by positivity
    rw [e, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr.ne'), mul_eq_zero, or_iff_right hp, eq_div_iff hH.ne']
    constructor <;> intro h <;> linarith

end RH.HartnollTurokVacuum
