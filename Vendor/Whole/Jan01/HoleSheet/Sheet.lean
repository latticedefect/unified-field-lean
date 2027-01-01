import Vendor.Whole.Dec27.HoleDirections.Count
import Vendor.Whole.Dec30.ShannonGravity.FrobeniusAxes

/-!
# The holes of the shtuka are never flat sheets; a hole with one spin in six or more dimensions always becomes one

Tom, 2027-01-01: "the spiig is the stuchka the blackholes don't like to be a in a flat sheet in higher dimensions only when we go
down to a newman blackhole does spacetime stop e..g no em, just flat". His reading of 2026-12-30, "yes the spring are the spin axis
myers perry blackhole", "prove it for all primes", is `RH.FrobeniusAxes.frobenius_axes`: Frobenius at every prime on the photon of
rank `D = 2c + 2` is one open hole for each spin axis and one closed, and the open ones glue to one Myers–Perry hole in `D`
dimensions with the spins `r/p^{c−k}` (`glued_axes`).

## Used by name

* `RH.HoleDirections` (27 December): `unstable` (Mathlib's `sigNeg` of the second derivative of the free energy), `count_split`,
  `bend_form`, `form`, `slope`, `kap_eq`, `kap_one`, `one_fast`, `sigNeg_zero`, `mu_pos`; `kerr_opens_cold` is the four-dimensional
  case of the opening.
* `RH.FrobeniusAxes` (30 December): `axisSpin`, `axisMass`, `glued_axes`, `holeM`, `holeA`, `outer_eq`, `holeA_eq`, `axis_ramanujan`.
* `RH.KerrComplexTime` (7 November): `rp`, `D`, `kerrNewman_kappa_law_iff`.

## What is new

* **`form_squares`**: at fixed mass the second derivative of the free energy of a Myers–Perry hole with any spins `aᵢ` is one
  square for each plane, `∑ᵢ (r² − aᵢ²)/(r² + aᵢ²)² (xᵢ − aᵢ y/r)² + (2n − 1) y²/(2r²)`, `y` the change of the horizon. A plane
  enters with the sign of `r² − aᵢ²`: it turns unstable when its spin passes the horizon radius, the plane going flat.
* **`round_one`**: if every spin is at most the horizon radius the size is the only unstable direction, for any spins, equal or
  not. This is `count_slow` (equal spins) for all spins.
* **`frobenius_round`**: the hole that Frobenius glues, at every prime and in every even dimension `D ≥ 4`, has every spin at most
  `r/p` (`axisSpin_sq_le`), and the size is its only unstable direction. It is never a flat sheet.
* **`one_warm`, `one_exists`, `one_flattens`, `one_sheet`**: a hole with one spin in `D = 2n + 2 ≥ 6` dimensions is warm at every
  spin, so it has no extremal spin; at any mass it exists at every spin; at fixed mass its horizon becomes thinner than any fraction
  of its spin; and past a spin it is a sheet with a second unstable direction (`one_fast`). The existence and uniqueness of the
  horizon in odd `D ≥ 7` is `RH.HeckeHoles.mpHigh_exists_unique`.
* **`kerr_round`**: in four dimensions every warm hole has `b² < r²` and one unstable direction: the opening is its extremal end
  (`kerr_opens_cold`), so it cannot become a sheet.
* **`kn_round`**: a Kerr–Newman hole, `a² + Q² ≤ M²`, has `a² ≤ r₊²`, with equality only for `Q = 0` and `a² = M²`: the charge keeps
  it further from the opening.
* **`axis_opening`**: in four dimensions the hole of the axis `j` is at or below the opening, and on it exactly when Frobenius meets
  Ramanujan's bound there (`j = 0`, the closed hole).
* **`pair_uncharged`**, **`pair_law`**: a charge `Q` on the hole of the axis `j` moves its outer horizon off `p^{c+j}/2` unless
  `Q = 0`, and on an open axis breaks the law `κ₊ r₊ = κ₋ r₋` unless `Q = 0`. The holes of Frobenius are vacuum holes.
* **`shtuka_holes_never_flat`**: all of it in one statement.

## What it teaches

A plane of a hole goes flat where its spin passes its horizon radius, and the second derivative of the free energy says so plane by
plane (`form_squares`). In six or more dimensions one spin can always be pushed there: the hole has no extremal spin, it thins into
a sheet and opens a second unstable direction. In four dimensions the same threshold is the extremal spin, so the hole stops before
it, and a charge stops it sooner. The hole Frobenius makes in any even dimension has every spin at most `r/p`: it stays round at
every prime, and in four dimensions its axes touch the threshold only where Ramanujan's bound holds. Its pairs are uncharged holes.

**Triviality check.** `form_squares` is algebra on the closed form `form` with the relation `κ r + ½ = ∑ r²/(r² + aᵢ²)`; the closed
form itself is `HoleDirections`' implicit-function computation. `round_one` is that identity with `count_split`. `frobenius_round`
is `round_one` at the spins of `glued_axes`, which are what Frobenius gives, not chosen. `one_flattens` uses only
`(r² + b²) r^{2n−3} = μ`. `pair_uncharged` is `√` injective; `pair_law` is `kerrNewman_kappa_law_iff` at the axis.

**What is not here.** That an unstable direction grows (the Gregory–Laflamme and ultraspinning dynamics; `HoleDirections` cites it,
as does this); odd dimensions; charged Myers–Perry holes, which have no closed form (Kerr–Newman is four-dimensional here); the
meaning of the charge on the Frobenius side.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.HoleSheet

open Finset
open RH.GravityLaw.MyersPerryVacuum (horizonFn)
open RH.HoleComplexTime (kap)
open RH.HoleDirections (form slope unstable bend)
open RH.KerrComplexTime (D rp)
open RH.FrobeniusAxes (axisSum holeM holeA axisSpin axisMass)

variable {n : ℕ}

/-! ## 1. One square for each plane -/

/-- **One square for each plane.** At fixed mass the second derivative of the free energy of a hole with the spins `a` at the horizon
`r` is `∑ᵢ (r² − aᵢ²)/(r² + aᵢ²)² (xᵢ − aᵢ y/r)² + (2n − 1) y²/(2r²)`, `y` the change of the horizon (`slope`). The plane `i` enters
with the sign of `r² − aᵢ²`. -/
theorem form_squares {r κ : ℝ} {a : Fin n → ℝ} (hr : 0 < r) (hκ : 0 < κ) (h : κ * r + 1 / 2 = ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2))
    (x : Fin n → ℝ) :
    form r a κ 0 x = ∑ i, (r ^ 2 - a i ^ 2) / (r ^ 2 + a i ^ 2) ^ 2 * (x i - a i * slope r a κ 0 x / r) ^ 2 +
      (2 * n - 1) * slope r a κ 0 x ^ 2 / (2 * r ^ 2) := by
  have hD : ∀ i, r ^ 2 + a i ^ 2 ≠ 0 := fun i => by positivity
  have hr0 : r ≠ 0 := hr.ne'
  set y := slope r a κ 0 x with hy
  set X := ∑ i, a i / (r ^ 2 + a i ^ 2) * x i with hX
  have hyX : κ * y = -X := by rw [hy, RH.HoleDirections.slope, ← hX]; field_simp; ring
  have hB : ∑ i, (a i ^ 2 - r ^ 2) / (r ^ 2 + a i ^ 2) = n - 2 * (κ * r + 1 / 2) := by
    have e : ∀ i, (a i ^ 2 - r ^ 2) / (r ^ 2 + a i ^ 2) = 1 - 2 * (r ^ 2 / (r ^ 2 + a i ^ 2)) := fun i => by
      have := hD i; field_simp; ring
    simp only [e]
    rw [sum_sub_distrib, ← mul_sum, ← h]; simp
  have t : ∀ i, ((y ^ 2 + x i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * y + a i * x i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) =
      (r ^ 2 - a i ^ 2) / (r ^ 2 + a i ^ 2) ^ 2 * (x i - a i * y / r) ^ 2 + y ^ 2 / r ^ 2 * ((a i ^ 2 - r ^ 2) / (r ^ 2 + a i ^ 2)) -
        2 * y / r * (a i / (r ^ 2 + a i ^ 2) * x i) := fun i => by
    have := hD i; field_simp; ring
  unfold RH.HoleDirections.form
  rw [← hy]
  simp only [t]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hB, ← hX]
  have e4 : X = -(κ * y) := by linarith
  rw [e4]
  generalize (∑ i, (r ^ 2 - a i ^ 2) / (r ^ 2 + a i ^ 2) ^ 2 * (x i - a i * y / r) ^ 2) = S
  field_simp
  ring

/-- **Spins at most the horizon radius: the size is the only unstable direction**, in every dimension, for any spins, equal or not. -/
theorem round_one {μ r : ℝ} {a : Fin n → ℝ} (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r)
    (ha : ∀ i, a i ^ 2 ≤ r ^ 2) : unstable μ a r = 1 := by
  have hμ := RH.HoleDirections.mu_pos hr hh
  rw [RH.HoleDirections.count_split hn hr hh hκ, RH.HoleDirections.sigNeg_zero _ fun x => ?_]
  show 0 ≤ bend μ a r (0, x)
  rw [RH.HoleDirections.bend_form hr hh hκ, form_squares hr hκ (RH.HoleDirections.kap_eq hr hh)]
  have h2 : (0 : ℝ) ≤ 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : 0 ≤ ∑ i, (r ^ 2 - a i ^ 2) / (r ^ 2 + a i ^ 2) ^ 2 * (x i - a i * slope r a (kap μ a r) 0 x / r) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (div_nonneg (by linarith [ha i]) (by positivity)) (sq_nonneg _)
  exact mul_nonneg (by positivity) (add_nonneg h3 (div_nonneg (mul_nonneg h2 (sq_nonneg _)) (by positivity)))

/-! ## 2. Four dimensions: every warm hole is round -/

/-- **In four dimensions every warm hole is round**: with one plane `κ > 0` forces `b² < r²`, and the size is the only unstable
direction. -/
theorem kerr_round {μ r : ℝ} {a : Fin 1 → ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) :
    a 0 ^ 2 < r ^ 2 ∧ unstable μ a r = 1 := by
  have h := RH.HoleDirections.kap_eq hr hh
  rw [Fin.sum_univ_one] at h
  have hD : 0 < r ^ 2 + a 0 ^ 2 := by positivity
  have h1 : a 0 ^ 2 < r ^ 2 := by
    have : 0 < kap μ a r * r := mul_pos hκ hr
    have e : 1 / 2 < r ^ 2 / (r ^ 2 + a 0 ^ 2) := by linarith
    rw [lt_div_iff₀ hD] at e
    linarith
  exact ⟨h1, round_one Nat.one_pos hr hh hκ fun i => by rw [Subsingleton.elim i 0]; exact h1.le⟩

/-- **A Kerr–Newman hole is round**: for `a² + Q² ≤ M²` the outer horizon `r₊ = M + √(M² − a² − Q²)` has `a² ≤ r₊²`, with equality
only for `Q = 0` and `a² = M²`, extremal Kerr. -/
theorem kn_round {M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    a ^ 2 ≤ (M + √(M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 ∧ (a ^ 2 = (M + √(M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 ↔ Q = 0 ∧ a ^ 2 = M ^ 2) := by
  set s := √(M ^ 2 - a ^ 2 - Q ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt (by linarith)
  have hQ := sq_nonneg Q
  have hbig : M ^ 2 ≤ (M + s) ^ 2 := by nlinarith [mul_nonneg hM.le hs0, sq_nonneg s]
  refine ⟨by linarith, ⟨fun he => ?_, fun ⟨hq, ha⟩ => ?_⟩⟩
  · have hq2 : Q ^ 2 = 0 := by linarith
    have hMs : M * s ≤ 0 := by nlinarith [sq_nonneg s]
    have hs00 : s = 0 := by
      refine le_antisymm ?_ hs0
      by_contra hc
      push_neg at hc
      have := mul_pos hM hc
      linarith
    refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hq2, ?_⟩
    rw [he, hs00, add_zero]
  · have h0 : s ^ 2 = 0 := by rw [hs2, hq, ha]; ring
    have : s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    rw [this, add_zero, ha]

/-! ## 3. Six or more dimensions: one spin always makes a sheet -/

theorem prod_single (i₀ : Fin n) (r b : ℝ) :
    ∏ i, (r ^ 2 + (Pi.single i₀ b : Fin n → ℝ) i ^ 2) = (r ^ 2 + b ^ 2) * (r ^ 2) ^ (n - 1) := by
  rw [← mul_prod_erase _ _ (mem_univ i₀), Pi.single_eq_same]
  have off : ∀ i ∈ univ.erase i₀, r ^ 2 + (Pi.single i₀ b : Fin n → ℝ) i ^ 2 = r ^ 2 := fun i hi => by
    rw [Pi.single_eq_of_ne (ne_of_mem_erase hi)]; ring
  rw [prod_congr rfl off, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **The mass of a hole with one spin** in `D = 2n + 2 ≥ 6` dimensions: `μ = (r² + b²) r^{2n−3}`. -/
theorem one_mass (hn : 2 ≤ n) (i₀ : Fin n) {μ r b : ℝ} (hr : 0 < r) :
    horizonFn μ (Pi.single i₀ b) r = 0 ↔ μ = (r ^ 2 + b ^ 2) * r ^ (2 * n - 3) := by
  rw [RH.GravityLaw.MyersPerryVacuum.horizonFn, prod_single]
  have e : (r ^ 2) ^ (n - 1) = r ^ (2 * n - 3) * r := by
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  rw [e]
  constructor
  · intro h
    have : μ * r = (r ^ 2 + b ^ 2) * r ^ (2 * n - 3) * r := by linarith
    exact mul_right_cancel₀ hr.ne' this
  · intro h; rw [h]; ring

/-- **With one spin in six or more dimensions the hole is warm at every spin**: there is no extremal spin. -/
theorem one_warm (hn : 2 ≤ n) (i₀ : Fin n) {μ r b : ℝ} (hr : 0 < r) (hh : horizonFn μ (Pi.single i₀ b) r = 0) :
    0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r := by
  have h := RH.HoleDirections.kap_one i₀ hr hh
  have h1 : (0 : ℝ) < r ^ 2 / (r ^ 2 + b ^ 2) := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r * r := by linarith
  exact (mul_pos_iff_of_pos_right hr).1 this

/-- **At any mass there is a hole at every spin.** -/
theorem one_exists (hn : 2 ≤ n) (i₀ : Fin n) {μ : ℝ} (hμ : 0 < μ) (b : ℝ) :
    ∃ r, 0 < r ∧ horizonFn μ (Pi.single i₀ b) r = 0 := by
  have hk : 2 * n - 3 ≠ 0 := by omega
  let f : ℝ → ℝ := fun r => (r ^ 2 + b ^ 2) * r ^ (2 * n - 3)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by simp [f, zero_pow hk]
  set R := max 1 μ with hRd
  have hR1 : 1 ≤ R := le_max_left _ _
  have hμR : μ ≤ R := le_max_right _ _
  have hfR : μ ≤ f R := by
    have h1 : 1 ≤ R ^ (2 * n - 3) := one_le_pow₀ hR1
    have h3 : R ≤ R ^ 2 := by nlinarith
    show μ ≤ (R ^ 2 + b ^ 2) * R ^ (2 * n - 3)
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg R) (sq_nonneg b)) (sub_nonneg.2 h1), sq_nonneg b]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hf.continuousOn ⟨by rw [hf0]; exact hμ.le, hfR⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hf0] at hfr
    linarith
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  exact ⟨r, hrpos, (one_mass hn i₀ hrpos).2 hfr.symm⟩

/-- **It flattens**: at fixed mass, past some spin the horizon is thinner than any fraction `ε` of the spin. -/
theorem one_flattens (hn : 2 ≤ n) (i₀ : Fin n) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ b r, B ≤ b → 0 < r → horizonFn μ (Pi.single i₀ b) r = 0 → r < ε * b := by
  refine ⟨max 1 (μ / ε ^ (2 * n - 3)) + 1, by positivity, fun b r hb hr hh => ?_⟩
  have hm := (one_mass hn i₀ hr).1 hh
  by_contra hc
  push_neg at hc
  have hb1 : 1 ≤ b := by linarith [le_max_left 1 (μ / ε ^ (2 * n - 3))]
  have hbB : μ / ε ^ (2 * n - 3) < b := by linarith [le_max_right 1 (μ / ε ^ (2 * n - 3))]
  have hεp : 0 < ε ^ (2 * n - 3) := pow_pos hε _
  have hεb : 0 < ε * b := by positivity
  have h1 : (ε * b) ^ (2 * n - 3) ≤ r ^ (2 * n - 3) := pow_le_pow_left₀ hεb.le hc _
  have h2 : b ^ 2 * r ^ (2 * n - 3) ≤ μ := by
    rw [hm]; nlinarith [mul_nonneg (sq_nonneg r) (pow_pos hr (2 * n - 3)).le]
  have h3 : 1 ≤ b ^ (2 * n - 3) := one_le_pow₀ hb1
  have hb2 : b ≤ b ^ 2 * b ^ (2 * n - 3) := by
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h3), mul_nonneg (by linarith : (0 : ℝ) ≤ b) (sub_nonneg.2 hb1)]
  have h4 : ε ^ (2 * n - 3) * b ≤ b ^ 2 * (ε * b) ^ (2 * n - 3) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hb2 hεp.le
    linarith
  have h5 : b ^ 2 * (ε * b) ^ (2 * n - 3) ≤ b ^ 2 * r ^ (2 * n - 3) := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  have h6 : μ < b * ε ^ (2 * n - 3) := (div_lt_iff₀ hεp).1 hbB
  linarith

/-- **A hole with one spin in `D = 2n + 2 ≥ 6` dimensions, at any mass, spun fast enough, is a flat sheet with a second unstable
direction**: its horizon is thinner than half its spin, and it is unstable in two directions (`one_fast`). -/
theorem one_sheet (hn : 2 ≤ n) (i₀ : Fin n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ B, 0 < B ∧ ∀ b, B ≤ b → ∃ r, 0 < r ∧ horizonFn μ (Pi.single i₀ b) r = 0 ∧ 0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r ∧
      r < b / 2 ∧ unstable μ (Pi.single i₀ b : Fin n → ℝ) r = 2 := by
  obtain ⟨B, hB, hf⟩ := one_flattens hn i₀ hμ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨B, hB, fun b hb => ?_⟩
  obtain ⟨r, hr, hh⟩ := one_exists hn i₀ hμ b
  have hκ := one_warm hn i₀ hr hh
  have hrb : r < 1 / 2 * b := hf b r hb hr hh
  have hb0 : 0 < b := by linarith
  refine ⟨r, hr, hh, hκ, by linarith, RH.HoleDirections.one_fast i₀ hr hh hκ ?_⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : r ^ 2 < b ^ 2 / 4 := by nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * n - 1) (by linarith : (0 : ℝ) < b ^ 2 / 4 - r ^ 2),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * n - 11) (sq_nonneg b)]

/-! ## 4. The holes of Frobenius -/

/-- **Every spin of the glued hole is at most `r/p`**, below the horizon radius. -/
theorem axisSpin_sq_le {p c : ℕ} (hp : 1 < p) {r : ℝ} (hr : 0 < r) (k : Fin c) :
    axisSpin p c r k ^ 2 ≤ (r / p) ^ 2 ∧ axisSpin p c r k ^ 2 < r ^ 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hk : 1 ≤ c - (k : ℕ) := by have := k.2; omega
  have h1 : (p : ℝ) ≤ (p : ℝ) ^ (c - (k : ℕ)) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1.le hk
  have h2 : 0 ≤ axisSpin p c r k := by unfold axisSpin; positivity
  have h3 : axisSpin p c r k ≤ r / p := by unfold axisSpin; exact div_le_div_of_nonneg_left hr.le hp0 h1
  have h4 : r / p < r := div_lt_self hr hp1
  exact ⟨pow_le_pow_left₀ h2 h3 2, by nlinarith⟩

/-- **The hole that Frobenius glues is round**: at every prime and in every even dimension `D = 2c + 2 ≥ 4` the size is its only
unstable direction. -/
theorem frobenius_round {p c : ℕ} (hp : 1 < p) (hc : 0 < c) {r : ℝ} (hr : 0 < r) :
    unstable (axisMass p c r) (axisSpin p c r) r = 1 :=
  round_one hc hr (RH.FrobeniusAxes.glued_axes hp c hr).1 ((RH.FrobeniusAxes.glued_axes hp c hr).2.2.2 hc)
    fun k => (axisSpin_sq_le hp hr k).2.le

/-- **In four dimensions the hole of the axis `j` is at or below the opening `a² = r₊²`, on it exactly for `j = 0`, and that is where
Frobenius meets Ramanujan's bound.** -/
theorem axis_opening {p c j : ℕ} (hp : 1 < p) (hj : j ≤ c) :
    holeA p c ^ 2 ≤ rp (holeM p c j) (holeA p c) ^ 2 ∧
      (holeA p c ^ 2 = rp (holeM p c j) (holeA p c) ^ 2 ↔ j = 0) ∧
      ((axisSum p c j : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (2 * c) ↔ holeA p c ^ 2 = rp (holeM p c j) (holeA p c) ^ 2) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hram := RH.FrobeniusAxes.axis_ramanujan hp hj
  rw [RH.FrobeniusAxes.outer_eq hp hj, RH.FrobeniusAxes.holeA_eq]
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ c := by positivity
  have hle : (p : ℝ) ^ c ≤ (p : ℝ) ^ (c + j) := pow_le_pow_right₀ hp1.le (by omega)
  have key : ((p : ℝ) ^ c / 2) ^ 2 = ((p : ℝ) ^ (c + j) / 2) ^ 2 ↔ j = 0 := by
    constructor
    · intro h
      by_contra hj0
      have hlt : (p : ℝ) ^ c < (p : ℝ) ^ (c + j) := pow_lt_pow_right₀ hp1 (by omega)
      have : ((p : ℝ) ^ c / 2) ^ 2 < ((p : ℝ) ^ (c + j) / 2) ^ 2 := by nlinarith
      linarith
    · rintro rfl; simp
  refine ⟨by nlinarith, key, ?_⟩
  rw [hram, key]

/-- **A charge takes the pair off Frobenius**: the Kerr–Newman hole with the mass and the spin of the axis `j` and the charge `Q` has
its outer horizon at `p^{c+j}/2` exactly when `Q = 0`. -/
theorem pair_uncharged {p c j : ℕ} (hp : 1 < p) (hj : j ≤ c) {Q : ℝ} (hQ : holeA p c ^ 2 + Q ^ 2 ≤ holeM p c j ^ 2) :
    holeM p c j + √(holeM p c j ^ 2 - holeA p c ^ 2 - Q ^ 2) = (p : ℝ) ^ (c + j) / 2 ↔ Q = 0 := by
  rw [← RH.FrobeniusAxes.outer_eq hp hj, rp, D]
  constructor
  · intro h
    have h1 : √(holeM p c j ^ 2 - holeA p c ^ 2 - Q ^ 2) = √(holeM p c j ^ 2 - holeA p c ^ 2) := by linarith
    rw [Real.sqrt_inj (by linarith) (by nlinarith [sq_nonneg Q])] at h1
    have : Q ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · rintro rfl; simp

/-- The law `κ₊ r₊ = κ₋ r₋` of the Kerr–Newman hole of mass `M`, spin `a` and charge `Q`, with `κ± = (r₊ − r₋)/(2(r±² + a²))`. -/
def knLaw (M a Q : ℝ) : Prop :=
  let s := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
  ((M + s) - (M - s)) / (2 * ((M + s) ^ 2 + a ^ 2)) * (M + s) = ((M + s) - (M - s)) / (2 * ((M - s) ^ 2 + a ^ 2)) * (M - s)

/-- **On an open axis a charge breaks the law of the pair** (`kerrNewman_kappa_law_iff` at the hole of the axis). -/
theorem pair_law {p c j : ℕ} (hp : 1 < p) {Q : ℝ} (hQ : holeA p c ^ 2 + Q ^ 2 < holeM p c j ^ 2) :
    knLaw (holeM p c j) (holeA p c) Q ↔ Q = 0 :=
  RH.KerrComplexTime.kerrNewman_kappa_law_iff (RH.FrobeniusAxes.holeA_pos hp c) hQ

/-! ## 5. The theorem -/

/-- **The holes of the shtuka are never flat sheets; a hole with one spin in six or more dimensions always becomes one.**
A hole whose spins are at most its horizon radius has one unstable direction, its size, in every dimension. The hole Frobenius
glues at every prime, in every even dimension `D ≥ 4`, has every spin at most `r/p` and so one unstable direction. In four
dimensions every warm hole is round, a Kerr–Newman hole is at or below the opening, and the holes of the axes of Frobenius touch it
exactly where Ramanujan's bound holds; a charge moves a pair off Frobenius and breaks its law. In `D = 2n + 2 ≥ 6` dimensions a hole
with one spin, at any mass, spun fast enough, is thinner than half its spin and unstable in a second direction. -/
theorem shtuka_holes_never_flat {p : ℕ} (hp : p.Prime) :
    (∀ (n : ℕ) (μ r : ℝ) (a : Fin n → ℝ), 0 < n → 0 < r → horizonFn μ a r = 0 → 0 < kap μ a r → (∀ i, a i ^ 2 ≤ r ^ 2) →
        unstable μ a r = 1) ∧
      (∀ c : ℕ, 0 < c → ∀ r : ℝ, 0 < r →
        horizonFn (axisMass p c r) (axisSpin p c r) r = 0 ∧ 0 < kap (axisMass p c r) (axisSpin p c r) r ∧
          (∀ k, axisSpin p c r k ^ 2 ≤ (r / p) ^ 2) ∧ unstable (axisMass p c r) (axisSpin p c r) r = 1) ∧
      (∀ (μ r : ℝ) (a : Fin 1 → ℝ), 0 < r → horizonFn μ a r = 0 → 0 < kap μ a r → a 0 ^ 2 < r ^ 2 ∧ unstable μ a r = 1) ∧
      (∀ M a Q : ℝ, 0 < M → a ^ 2 + Q ^ 2 ≤ M ^ 2 →
        a ^ 2 ≤ (M + √(M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 ∧ (a ^ 2 = (M + √(M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 ↔ Q = 0 ∧ a ^ 2 = M ^ 2)) ∧
      (∀ c j : ℕ, j ≤ c → holeA p c ^ 2 ≤ rp (holeM p c j) (holeA p c) ^ 2 ∧
        ((axisSum p c j : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (2 * c) ↔ holeA p c ^ 2 = rp (holeM p c j) (holeA p c) ^ 2)) ∧
      (∀ c j : ℕ, j ≤ c → ∀ Q : ℝ, holeA p c ^ 2 + Q ^ 2 ≤ holeM p c j ^ 2 →
        (holeM p c j + √(holeM p c j ^ 2 - holeA p c ^ 2 - Q ^ 2) = (p : ℝ) ^ (c + j) / 2 ↔ Q = 0)) ∧
      (∀ c j : ℕ, ∀ Q : ℝ, holeA p c ^ 2 + Q ^ 2 < holeM p c j ^ 2 → (knLaw (holeM p c j) (holeA p c) Q ↔ Q = 0)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ (i₀ : Fin n) (μ : ℝ), 0 < μ → ∃ B, 0 < B ∧ ∀ b, B ≤ b → ∃ r, 0 < r ∧
        horizonFn μ (Pi.single i₀ b) r = 0 ∧ 0 < kap μ (Pi.single i₀ b : Fin n → ℝ) r ∧ r < b / 2 ∧
          unstable μ (Pi.single i₀ b : Fin n → ℝ) r = 2) :=
  ⟨fun _ _ _ _ hn hr hh hκ ha => round_one hn hr hh hκ ha,
    fun c hc r hr => ⟨(RH.FrobeniusAxes.glued_axes hp.one_lt c hr).1, (RH.FrobeniusAxes.glued_axes hp.one_lt c hr).2.2.2 hc,
      fun k => (axisSpin_sq_le hp.one_lt hr k).1, frobenius_round hp.one_lt hc hr⟩,
    fun _ _ _ hr hh hκ => kerr_round hr hh hκ,
    fun _ _ _ hM h => kn_round hM h,
    fun _ _ hj => ⟨(axis_opening hp.one_lt hj).1, (axis_opening hp.one_lt hj).2.2⟩,
    fun _ _ hj _ hQ => pair_uncharged hp.one_lt hj hQ,
    fun _ _ _ hQ => pair_law hp.one_lt hQ,
    fun _ hn i₀ _ hμ => one_sheet hn i₀ hμ⟩

end RH.HoleSheet

end
