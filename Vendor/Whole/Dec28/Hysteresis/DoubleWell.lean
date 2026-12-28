import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy

/-!
# Hysteresis: the two wells of the hole's free energy, and where they sit on the spectrum

Tom, 2026-12-28: "this all seems to be a histeroris", "chase this historsis in other wireing areas".

`RH.HorizonFreeEnergy.offShell d λ ρ` is the free energy of a hole of radius `ρ` held at the temperature `λ`, in the Hecke units
of `RH.HorizonHecke` (`λ = 4πRT/(d − 2)`, `q = d/(d − 2)`), measured from thermal anti-de Sitter space, which is `0`. Its slope
is the Hecke factor `ρ^(d−3)(1 − λρ + qρ²)` (`RH.HorizonFreeEnergy.hasDerivAt_offShell`). This file reads off its shape.

**One well or two.**
* `single_well`: for `λ ≤ 2√q`, Ramanujan's bound, the free energy rises on all of `ρ > 0`: there is only thermal AdS.
* `double_well`: for `λ > 2√q` it rises up to the small hole `ρ₋`, falls to the large hole `ρ₊`, and rises after it
  (`factor_split`: the Hecke factor is `q(ρ − ρ₋)(ρ − ρ₊)`). `thermal_well`: every hole up to `ρ₋` costs free energy, so thermal
  AdS has a well of its own; `isLocalMin_large`, `isLocalMax_small`, `barrier`.
* **`bistable_iff`**: the free energy has a well at some `ρ > 0` exactly when `λ > 2√q`. **`isLocalMin_iff`**: the hole of
  radius `ρ` at its own temperature is a well exactly when `qρ² > 1`. `ramanujan_one_well`: every `λ` with `|λ| ≤ 2√q` has one well.

**Which well is lower.**
* **`metastable_iff`**, `stable_iff`, `coexistence`: the large hole lies above thermal AdS exactly when `λ < q + 1`, below it
  exactly when `λ > q + 1`, and level with it at `λ = q + 1`, where `ρ₊ = 1`.
* **`band_eq`**: the temperatures with two wells, the hole's the higher, are exactly `2√q < λ < q + 1`. Heated, thermal AdS stays
  in its well through this band; cooled, the hole stays in its well down to `2√q`, where its two horizons merge
  (`RH.HorizonHecke.hecke_eq_ramanujan_iff`). `band_width`: the band is `(√q − 1)²` wide, the gap floor of
  `RH.HorizonHecke.window_eq_gap_floor`.
* **`window_is_strip`**: at `λ = q^s + q^(1−s)` with `s > ½` the large hole is `q^(s−1)`, a well, and it is metastable exactly when
  `s < 1`. In the spectral parameter the band is `½ < s < 1`: the right half of the critical strip, the critical line being where
  the hole's well dies and the pole `s = 1` where the two wells are level.

**The corner.** `hasDerivAt_branch`: along the large hole the free energy falls at the rate `ρ₊^(d−1)/(d − 1)`, its entropy term
(`RH.HorizonFreeEnergy.offShell_mass_sub_heat_entropy`). **`latent`**, **`not_differentiableAt`**: the free energy of the lower
well, `min 0 F(ρ₊)`, has slope `0` below `q + 1` and `−1/(d − 1)` above it. The transition at Hawking and Page's point is of first
order, and its jump is the entropy term of the hole at `ρ = 1`.

**What it teaches.** The hysteresis needs `λ` in the gap between Ramanujan's bound and the trivial eigenvalue. Below the bound there
is one well, so a family of eigenvalues that satisfies Ramanujan's bound never holds a metastable hole, and the trivial eigenvalue
`q + 1` is the point of coexistence. The spectral gap `(q + 1) − 2√q` is the width of the hysteresis loop.

**Triviality check.** A function whose slope is a quadratic with two positive roots has two wells; that part is calculus. What is not
put in: that the edge where the second well appears is Ramanujan's bound and the point where the wells are level is the trivial
eigenvalue, the two ends of the spectral gap, and that the jump at the corner is the hole's area term.

What is not here: thermal AdS losing its well (the Hagedorn point, on the gauge side, `RH.HawkingPage`; joined in `Ladder.lean`);
the dynamics of the jump; holes that are not spherical.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Hysteresis

open Real Set Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy

variable {d : ℝ}

/-! ## The two holes at one temperature -/

/-- The large hole at the temperature `λ`: the larger root of `1 − λρ + qρ²`. -/
def large (d lam : ℝ) : ℝ := (lam + √(lam ^ 2 - 4 * degree d)) / (2 * degree d)

/-- The small hole at the temperature `λ`: the smaller root. -/
def small (d lam : ℝ) : ℝ := (lam - √(lam ^ 2 - 4 * degree d)) / (2 * degree d)

theorem edge_pos (hd : 2 < d) : 0 < 2 * √(degree d) := mul_pos two_pos (sqrt_pos.2 (degree_pos hd))

theorem edge_sq (hd : 2 < d) : (2 * √(degree d)) ^ 2 = 4 * degree d := by
  rw [mul_pow, sq_sqrt (degree_pos hd).le]; norm_num

theorem disc_nonneg (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : 0 ≤ lam ^ 2 - 4 * degree d := by
  have h0 := edge_pos hd
  have e := edge_sq hd
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ lam + 2 * √(degree d))]

theorem disc_pos (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) : 0 < lam ^ 2 - 4 * degree d := by
  have h0 := edge_pos hd
  have e := edge_sq hd
  nlinarith [mul_pos (sub_pos.2 hl) (by linarith : 0 < lam + 2 * √(degree d))]

/-- **The Hecke factor splits over the two holes**: `1 − λρ + qρ² = q(ρ − ρ₋)(ρ − ρ₊)`. -/
theorem factor_split (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) (ρ : ℝ) :
    1 - lam * ρ + degree d * ρ ^ 2 = degree d * (ρ - small d lam) * (ρ - large d lam) := by
  have hq := (degree_pos hd).ne'
  have hr := sq_sqrt (disc_nonneg hd hl)
  unfold small large
  generalize √(lam ^ 2 - 4 * degree d) = r at hr ⊢
  field_simp
  linear_combination hr

theorem small_mul_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    degree d * (small d lam * large d lam) = 1 := by
  have hq := (degree_pos hd).ne'
  have hr := sq_sqrt (disc_nonneg hd hl)
  unfold small large
  generalize √(lam ^ 2 - 4 * degree d) = r at hr ⊢
  field_simp
  linear_combination (-1 : ℝ) * hr

theorem large_pos (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : 0 < large d lam := by
  have hlam : 0 < lam := (edge_pos hd).trans_le hl
  have hr := sqrt_nonneg (lam ^ 2 - 4 * degree d)
  exact div_pos (by linarith) (mul_pos two_pos (degree_pos hd))

theorem small_pos (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : 0 < small d lam := by
  have hq := degree_pos hd
  have hlam : 0 < lam := (edge_pos hd).trans_le hl
  have hr0 := sqrt_nonneg (lam ^ 2 - 4 * degree d)
  have hr := sq_sqrt (disc_nonneg hd hl)
  have h : √(lam ^ 2 - 4 * degree d) < lam := by nlinarith
  exact div_pos (by linarith) (mul_pos two_pos hq)

theorem small_le_large (hd : 2 < d) (lam : ℝ) : small d lam ≤ large d lam := by
  have hr := sqrt_nonneg (lam ^ 2 - 4 * degree d)
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos two_pos (degree_pos hd)).le

theorem small_lt_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) : small d lam < large d lam := by
  have hr := sqrt_pos.2 (disc_pos hd hl)
  exact div_lt_div_of_pos_right (by linarith) (mul_pos two_pos (degree_pos hd))

/-- The large hole is the horizon at the temperature `λ`: `hecke d ρ₊ = λ`. -/
theorem hecke_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : hecke d (large d lam) = lam := by
  have h0 := (large_pos hd hl).ne'
  have e := factor_split hd hl (large d lam)
  rw [sub_self, mul_zero, factor_eq hd h0] at e
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · exact absurd h h0

theorem hecke_small (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : hecke d (small d lam) = lam := by
  have h0 := (small_pos hd hl).ne'
  have e := factor_split hd hl (small d lam)
  rw [sub_self, mul_zero, zero_mul, factor_eq hd h0] at e
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · exact absurd h h0

/-- A hole with `qρ² ≥ 1` is the large hole of its own temperature. -/
theorem large_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) (h : 1 ≤ degree d * ρ ^ 2) : large d (hecke d ρ) = ρ := by
  have hq := (degree_pos hd).ne'
  rw [large, hecke_eq hd hρ.ne']
  have e : (degree d * ρ + 1 / ρ) ^ 2 - 4 * degree d = (degree d * ρ - 1 / ρ) ^ 2 := by field_simp; ring
  have hnn : 0 ≤ degree d * ρ - 1 / ρ := by
    rw [sub_nonneg, div_le_iff₀ hρ]; nlinarith
  rw [e, sqrt_sq hnn]
  field_simp
  ring

/-- A hole with `qρ² ≤ 1` is the small hole of its own temperature. -/
theorem small_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) (h : degree d * ρ ^ 2 ≤ 1) : small d (hecke d ρ) = ρ := by
  have hq := (degree_pos hd).ne'
  rw [small, hecke_eq hd hρ.ne']
  have e : (degree d * ρ + 1 / ρ) ^ 2 - 4 * degree d = (1 / ρ - degree d * ρ) ^ 2 := by field_simp; ring
  have hnn : 0 ≤ 1 / ρ - degree d * ρ := by
    rw [sub_nonneg, le_div_iff₀ hρ]; nlinarith
  rw [e, sqrt_sq hnn]
  field_simp
  ring

/-- Off `ρ = 1/√q` the temperature of a hole is above Ramanujan's bound. -/
theorem edge_lt_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) (h : degree d * ρ ^ 2 ≠ 1) : 2 * √(degree d) < hecke d ρ := by
  have hss := sq_sqrt (degree_pos hd).le
  have e := hecke_sub_ramanujan hd hρ.ne'
  have h1 : √(degree d) * ρ - 1 ≠ 0 := by
    intro h0
    apply h
    have : √(degree d) * ρ = 1 := by linarith
    calc degree d * ρ ^ 2 = (√(degree d) * ρ) ^ 2 := by rw [mul_pow, hss]
      _ = 1 := by rw [this]; norm_num
  have : 0 < (√(degree d) * ρ - 1) ^ 2 / ρ := div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))) hρ
  linarith

/-! ## The shape of the free energy -/

theorem continuousOn_offShell (hd : 2 < d) (lam : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) : ContinuousOn (offShell d lam) s :=
  fun _ hx => (hasDerivAt_offShell hd lam (hs hx)).continuousAt.continuousWithinAt

theorem deriv_pos_of (hd : 2 < d) {lam ρ : ℝ} (hρ : 0 < ρ) (h : 0 < 1 - lam * ρ + degree d * ρ ^ 2) :
    0 < deriv (offShell d lam) ρ := by
  rw [(hasDerivAt_offShell hd lam hρ).deriv]
  exact mul_pos (rpow_pos_of_pos hρ _) h

theorem deriv_neg_of (hd : 2 < d) {lam ρ : ℝ} (hρ : 0 < ρ) (h : 1 - lam * ρ + degree d * ρ ^ 2 < 0) :
    deriv (offShell d lam) ρ < 0 := by
  rw [(hasDerivAt_offShell hd lam hρ).deriv]
  exact mul_neg_of_pos_of_neg (rpow_pos_of_pos hρ _) h

/-- **One well**: at or below Ramanujan's bound the free energy rises strictly on `ρ > 0`. -/
theorem single_well (hd : 2 < d) {lam : ℝ} (hl : lam ≤ 2 * √(degree d)) : StrictMonoOn (offShell d lam) (Ioi 0) := by
  have hq := degree_pos hd
  have hs := sqrt_pos.2 hq
  have hss : √(degree d) ^ 2 = degree d := sq_sqrt hq.le
  have ha0 : 0 < 1 / √(degree d) := by positivity
  have key : ∀ ρ, 0 < ρ → ρ ≠ 1 / √(degree d) → 0 < 1 - lam * ρ + degree d * ρ ^ 2 := by
    intro ρ hρ hne
    have h1 : 1 - √(degree d) * ρ ≠ 0 := by
      intro h0; apply hne; field_simp; linarith
    have e : 1 - lam * ρ + degree d * ρ ^ 2 = (1 - √(degree d) * ρ) ^ 2 + (2 * √(degree d) - lam) * ρ := by
      linear_combination (-ρ ^ 2) * hss
    rw [e]
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))) (mul_nonneg (sub_nonneg.2 hl) hρ.le)
  have m1 : StrictMonoOn (offShell d lam) (Ioc 0 (1 / √(degree d))) :=
    strictMonoOn_of_deriv_pos (convex_Ioc _ _) (continuousOn_offShell hd lam fun x hx => hx.1) fun x hx => by
      rw [interior_Ioc] at hx
      exact deriv_pos_of hd hx.1 (key x hx.1 hx.2.ne)
  have m2 : StrictMonoOn (offShell d lam) (Ici (1 / √(degree d))) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_offShell hd lam fun x hx => lt_of_lt_of_le ha0 hx) fun x hx => by
      rw [interior_Ici] at hx
      have hx' : 1 / √(degree d) < x := hx
      exact deriv_pos_of hd (ha0.trans hx') (key x (ha0.trans hx') hx'.ne')
  rw [← Ioc_union_Ici_eq_Ioi ha0]
  exact m1.union m2 (isGreatest_Ioc ha0) isLeast_Ici

/-- **Two wells**: above Ramanujan's bound the free energy rises to the small hole, falls to the large one, and rises after it. -/
theorem double_well (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) :
    StrictMonoOn (offShell d lam) (Ioc 0 (small d lam)) ∧ StrictAntiOn (offShell d lam) (Icc (small d lam) (large d lam)) ∧
      StrictMonoOn (offShell d lam) (Ici (large d lam)) := by
  have hq := degree_pos hd
  have hs0 := small_pos hd hl.le
  have hsl := small_lt_large hd hl
  have hl0 := hs0.trans hsl
  have F := factor_split hd hl.le
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioc _ _) (continuousOn_offShell hd lam fun x hx => hx.1) fun x hx => ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_offShell hd lam fun x hx => hs0.trans_le hx.1) fun x hx => ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_offShell hd lam fun x hx => hl0.trans_le hx) fun x hx => ?_⟩
  · rw [interior_Ioc] at hx
    refine deriv_pos_of hd hx.1 ?_
    rw [F x]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hq (by linarith [hx.2])) (by linarith [hx.2])
  · rw [interior_Icc] at hx
    refine deriv_neg_of hd (hs0.trans hx.1) ?_
    rw [F x]
    exact mul_neg_of_pos_of_neg (mul_pos hq (by linarith [hx.1])) (by linarith [hx.2])
  · rw [interior_Ici] at hx
    have hx' : large d lam < x := hx
    refine deriv_pos_of hd (hl0.trans hx') ?_
    rw [F x]
    exact mul_pos (mul_pos hq (by linarith)) (by linarith)

/-- **Thermal AdS has its own well**: every hole up to the small one costs free energy. -/
theorem thermal_well (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 (small d lam)) :
    0 < offShell d lam ρ := by
  have hlam : 0 < lam := (edge_pos hd).trans hl
  have hd2 : 0 < d - 2 := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have near : ∀ x, 0 < x → x < (d - 1) / ((d - 2) * lam) → 0 < offShell d lam x := by
    intro x hx hxs
    have hp := rpow_pos_of_pos hx (d - 2)
    have hlx : x * ((d - 2) * lam) < d - 1 := (lt_div_iff₀ (by positivity)).1 hxs
    have key : lam * x / (d - 1) < 1 / (d - 2) := by
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
    have k2 : 1 / (d - 2) ≤ (1 + x ^ 2) / (d - 2) := div_le_div_of_nonneg_right (by nlinarith) hd2.le
    unfold offShell
    rw [rpow_eq_mul_sq hx d, rpow_sub_one_eq hx d]
    have e : (x ^ (d - 2) + x ^ (d - 2) * x ^ 2) / (d - 2) - lam * (x ^ (d - 2) * x) / (d - 1) =
        x ^ (d - 2) * ((1 + x ^ 2) / (d - 2) - lam * x / (d - 1)) := by ring
    rw [e]
    exact mul_pos hp (by linarith)
  by_contra hneg
  push Not at hneg
  have hc : 0 < (d - 1) / (2 * ((d - 2) * lam)) := by positivity
  have hx0 : 0 < min (ρ / 2) ((d - 1) / (2 * ((d - 2) * lam))) := lt_min (by linarith [hρ.1]) hc
  have hxρ : min (ρ / 2) ((d - 1) / (2 * ((d - 2) * lam))) < ρ := (min_le_left _ _).trans_lt (by linarith [hρ.1])
  have hxs : min (ρ / 2) ((d - 1) / (2 * ((d - 2) * lam))) < (d - 1) / ((d - 2) * lam) := by
    refine (min_le_right _ _).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hd1 (mul_pos hd2 hlam)]
  have m := (double_well hd hl).1 ⟨hx0, hxρ.le.trans hρ.2⟩ hρ hxρ
  linarith [near _ hx0 hxs]

theorem isLocalMin_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) : IsLocalMin (offShell d lam) (large d lam) := by
  obtain ⟨-, h2, h3⟩ := double_well hd hl
  have hsl := small_lt_large hd hl
  filter_upwards [Ioi_mem_nhds hsl] with y hy
  rcases le_total y (large d lam) with h | h
  · exact h2.antitoneOn ⟨le_of_lt hy, h⟩ ⟨hsl.le, le_rfl⟩ h
  · exact h3.monotoneOn (le_refl (large d lam)) h h

theorem isLocalMax_small (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) : IsLocalMax (offShell d lam) (small d lam) := by
  obtain ⟨h1, h2, -⟩ := double_well hd hl
  have hs0 := small_pos hd hl.le
  have hsl := small_lt_large hd hl
  filter_upwards [Ioo_mem_nhds hs0 hsl] with y hy
  rcases le_total y (small d lam) with h | h
  · exact h1.monotoneOn ⟨hy.1, h⟩ ⟨hs0, le_rfl⟩ h
  · exact h2.antitoneOn ⟨le_rfl, hsl.le⟩ ⟨h, hy.2.le⟩ h

/-- **The barrier**: the small hole lies above both wells. -/
theorem barrier (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) :
    0 < offShell d lam (small d lam) ∧ offShell d lam (large d lam) < offShell d lam (small d lam) :=
  ⟨thermal_well hd hl ⟨small_pos hd hl.le, le_rfl⟩,
    (double_well hd hl).2.1 ⟨le_rfl, (small_lt_large hd hl).le⟩ ⟨(small_lt_large hd hl).le, le_rfl⟩ (small_lt_large hd hl)⟩

theorem not_isLocalMin_of_strictMonoOn {f : ℝ → ℝ} {a b ρ : ℝ} (hf : StrictMonoOn f (Ioc a b)) (hρ : ρ ∈ Ioc a b) :
    ¬IsLocalMin f ρ := by
  intro h
  have h1 : ∀ᶠ y in 𝓝[<] ρ, f ρ ≤ f y := h.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ y in 𝓝[<] ρ, y ∈ Ioo a ρ := Ioo_mem_nhdsLT hρ.1
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  have := hf ⟨hy2.1, hy2.2.le.trans hρ.2⟩ hρ hy2.2
  linarith

/-- **Two wells exactly above Ramanujan's bound.** -/
theorem bistable_iff (hd : 2 < d) {lam : ℝ} : (∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d lam) ρ) ↔ 2 * √(degree d) < lam := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    by_contra hl
    push Not at hl
    exact not_isLocalMin_of_strictMonoOn ((single_well hd hl).mono Ioc_subset_Ioi_self) ⟨hρ, le_rfl⟩ h
  · intro hl
    exact ⟨large d lam, large_pos hd hl.le, isLocalMin_large hd hl⟩

/-- **Ramanujan's bound leaves one well.** -/
theorem ramanujan_one_well (hd : 2 < d) {lam : ℝ} (hR : |lam| ≤ 2 * √(degree d)) :
    ¬∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d lam) ρ := by
  rw [bistable_iff hd]
  push Not
  exact (le_abs_self lam).trans hR

/-- **A hole at its own temperature is a well exactly when `qρ² > 1`.** -/
theorem isLocalMin_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalMin (offShell d (hecke d ρ)) ρ ↔ 1 < degree d * ρ ^ 2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases le_or_gt (hecke d ρ) (2 * √(degree d)) with h1 | h1
    · exact not_isLocalMin_of_strictMonoOn ((single_well hd h1).mono Ioc_subset_Ioi_self) ⟨hρ, le_rfl⟩ h
    · have m := (double_well hd h1).1
      rw [small_hecke hd hρ hc] at m
      exact not_isLocalMin_of_strictMonoOn m ⟨hρ, le_rfl⟩ h
  · intro h
    have := isLocalMin_large hd (edge_lt_hecke hd hρ h.ne')
    rwa [large_hecke hd hρ h.le] at this

/-! ## Which well is lower -/

theorem freeEnergy_pos_iff {ρ : ℝ} (hρ : 0 < ρ) : 0 < freeEnergy d ρ ↔ ρ < 1 := by
  have hp := rpow_pos_of_pos hρ (d - 2)
  unfold freeEnergy
  rw [mul_pos_iff_of_pos_left hp]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem freeEnergy_nonneg_iff {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ freeEnergy d ρ ↔ ρ ≤ 1 := by
  have hp := rpow_pos_of_pos hρ (d - 2)
  unfold freeEnergy
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have : 1 - ρ ^ 2 < 0 := by nlinarith
    linarith [mul_neg_of_pos_of_neg hp this]
  · intro h; exact mul_nonneg hp.le (by nlinarith)

theorem offShell_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    offShell d lam (large d lam) = freeEnergy d (large d lam) / ((d - 1) * (d - 2)) := by
  have h := offShell_hecke hd (large_pos hd hl)
  rwa [hecke_large hd hl] at h

theorem one_lt_degree_mul_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : 1 < degree d * large d lam := by
  have hq := one_lt_degree hd
  have hl0 := large_pos hd hl
  have hs0 := small_pos hd hl
  have hsl := small_le_large hd lam
  have hp := small_mul_large hd hl
  have hql2 : 1 ≤ degree d * large d lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsl (mul_nonneg (degree_pos hd).le hl0.le)]
  by_contra h
  push Not at h
  have h1 : large d lam < 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h hl0.le]

/-- The large hole's distance from `1` and the temperature's distance from `q + 1` have one sign. -/
theorem sub_photon_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    lam - (degree d + 1) = (degree d * large d lam - 1) * (large d lam - 1) / large d lam := by
  have e := hecke_sub_photon hd (large_pos hd hl).ne'
  rwa [hecke_large hd hl, hecke_one hd] at e

theorem large_lt_one_iff (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : large d lam < 1 ↔ lam < degree d + 1 := by
  have e := sub_photon_large hd hl
  have hq := one_lt_degree_mul_large hd hl
  have hl0 := large_pos hd hl
  constructor
  · intro h
    have : (degree d * large d lam - 1) * (large d lam - 1) / large d lam < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hl0
    linarith
  · intro h
    by_contra h1
    push Not at h1
    have : 0 ≤ (degree d * large d lam - 1) * (large d lam - 1) / large d lam :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hl0.le
    linarith

theorem large_le_one_iff (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) : large d lam ≤ 1 ↔ lam ≤ degree d + 1 := by
  have e := sub_photon_large hd hl
  have hq := one_lt_degree_mul_large hd hl
  have hl0 := large_pos hd hl
  constructor
  · intro h
    have : (degree d * large d lam - 1) * (large d lam - 1) / large d lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hl0.le
    linarith
  · intro h
    by_contra h1
    push Not at h1
    have : 0 < (degree d * large d lam - 1) * (large d lam - 1) / large d lam :=
      div_pos (mul_pos (by linarith) (by linarith)) hl0
    linarith

theorem dd_pos (hd : 2 < d) : 0 < (d - 1) * (d - 2) := mul_pos (by linarith) (by linarith)

/-- **The large hole is metastable exactly below `q + 1`**: it lies above thermal AdS. -/
theorem metastable_iff (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    0 < offShell d lam (large d lam) ↔ lam < degree d + 1 := by
  rw [offShell_large hd hl, div_pos_iff_of_pos_right (dd_pos hd), freeEnergy_pos_iff (large_pos hd hl),
    large_lt_one_iff hd hl]

theorem branch_nonneg_iff (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    0 ≤ offShell d lam (large d lam) ↔ lam ≤ degree d + 1 := by
  rw [offShell_large hd hl, div_nonneg_iff]
  have h := dd_pos hd
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact (large_le_one_iff hd hl).1 ((freeEnergy_nonneg_iff (large_pos hd hl)).1 h1)
    · linarith
  · intro h1
    exact Or.inl ⟨(freeEnergy_nonneg_iff (large_pos hd hl)).2 ((large_le_one_iff hd hl).2 h1), h.le⟩

/-- **The large hole is the stable phase exactly above `q + 1`.** -/
theorem stable_iff (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) ≤ lam) :
    offShell d lam (large d lam) < 0 ↔ degree d + 1 < lam := by
  rw [← not_le, branch_nonneg_iff hd hl, not_le]

theorem large_photon (hd : 2 < d) : large d (degree d + 1) = 1 := by
  have h := large_hecke hd one_pos (by rw [one_pow, mul_one]; exact (one_lt_degree hd).le)
  rwa [hecke_one hd] at h

theorem edge_lt_photon (hd : 2 < d) : 2 * √(degree d) < degree d + 1 := by
  have h := edge_lt_hecke hd one_pos (by rw [one_pow, mul_one]; exact (one_lt_degree hd).ne')
  rwa [hecke_one hd] at h

/-- **Coexistence at the trivial eigenvalue**: at `λ = q + 1` the large hole is `ρ = 1` and its well is level with thermal AdS. -/
theorem coexistence (hd : 2 < d) : large d (degree d + 1) = 1 ∧ offShell d (degree d + 1) (large d (degree d + 1)) = 0 := by
  refine ⟨large_photon hd, ?_⟩
  rw [large_photon hd]
  exact (offShell_photon_eq_zero_iff hd one_pos).2 rfl

/-- **The hysteresis band**: two wells, the hole's the higher, exactly for `2√q < λ < q + 1`. -/
theorem band_eq (hd : 2 < d) :
    {lam | (∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d lam) ρ) ∧ 0 < offShell d lam (large d lam)} =
      Ioo (2 * √(degree d)) (degree d + 1) := by
  ext lam
  simp only [mem_ofPred_eq, mem_Ioo, bistable_iff hd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (metastable_iff hd h1.le).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (metastable_iff hd h1.le).2 h2⟩

/-- **Its width is the gap floor** `(√q − 1)²`. -/
theorem band_width (hd : 2 < d) : degree d + 1 - 2 * √(degree d) = (√(degree d) - 1) ^ 2 := by
  have h := window_eq_gap_floor hd
  rwa [hecke_one hd, hecke_min hd] at h

/-- **The band is the right half of the critical strip**: at `λ = q^s + q^(1−s)`, `s > ½`, the large hole is `q^(s−1)`, it is a
well, and it is metastable exactly when `s < 1`. -/
theorem window_is_strip (hd : 2 < d) {s : ℝ} (hs : 1 / 2 < s) :
    large d (degree d ^ s + degree d ^ (1 - s)) = degree d ^ (s - 1) ∧
      IsLocalMin (offShell d (degree d ^ s + degree d ^ (1 - s))) (degree d ^ (s - 1)) ∧
      (0 < offShell d (degree d ^ s + degree d ^ (1 - s)) (degree d ^ (s - 1)) ↔ s < 1) := by
  have hq := one_lt_degree hd
  have hq0 := degree_pos hd
  have hρ : 0 < degree d ^ (s - 1) := rpow_pos_of_pos hq0 _
  have hqρ : 1 < degree d * (degree d ^ (s - 1)) ^ 2 := by
    have e : degree d * (degree d ^ (s - 1)) ^ 2 = degree d ^ (2 * s - 1) := by
      rw [← rpow_natCast, ← rpow_mul hq0.le, show 2 * s - 1 = 1 + (s - 1) * ((2 : ℕ) : ℝ) by push_cast; ring,
        rpow_add hq0, rpow_one]
    rw [e]
    exact one_lt_rpow hq (by linarith)
  rw [← hecke_spectral hd s]
  refine ⟨large_hecke hd hρ hqρ.le, (isLocalMin_iff hd hρ).2 hqρ, ?_⟩
  rw [offShell_hecke hd hρ, div_pos_iff_of_pos_right (dd_pos hd), freeEnergy_pos_iff hρ]
  constructor
  · intro h
    by_contra h1
    push Not at h1
    linarith [one_le_rpow hq.le (by linarith : (0 : ℝ) ≤ s - 1)]
  · intro h
    exact rpow_lt_one_of_one_lt_of_neg hq (by linarith)

/-! ## The corner at Hawking and Page's point -/

/-- The free energy along the large hole. -/
def branch (d lam : ℝ) : ℝ := offShell d lam (large d lam)

/-- The free energy of the lower well: thermal AdS (`0`) or the large hole. -/
def lower (d lam : ℝ) : ℝ := min 0 (branch d lam)

theorem hasDerivAt_large (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) :
    HasDerivAt (large d) ((1 + 2 * lam / (2 * √(lam ^ 2 - 4 * degree d))) / (2 * degree d)) lam := by
  have hD := disc_pos hd hl
  have h1 : HasDerivAt (fun x => x ^ 2 - 4 * degree d) (2 * lam) lam := by
    simpa using (hasDerivAt_pow 2 lam).sub_const (4 * degree d)
  have h2 := h1.sqrt hD.ne'
  exact ((hasDerivAt_id lam).add h2).div_const (2 * degree d)

/-- **Along the large hole the free energy falls at the rate of its entropy term** `ρ₊^(d−1)/(d − 1)`. -/
theorem hasDerivAt_branch (hd : 2 < d) {lam : ℝ} (hl : 2 * √(degree d) < lam) :
    HasDerivAt (branch d) (-(large d lam ^ (d - 1) / (d - 1))) lam := by
  have hL0 : 0 < large d lam := large_pos hd hl.le
  have hL := hasDerivAt_large hd hl
  have hA := ((hasDerivAt_rpow_const (x := large d lam) (p := d - 2) (Or.inl hL0.ne')).add
    (hasDerivAt_rpow_const (x := large d lam) (p := d) (Or.inl hL0.ne'))).div_const (d - 2)
  have hB := (hasDerivAt_rpow_const (x := large d lam) (p := d - 1) (Or.inl hL0.ne')).div_const (d - 1)
  have hF := hA.sub (hB.const_mul lam)
  have hF' : HasDerivAt (offShell d lam) (((d - 2) * large d lam ^ (d - 2 - 1) + d * large d lam ^ (d - 1)) / (d - 2) -
      lam * ((d - 1) * large d lam ^ (d - 1 - 1) / (d - 1))) (large d lam) :=
    hF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => by
      simp only [Pi.sub_apply, Pi.add_apply]
      unfold offShell
      ring)
  have h0 := hF'.unique (hasDerivAt_offShell hd lam hL0)
  rw [factor_split hd hl.le, sub_self, mul_zero, mul_zero] at h0
  have hcomp := (hA.comp lam hL).sub ((hasDerivAt_id lam).mul (hB.comp lam hL))
  have hb : HasDerivAt (branch d) _ lam := hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [branch, offShell, Function.comp, id, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring)
  refine hb.congr_deriv ?_
  simp only [Function.comp, id]
  linear_combination ((1 + 2 * lam / (2 * √(lam ^ 2 - 4 * degree d))) / (2 * degree d)) * h0

/-- **The transition at Hawking and Page's point is of first order**: the free energy of the lower well has slope `0` from below
`q + 1` and `−1/(d − 1)` from above. -/
theorem latent (hd : 2 < d) :
    HasDerivWithinAt (lower d) 0 (Iic (degree d + 1)) (degree d + 1) ∧
      HasDerivWithinAt (lower d) (-(1 / (d - 1))) (Ici (degree d + 1)) (degree d + 1) := by
  have hedge := edge_lt_photon hd
  have hnear : Ioi (2 * √(degree d)) ∈ 𝓝 (degree d + 1) := Ioi_mem_nhds hedge
  have hb0 : branch d (degree d + 1) = 0 := (coexistence hd).2
  have hval : lower d (degree d + 1) = 0 := by simp [lower, hb0]
  constructor
  · refine (hasDerivWithinAt_const (degree d + 1) (Iic (degree d + 1)) (0 : ℝ)).congr_of_eventuallyEq ?_ hval
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with x hx1 hx2
    exact min_eq_left ((branch_nonneg_iff hd (le_of_lt hx1)).2 hx2)
  · have hb := (hasDerivAt_branch hd hedge).hasDerivWithinAt (s := Ici (degree d + 1))
    rw [large_photon hd, one_rpow] at hb
    refine hb.congr_of_eventuallyEq ?_ (by rw [hval, hb0])
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with x hx1 hx2
    refine min_eq_right ?_
    have hx1' : 2 * √(degree d) ≤ x := le_of_lt hx1
    rcases eq_or_lt_of_le (show degree d + 1 ≤ x from hx2) with h | h
    · rw [← h, hb0]
    · exact ((stable_iff hd hx1').2 h).le

/-- **The free energy has a corner at Hawking and Page's point.** -/
theorem not_differentiableAt (hd : 2 < d) : ¬DifferentiableAt ℝ (lower d) (degree d + 1) := by
  intro h
  obtain ⟨h1, h2⟩ := latent hd
  have e1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic _) h.hasDerivAt.hasDerivWithinAt h1
  have e2 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici _) h.hasDerivAt.hasDerivWithinAt h2
  have : 0 < 1 / (d - 1) := one_div_pos.2 (by linarith)
  linarith

end RH.Hysteresis
