import Vendor.Whole.Dec27.DefectClimb.Climb
import Vendor.Whole.Dec25.FixedBox.MassLaw
import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Vendor.Whole.Nov18.H4Fold.H4Fold

/-!
# The first angle is the ratio of the two ends of the scale, and it is a temperature

Tom, 2026-12-27: "shouldn;t it be the strong and weak coupling the mnium tempertuate maybe the IR/UV difference"; "Write it in Lean", "Prove the angle, hole temperature and floor_iff_two_pow join;
OneStepAbove stays a hypothesis".

`Climb.lean` left open what sets the angle a small hole starts with. Gluing doubles it, so it is `c / 2^K`: `c` the angle at the strong end, `K` the number of doublings between the weak end and the strong
end. The tree counts them: `RH.WeakCoupling.blockSteps`, the steps of the blocking flow from Wilson's weight at `β` to the region where the gap is proved.

**What the tree had**, used by name: the hole's surface gravity `kp`; the rungs' temperature `HawkingRungs.kap` and its two partners at one temperature (`kap_dual`, `ads_pair`), the least temperature of the
anti-de Sitter hole (`ads_min`), `kap_eq_ads`; `RH.FixedBox.floor_iff_two_pow`, `MassesExist`, `WilsonFloor`; `OneStepAbove` and `OneStepAbove.even`; `blocked_uniformGapW`.

**The angle is a temperature.**
* **`temperature_eq`**: `2a κ₊ = tanh x · e^{−x}`, `x` the angle, `a` the spin; Hawking's temperature is `κ₊/2π`. **`cold_iff`**: it is zero exactly for the extremal hole.
* **`temperature_between`**: `x e^{−3x} ≤ 2a κ₊ ≤ x`. For a small hole the angle and the temperature are one number.
* **`hottest_golden`**: at a fixed spin the hottest hole has `r₊/r₋ = φ³`, with `(2a κ₊)² = φ⁻⁵`.

**The first angle.**
* `firstAngle c`: `c / 2^K`. **`climb_to_strong`**: from it, `K` gluings reach the angle `c`. **`first_temperature`**: the temperature of the hole it starts from is `2^{−K}` times a number between `c e^{−3c}` and `c`:
  the two ends of the scale, as a ratio of temperatures.
* **`floor_iff_first_angle`**, **`floor_iff_temperature`**: with the mass at the strong end between two positive constants, Wilson's mass keeps a fixed share of the strong end's exactly when it is at least the first
  angle of some `c`, and exactly when it is at least the temperature of the hole with that angle.

**With the one hypothesis.**
* **`ratio_of_oneStep`**: from `OneStepAbove` alone: at every `β ≥ β₀` the fine lattice's transfer operator loses at least `κ` times a first angle per step, uniformly in the volume. Here `c` may depend on `β`.
* **`first_angle_of_oneStep`**: from `OneStepAbove`, and that the masses exist and are bounded at the strong end (`MassesExist` and `hE`, both hypotheses): one `c` for all `β ≥ β₀`, with the first angle and
  the hole's temperature below Wilson's mass.

**The two ends as two holes.**
* `rung_ads`: the rung with the defect `d` has the temperature of the anti-de Sitter hole of radius `d`. **`partners`**: the defects `d` and `1/(2d)` have one temperature, a small hole and a large one.
  **`least_temperature`**: the two meet at `d = 1/√2`, the least temperature there is, `√2/π`, and one of them is below it when the other is above.

**What is not here.** `OneStepAbove`, `MassesExist` and the bounds at the strong end are not proved. `K` counts Migdal–Kadanoff doublings, and `2^K` lattice steps are not a physical length: with the count `32β/C` of the hand
expansion they outgrow every physical length (`RH.YmChainJoins.blocked_length_unbounded`, by 3 per cent in the exponent). So the first angle is a floor for the lattice theory at each coupling and not yet for the continuum
limit. The tree's proved bound on `K`, `blockSteps_le`, is from above and far from sharp. That the small and the large partner are the weak and the strong end of the glue field is a reading. The codes and the words are in
`CodeWords.lean`.

**Triviality check.** `floor_iff_first_angle` is `floor_iff_two_pow` with a name on its right side. `floor_iff_temperature` adds `temperature_between`, which is what makes a temperature of it. `ratio_of_oneStep` is
`blockRateAbove_of_oneStep` applied to `blocked_uniformGapW`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open RH.KerrComplexTime Real
open RH.WeakCoupling RH.TransferOperator RH.HurwitzGauge RH.FixedBox

/-! ### The angle is a temperature -/

section Temperature

variable {M a : ℝ}

/-- **The hole's temperature from its angle**: `2a κ₊ = tanh x · e^{−x}`. -/
theorem temperature_eq (h : a ≤ M) (ha : 0 < a) : 2 * a * kp M a = tanh (off M a) * exp (-off M a) := by
  have hd := defect_eq h ha
  have hm := mass_eq h ha
  have h2 := rp_sq_add h ha.le
  have h1 := (horizons_exp h ha).1
  rw [defect] at hd
  have hc := cosh_pos (off M a)
  have he := exp_pos (off M a)
  rw [kp, h2, hd, h1, tanh_eq_sinh_div_cosh, exp_neg]
  generalize off M a = x at *
  rw [hm]; field_simp

/-- The same with one exponential: `(1 − e^{−2x})/(2 cosh x)`. -/
theorem temperature_eq' (h : a ≤ M) (ha : 0 < a) : 2 * a * kp M a = (1 - exp (-(2 * off M a))) / (2 * cosh (off M a)) := by
  rw [temperature_eq h ha, tanh_eq_sinh_div_cosh, sinh_eq]
  generalize off M a = x
  have hc := cosh_pos x
  have e : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
  have e1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  rw [e]; field_simp; linear_combination e1

/-- **Below and above by the angle**: for a small hole the two are one number. -/
theorem temperature_between (h : a ≤ M) (ha : 0 < a) : off M a * exp (-(3 * off M a)) ≤ 2 * a * kp M a ∧ 2 * a * kp M a ≤ off M a := by
  have hx := off_nonneg h ha
  rw [temperature_eq' h ha]
  generalize off M a = x at *
  have hc1 := one_le_cosh x
  have hc : 0 < 2 * cosh x := by linarith
  have hce : cosh x ≤ exp x := by rw [cosh_eq]; linarith [exp_le_exp.2 (by linarith : -x ≤ x)]
  constructor
  · rw [le_div_iff₀ hc]
    have h1 : 2 * x ≤ exp (2 * x) - 1 := by linarith [add_one_le_exp (2 * x)]
    have e1 : exp (2 * x) * exp (-(2 * x)) = 1 := by rw [← exp_add]; simp
    have e2 : exp (-(3 * x)) * exp x = exp (-(2 * x)) := by rw [← exp_add]; congr 1; ring
    calc x * exp (-(3 * x)) * (2 * cosh x) ≤ x * exp (-(3 * x)) * (2 * exp x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * x * exp (-(2 * x)) := by rw [← e2]; ring
      _ ≤ (exp (2 * x) - 1) * exp (-(2 * x)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 1 - exp (-(2 * x)) := by linear_combination e1
  · rw [div_le_iff₀ hc]
    have h1 : 1 - exp (-(2 * x)) ≤ 2 * x := by linarith [add_one_le_exp (-(2 * x))]
    nlinarith

/-- **Cold exactly when extremal.** -/
theorem cold_iff (h : a ≤ M) (ha : 0 < a) : kp M a = 0 ↔ a = M := by
  rw [← (defect_zero_iff h ha).2]
  obtain ⟨h1, h2⟩ := temperature_between h ha
  have hx := off_nonneg h ha
  constructor
  · intro e
    rw [e, mul_zero] at h1
    have := exp_pos (-(3 * off M a))
    nlinarith
  · intro e
    rw [e] at h1 h2
    have : 2 * a * kp M a = 0 := le_antisymm h2 (by simpa using h1)
    exact (mul_eq_zero.1 this).resolve_left (by positivity)

open scoped goldenRatio in
/-- **The hottest hole at a fixed spin is golden**: `(2a κ₊)² ≤ φ⁻⁵`, with equality exactly at `r₊/r₋ = φ³`. -/
theorem hottest_golden (h : a ≤ M) (ha : 0 < a) :
    (2 * a * kp M a) ^ 2 ≤ φ⁻¹ ^ 5 ∧ ((2 * a * kp M a) ^ 2 = φ⁻¹ ^ 5 ↔ rm M a / rp M a = φ⁻¹ ^ 3) := by
  obtain ⟨h1, h2⟩ := horizons_exp h ha
  have hv : rm M a / rp M a = exp (-off M a) ^ 2 := by
    rw [h1, h2, mul_div_mul_left _ _ ha.ne', ← exp_sub, ← exp_nat_mul]; congr 1; push_cast; ring
  have hx := off_nonneg h ha
  rw [hv, temperature_eq h ha, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  generalize off M a = x at *
  have hw := exp_pos (-x)
  have hw1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e : exp x = (exp (-x))⁻¹ := by rw [exp_neg, inv_inv]
  rw [e]
  generalize exp (-x) = w at *
  have hp : (φ⁻¹ : ℝ) ^ 2 + φ⁻¹ - 1 = 0 := by
    have hs := goldenRatio_sq
    have h1 : φ⁻¹ = φ - 1 := RH.Connect.H4Fold.inv_gold_eq
    rw [h1]; linear_combination hs
  have hp0 : 0 < φ⁻¹ := inv_pos.2 goldenRatio_pos
  generalize φ⁻¹ = p at *
  have h3 : p ^ 3 = 2 * p - 1 := by linear_combination (p - 1) * hp
  have h5 : p ^ 5 = 5 * p - 3 := by linear_combination (p ^ 3 - p ^ 2 + 2 * p - 3) * hp
  have hden : 0 < 1 + w ^ 2 := by positivity
  have e2 : ((w⁻¹ - w) / 2 / ((w⁻¹ + w) / 2) * w) ^ 2 = w ^ 2 * (1 - w ^ 2) ^ 2 / (1 + w ^ 2) ^ 2 := by field_simp
  have key : p ^ 5 * (1 + w ^ 2) ^ 2 - w ^ 2 * (1 - w ^ 2) ^ 2 = (w ^ 2 - p ^ 3) ^ 2 * (1 + p - w ^ 2) := by
    rw [h3, h5]; linear_combination (-4 * p + 8 * w ^ 2 + 4) * hp
  have hpos : 0 < 1 + p - w ^ 2 := by nlinarith
  rw [e2]
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (sq_nonneg (w ^ 2 - p ^ 3)) hpos.le]
  · rw [div_eq_iff (by positivity)]
    constructor
    · intro he
      have : (w ^ 2 - p ^ 3) ^ 2 * (1 + p - w ^ 2) = 0 := by rw [← key, he]; ring
      have h0 := (mul_eq_zero.1 this).resolve_right hpos.ne'
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0]
    · intro he
      have h0 : (w ^ 2 - p ^ 3) ^ 2 * (1 + p - w ^ 2) = 0 := by rw [he, sub_self]; ring
      rw [h0] at key
      linarith

end Temperature

/-! ### The first angle -/

/-- **The hole with a given angle and spin**: its angle is that one. -/
theorem off_of_angle {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : a ≤ a * cosh x ∧ off (a * cosh x) a = x := by
  have h : a ≤ a * cosh x := le_mul_of_one_le_right ha.le (one_le_cosh x)
  refine ⟨h, ?_⟩
  have h1 : cosh x = cosh (off (a * cosh x) a) := mul_left_cancel₀ ha.ne' (mass_eq h ha)
  have h2 := (cosh_le_cosh.1 h1.le)
  have h3 := (cosh_le_cosh.1 h1.ge)
  rw [abs_of_nonneg hx, abs_of_nonneg (off_nonneg h ha)] at h2 h3
  exact le_antisymm h3 h2

/-- **The first angle**: the angle at the strong end, halved once for every doubling between the weak end `β` and the strong end. -/
def firstAngle (c : ℝ) {β : ℝ} (hβ : 0 ≤ β) : ℝ := c / 2 ^ blockSteps hβ

theorem firstAngle_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) : 0 < firstAngle c hβ := by unfold firstAngle; positivity

theorem firstAngle_le {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) : firstAngle c hβ ≤ c := div_le_self hc.le (one_le_pow₀ one_le_two)

/-- **From the first angle the climb ends at the strong end**: after `blockSteps` gluings the angle is `c`. -/
theorem climb_to_strong {a c β : ℝ} (ha : 0 < a) (hc : 0 < c) (hβ : 0 ≤ β) :
    2 ^ blockSteps hβ * firstAngle c hβ = c ∧
      RH.DoublingJulia.dbl^[blockSteps hβ] ((2 * (a * cosh (firstAngle c hβ) / a) : ℝ) : ℂ) = ((2 * cosh c : ℝ) : ℂ) := by
  have e : 2 ^ blockSteps hβ * firstAngle c hβ = c := by unfold firstAngle; field_simp
  obtain ⟨h1, h2⟩ := off_of_angle ha (firstAngle_pos hc hβ).le
  refine ⟨e, ?_⟩
  rw [climb h1 ha, h2, e]

/-- **The temperature the climb starts from** is `2^{−K}` of a number between `c e^{−3c}` and `c`: the ratio of the two ends of the scale. -/
theorem first_temperature {a c β : ℝ} (ha : 0 < a) (hc : 0 < c) (hβ : 0 ≤ β) :
    firstAngle (c * exp (-(3 * c))) hβ ≤ 2 * a * kp (a * cosh (firstAngle c hβ)) a ∧ 2 * a * kp (a * cosh (firstAngle c hβ)) a ≤ firstAngle c hβ := by
  obtain ⟨h1, h2⟩ := off_of_angle ha (firstAngle_pos hc hβ).le
  obtain ⟨l, u⟩ := temperature_between h1 ha
  rw [h2] at l u
  refine ⟨le_trans ?_ l, u⟩
  have : exp (-(3 * c)) ≤ exp (-(3 * firstAngle c hβ)) := exp_le_exp.2 (by linarith [firstAngle_le hc hβ])
  calc firstAngle (c * exp (-(3 * c))) hβ = firstAngle c hβ * exp (-(3 * c)) := by unfold firstAngle; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (firstAngle_pos hc hβ).le

/-! ### The join with the mass law -/

/-- **The mass floor is a first angle.** -/
theorem floor_iff_first_angle {β₀ b B : ℝ} {μ : ℝ → ℕ → ℝ} (hb : 0 < b) (hB : 0 < B)
    (hE : ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → b ≤ μ β (blockSteps hβ) ∧ μ β (blockSteps hβ) ≤ B) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → κ * μ β (blockSteps hβ) ≤ 2 ^ blockSteps hβ * μ β 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → firstAngle c hβ ≤ μ β 0 := floor_iff_two_pow hb hB hE

/-- **The mass floor is a temperature**: Wilson's mass keeps a fixed share of the strong end's exactly when, for some `c`, it is at least the temperature `2a κ₊` of the hole that starts with the first angle of `c`. -/
theorem floor_iff_temperature {β₀ b B a : ℝ} {μ : ℝ → ℕ → ℝ} (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hE : ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → b ≤ μ β (blockSteps hβ) ∧ μ β (blockSteps hβ) ≤ B) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → κ * μ β (blockSteps hβ) ≤ 2 ^ blockSteps hβ * μ β 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → 2 * a * kp (a * cosh (firstAngle c hβ)) a ≤ μ β 0 := by
  rw [floor_iff_first_angle hb hB hE]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun β hβ hb' => (first_temperature ha hc hβ).2.trans (h β hβ hb')⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c * exp (-(3 * c)), by positivity, fun β hβ hb' => (first_temperature ha hc hβ).1.trans (h β hβ hb')⟩

/-! ### With the one hypothesis -/

/-- **From `OneStepAbove` alone**: the fine lattice loses at least a fixed share of a first angle at every step of time, whatever the volume. The `c` is the strong end's gap at that `β`. -/
theorem ratio_of_oneStep {β₀ : ℝ} (h : OneStepAbove β₀) : ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β →
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transfer 2 L β) (exp (-(κ * firstAngle c hβ))) := by
  obtain ⟨κ, hκ, H⟩ := glue_climb h
  refine ⟨κ, hκ, fun β hβ hb => ?_⟩
  obtain ⟨L₁, h1⟩ := H β hβ hb
  obtain ⟨c, hc, L₀, hg⟩ := blocked_uniformGapW hβ
  have hp : 0 < 2 ^ blockSteps hβ := by positivity
  refine ⟨c, hc, max L₁ (2 ^ blockSteps hβ * (L₀ + 1)), fun L _ hL => ?_⟩
  have h2 : L₀ + 1 ≤ L / 2 ^ blockSteps hβ := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact (le_max_right _ _).trans hL)
  have : NeZero (L / 2 ^ blockSteps hβ) := ⟨by omega⟩
  refine h1 L ((le_max_left _ _).trans hL) _ (firstAngle_pos hc hβ) ?_
  have e : (2 : ℝ) ^ blockSteps hβ * firstAngle c hβ = c := by unfold firstAngle; field_simp
  rw [e]; exact hg _ (by omega)

/-- The floor on finite sides, in the limit. -/
theorem masses_floor {β₀ : ℝ} {μ : ℝ → ℕ → ℝ} (h : WilsonFloor β₀) (hM : MassesExist β₀ μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → κ * μ β (blockSteps hβ) ≤ 2 ^ blockSteps hβ * μ β 0 := by
  obtain ⟨κ, hκ, H⟩ := h
  refine ⟨κ, hκ, fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := H β hβ hb
  have h1 := (hM β hβ hb _ le_rfl).const_mul κ
  have h0 := hM β hβ hb 0 (Nat.zero_le _)
  rw [mkIter_zero] at h0
  have h2 := (Filter.Tendsto.comp h0 (Filter.tendsto_id.const_mul_atTop' (by positivity : 0 < 2 ^ blockSteps hβ))).const_mul ((2 : ℝ) ^ blockSteps hβ)
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.2 ⟨N, fun m hm => hN m hm⟩)

/-- **From `OneStepAbove`, with the masses existing and bounded at the strong end**: one `c` for every coupling `β ≥ β₀`, and Wilson's mass is at least the first angle of `c` and at least the temperature of the hole
that starts there. -/
theorem first_angle_of_oneStep {β₀ b B a : ℝ} {μ : ℝ → ℕ → ℝ} (h : OneStepAbove β₀) (hM : MassesExist β₀ μ) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hE : ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → b ≤ μ β (blockSteps hβ) ∧ μ β (blockSteps hβ) ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → firstAngle c hβ ≤ μ β 0 ∧ 2 * a * kp (a * cosh (firstAngle c hβ)) a ≤ μ β 0 := by
  obtain ⟨c, hc, H⟩ := (floor_iff_first_angle hb hB hE).1 (masses_floor (wilsonFloor_of_moveRate ((moveRateAbove_iff β₀).2 h.even)) hM)
  exact ⟨c, hc, fun β hβ hb' => ⟨H β hβ hb', (first_temperature ha hc hβ).2.trans (H β hβ hb')⟩⟩

/-! ### The two ends as two holes at one temperature -/

/-- **The rung's temperature is that of the anti-de Sitter hole whose radius is the defect.** -/
theorem rung_ads {q : ℝ} (hq : 1 < q) :
    kp ((q + 1) / 4) (√q / 2) = 1 / (3 + 2 * π * RH.HawkingRungs.tAdS (defect ((q + 1) / 4) (√q / 2))) := by
  have h1 := (RH.HawkingRungs.kap_eq_kp (D := q + 1) (by linarith)).1
  have h2 := RH.HawkingRungs.kap_eq_ads (D := q + 1) (by linarith)
  rw [show q + 1 - 1 = q by ring] at h1
  rw [h1, h2, (rung_hole hq).2.2.2]
  congr 5; ring

/-- **A small and a large hole at one temperature**: the defects `d` and `1/(2d)`. -/
theorem partners {d : ℝ} (hd : 0 < d) :
    RH.HawkingRungs.tAdS (1 / (2 * d)) = RH.HawkingRungs.tAdS d ∧ RH.HawkingRungs.kap (2 + 2 * (1 / (2 * d))) = RH.HawkingRungs.kap (2 + 2 * d) := by
  refine ⟨RH.HawkingRungs.ads_pair hd, ?_⟩
  have h := RH.HawkingRungs.kap_dual (D := 2 + 2 * d) (by linarith)
  rw [← h, show 2 + 2 * d - 2 = 2 * d by ring]; congr 2; field_simp

/-- **The least temperature**: no defect has an anti-de Sitter temperature below `√2/π`; it is reached at `d = 1/√2` only, where the two partners meet, and of two partners one is on each side of it. -/
theorem least_temperature {d : ℝ} (hd : 0 < d) :
    √2 / π ≤ RH.HawkingRungs.tAdS d ∧ (RH.HawkingRungs.tAdS d = √2 / π ↔ d = √2 / 2) ∧ (d < √2 / 2 ↔ √2 / 2 < 1 / (2 * d)) := by
  refine ⟨(RH.HawkingRungs.ads_min hd).1, (RH.HawkingRungs.ads_min hd).2, ?_⟩
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  rw [show √2 / 2 < 1 / (2 * d) ↔ √2 / 2 * (2 * d) < 1 from lt_div_iff₀ (by positivity)]
  constructor
  · intro h; nlinarith [mul_lt_mul_of_pos_left h hs]
  · intro h
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hs.le]

/-- **Small holes are the confined ones**: the free theory on the three-sphere is confined at the rung exactly when the defect is at most 1. -/
theorem small_confined {q : ℝ} (hq : 1 < q) : RH.HawkingPage.z (RH.HawkingPage.yRung (q + 1)) ≤ 1 ↔ defect ((q + 1) / 4) (√q / 2) ≤ 1 := by
  rw [RH.HawkingRungs.confined_iff_small_bh (by linarith), (rung_hole hq).2.2.2]
  constructor <;> intro h <;> linarith

end RH.DefectClimb

end
