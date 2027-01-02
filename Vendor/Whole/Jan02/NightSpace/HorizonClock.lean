import Vendor.Whole.Jan02.NightSpace.KerrLandmarks
import Vendor.Whole.Jan02.NightLight.HorizonLatitudes

/-!
# On the horizon the clock's entry of the metric is the square of the horizon's speed

**In plain words.** A Kerr hole turns, and its horizon has at each latitude a speed. The metric has an entry `g_tt` that says how a clock standing still would run; where it is zero, standing still is the motion of light. On the horizon the two are one number: `g_tt = v²`. So the surface where `g_tt = 0` touches the horizon exactly where the horizon does not move, at the two poles, and on the fastest hole the speed of light is reached on the equator, where `g_tt = 1`.

* **`clock_on_horizon`**: where `r² − 2Mr + a² = 0`, `g_tt = a² sin²θ/(r² + a² cos²θ)`. **`clock_is_speed`**: that is the square of `Ω √g_φφ`, the speed of `RH.NightLight.HorizonLatitudes.horizon_speed`, `Ω` read from the metric.
* **`touch_iff`**: the static limit meets the horizon exactly at the poles. **`fastest_clock`**: for `a = M` the entry is `RH.NightLight.HorizonLatitudes.speed θ ^ 2`; at most 1, and 1 exactly on the equator.
* **`root_clock`**: at the latitude of a root of `E₈` it is the number `speed2`. **`roots_at_touch`**: of the 200 roots with a part in space 32 lie where the static limit touches, and 6 on the equator.
* **`equator_meeting`**: there, at `r = M`, `g_tt = 1`, and there is a circle of light and a marginal orbit.

**What it teaches.** The speed of the horizon and the depth of the region where nothing can stand still are not two facts about a spinning hole.

**Near it in the tree.** `RH.QueensKerr.statF` (`StaticLimit.lean`) has the static limit's radius for holes with equal spins as `statF r = a² sin²θ`, with `statF = 0` on the horizon; no speed is there. `ergo_touch` (`SpinlessBootstrap.lean`) and `RH.QueensKerr.matter_ergosurfaces_meet_iff` say where the two static limits meet each other; here the outer one meets the horizon.

**What it is not.** That the roots lie on a horizon is a picture, as in `HorizonLatitudes`. `g_tt` belongs to the coordinates in which the hole is at rest from far away.

**Triviality check.** One line of algebra from `2Mr = r² + a²`. New is the join.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.HorizonClock

open Real Finset RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.NightSpace.KerrLandmarks RH.NightLight.HorizonLatitudes RH.GluedGenus

variable {M a r θ : ℝ}

/-- **The clock's entry on a horizon.** -/
theorem clock_on_horizon (hr : 0 < r) (hD : Del M a r = 0) : kerrBL M a (at_ r θ) 0 0 = a ^ 2 * sin θ ^ 2 / Sig a r θ := by
  have hS : 0 < Sig a r θ := Sig_pos hr a θ
  have e : kerrBL M a (at_ r θ) 0 0 = -(1 - 2 * M * r / Sig a r θ) := rfl
  have hM : 2 * M * r = r ^ 2 + a ^ 2 := by unfold Del at hD; linarith
  rw [e, hM, eq_div_iff hS.ne', neg_mul, sub_mul, div_mul_cancel₀ _ hS.ne', Sig]
  linear_combination -a ^ 2 * sin_sq_add_cos_sq θ

/-- **It is the square of the horizon's speed**, `Ω √g_φφ` with `Ω = −g_tφ/g_φφ`. -/
theorem clock_is_speed (ha : 0 ≤ a) (hr : 0 < r) (hD : Del M a r = 0) (h0 : 0 < θ) (h1 : θ < π) :
    kerrBL M a (at_ r θ) 0 0 = (-kerrBL M a (at_ r θ) 0 3 / kerrBL M a (at_ r θ) 3 3 * √(kerrBL M a (at_ r θ) 3 3)) ^ 2 := by
  obtain ⟨e1, e2⟩ := horizon_speed ha hr hD h0 h1
  rw [e1, e2, clock_on_horizon hr hD, div_pow, sq_sqrt (Sig_pos hr a θ).le, mul_pow]

/-- **The static limit meets the horizon exactly at the poles.** -/
theorem touch_iff (ha : a ≠ 0) (hr : 0 < r) (hD : Del M a r = 0) : kerrBL M a (at_ r θ) 0 0 = 0 ↔ sin θ = 0 := by
  rw [clock_on_horizon hr hD, div_eq_zero_iff, or_iff_left (Sig_pos hr a θ).ne', mul_eq_zero, or_iff_right (pow_ne_zero 2 ha), pow_eq_zero_iff two_ne_zero]

theorem fastest_horizon (M : ℝ) : Del M M M = 0 := by unfold Del; ring

/-- **On the fastest hole** it is the square of the speed `sin θ/√(1 + cos²θ)`, at most 1, and 1 just on the equator. -/
theorem fastest_clock (hM : 0 < M) (θ : ℝ) : kerrBL M M (at_ M θ) 0 0 = speed θ ^ 2 ∧ kerrBL M M (at_ M θ) 0 0 ≤ 1 ∧ (kerrBL M M (at_ M θ) 0 0 = 1 ↔ cos θ = 0) := by
  have e : kerrBL M M (at_ M θ) 0 0 = speed θ ^ 2 := by
    have h2 : Sig M M θ = M ^ 2 * (1 + cos θ ^ 2) := by rw [Sig]; ring
    rw [clock_on_horizon hM (fastest_horizon M), speed_sq, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hM.ne'), sin_sq]
  rw [e]; exact ⟨rfl, equator θ⟩

/-! ## The roots -/

/-- **At the latitude of a root** the clock's entry on the fastest horizon is the number `speed2` of its part in space. -/
theorem root_clock (hM : 0 < M) {t : ℤ × ℤ × ℤ} (ht : 0 < len t) {θ : ℝ} (hθ : cos θ = along t / (√3 * √(len t))) : kerrBL M M (at_ M θ) 0 0 = (speed2 t : ℝ) := by
  rw [(fastest_clock hM θ).1, speed_of_root ht hθ]

/-- The latitude of a part in space. -/
def latitude (t : ℤ × ℤ × ℤ) : ℝ := arccos (along t / (√3 * √(len t)))

theorem cos_latitude {t : ℤ × ℤ × ℤ} (ht : 0 < len t) : cos (latitude t) = along t / (√3 * √(len t)) := by
  have h : (0 : ℝ) < len t := by exact_mod_cast ht
  have h3 : (0 : ℝ) < √3 * √(len t) := by positivity
  have k : ((along t : ℤ) : ℝ) ^ 2 ≤ (√3 * √(len t)) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt h.le]
    have : along t ^ 2 ≤ 3 * len t := by
      simp only [along, len]; nlinarith [sq_nonneg (t.1 - t.2.1), sq_nonneg (t.1 - t.2.2), sq_nonneg (t.2.1 - t.2.2)]
    exact_mod_cast this
  have b := abs_le.1 (abs_le_of_sq_le_sq k h3.le)
  refine cos_arccos ?_ ?_
  · rw [le_div_iff₀ h3]; linarith [b.1]
  · rw [div_le_iff₀ h3]; linarith [b.2]

theorem len_pos {t : ℤ × ℤ × ℤ} (h : len t ≠ 0) : 0 < len t := lt_of_le_of_ne (by unfold len; positivity) (Ne.symm h)

theorem rat_one (q : ℚ) : (q : ℝ) = 1 ↔ q = 1 := ⟨fun h => Rat.cast_injective (h.trans Rat.cast_one.symm), fun h => h ▸ Rat.cast_one⟩

open Classical in
/-- **Thirty-two roots lie where the static limit touches the horizon, and six where the horizon has the speed of light.** -/
theorem roots_at_touch (hM : 0 < M) : #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ kerrBL M M (at_ M (latitude (space x))) 0 0 = 0} = 32 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ kerrBL M M (at_ M (latitude (space x))) 0 0 = 1} = 6 := by
  have e : ∀ x : Fin 8 → ℤ, len (space x) ≠ 0 → kerrBL M M (at_ M (latitude (space x))) 0 0 = (speed2 (space x) : ℝ) := fun x h => root_clock hM (len_pos h) (cos_latitude (len_pos h))
  constructor
  · have k : #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 0} = 32 := latitudes.2.1
    rw [Finset.filter_congr (q := fun x => len (space x) ≠ 0 ∧ speed2 (space x) = 0) fun x _ => and_congr_right fun h => by rw [e x h]; exact Rat.cast_eq_zero]
    convert k
  · have k : #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 1} = 6 := latitudes.2.2.2.2.2
    rw [Finset.filter_congr (q := fun x => len (space x) ≠ 0 ∧ speed2 (space x) = 1) fun x _ => and_congr_right fun h => by rw [e x h]; exact rat_one _]
    convert k

/-- **On the equator of the fastest horizon** the entry is 1, light goes in a circle, and an orbit is marginal. -/
theorem equator_meeting (hM : 0 < M) : kerrBL M M (at_ M (π / 2)) 0 0 = 1 ∧ (∃ Ω, IsNullGeodesic (kerrIn M M) fun s => ![s, M, π / 2, Ω * s]) ∧ ∃ E L, Marginal M M E L M :=
  ⟨(fastest_clock hM _).2.2.2 cos_pi_div_two, (extremal_light hM).2 (Or.inl rfl), (extremal_marginal hM hM).2 (Or.inl rfl)⟩

end RH.NightSpace.HorizonClock

#print axioms RH.NightSpace.HorizonClock.clock_on_horizon
#print axioms RH.NightSpace.HorizonClock.clock_is_speed
#print axioms RH.NightSpace.HorizonClock.touch_iff
#print axioms RH.NightSpace.HorizonClock.fastest_clock
#print axioms RH.NightSpace.HorizonClock.root_clock
#print axioms RH.NightSpace.HorizonClock.cos_latitude
#print axioms RH.NightSpace.HorizonClock.roots_at_touch
#print axioms RH.NightSpace.HorizonClock.equator_meeting
