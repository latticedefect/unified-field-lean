import Vendor.Whole.Dec26.JitterbugPhase.ExchangeGlue
import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy
import Vendor.Whole.Nov16.HorizonWindow

/-!
# What picks light's place: the dimension brackets it, and nothing on the horizon side fixes it

Tom, 2026-12-26: "Push and chase", from `RH.HorizonHecke`, on what picks light's `s`; and "what does the ramajan bound do as we glue up the ladder what is happening geometriccally".

**Corrected later the same day** (`SpaceIsGauge.lean`): the bracket below compares light's loop along the glue with matter's bound under the flips, two different steps. It is a statement about numbers and puts no limit on `α`. The geometry of matter's edge (`edge_dim`, `edge_rises`, `edge_closes`) stands.

`ExchangeGlue.lean` puts light at `1/137` at one real place `s`, between matter (`s = ½`) and the vacuum (`s = 1`), at each prime `q`. `fall q s = (q^s + q^{1−s})/(q + 1)` is what a wave at `s` keeps at one step.

**Up the ladder of dimensions.** A hole in the dimension `d` has `q = d/(d − 2)`, and matter's edge, Ramanujan's bound over the vacuum, is
* **`edge_dim`**: `√(1 − 1/(d − 1)²)`. `edge_rises`, `edge_closes`: it rises with `d` and closes on the vacuum. It is the temperature of the coldest hole, where the two horizons are one, over that of Hawking and Page; going up, the stretch for holes between the two shuts.
* **`light_clear_iff`**: so matter's edge passes light on the way up. For every `1/α` from `114` to `201`, light is clear of matter in the dimensions `3` and `4` and in no higher one. **`light_clear_iff_whole`**: these are the two dimensions where `q` is a whole number.
* **`dimension_brackets`**: the other way round, light that is clear of matter in the dimension `4` and not in `5` has `1/α` between `113` and `202`.

**What does not pick it.**
* `every_place`, `law_allows_every`: each place is light's at exactly one `α`, and at each of them there is a hole at rest under the free energy of `RH.HorizonFreeEnergy`. The law of the holes is content with every `α` below matter's edge.
* `place_is_empty`: under the Riemann hypothesis, which is a theorem of the tree (`RH.riemann_hypothesis`), no zero of `ζ` is on the rung `4s` of `RH.HorizonWindow`. With `light_is_not_matter`, neither the zeros nor matter are where light is.
* `whole_rung`: the one whole rung in the stretch, `D = 3` at the prime `2`, is light's at `1/α` between `149` and `150`: not nature's.
* **`falls_with_scale`**, `no_common_place`: a wave that keeps its place `s` keeps less at a larger prime, so its `α` grows with the rapidity `½ log q` of the step; and one `α` is not one wave at two primes.

**What the place is.** `place_is_distance`: at small charge `1 − s = 2πα (q + 1)/((q − 1) log q)`. `α` is the distance to the vacuum, by a factor that only the prime sets.

**What it teaches.** The horizon side does not fix `α`, but it is not silent. That light at rest is neither matter nor vacuum happens in the two whole dimensions only, and it needs `1/α` above `113`; that it stops at the next dimension needs `1/α` below `202`. `137` is inside. And `s` and `α` are not the same kind of
number: with `s` kept, `α` depends on the size of the step.

**Triviality check.** `edge_dim` is `sech η` with `tanh η = 1/(d − 1)`. `light_clear_iff` has content only by the numbers: matter's edge is `0.9428` at `d = 4` and `0.9682` at `d = 5`, and light keeps `0.9530`. The bracket is wide and holds for every `1/α` in it, so it is no evidence for `137`. From
`d = 5` on `q` is no whole number, so there is no prime and no Hecke operator there; "matter" is then the formula `2√q/(q + 1)` only. `falls_with_scale` is not the running of `α` in nature: there `1/α` falls by a constant for each unit of rapidity, and here `α` starts from nothing at `q = 1`.

What is not here: the value of `α`. Matter's edge on `Gr(3, 6)`, `Gr(3, 7)`, `Gr(3, 8)` is in `RungEdge.lean` and `LightLadder.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real Set Filter Topology RH.RunningElectron RH.WilsonBessel RH.ClassGaugeBridge RH.BoostRotation RH.HorizonHecke

/-! ## The place and its fall-off -/

/-- How much a wave at the place `s` keeps at one step of the prime `q`. -/
def fall (q s : ℝ) : ℝ := (q ^ s + q ^ (1 - s)) / (q + 1)

theorem fall_eq {q : ℝ} (hq : 0 < q) (s : ℝ) : fall q s = cosh ((2 * s - 1) * rapidity q) / cosh (rapidity q) := by
  have h := sqrt_pos.2 hq
  rw [fall, RH.GapSurvival.spectral_rapidity hq, vacuum_eq hq]
  have := (cosh_pos (rapidity q)).ne'
  field_simp

theorem rap_pos {q : ℝ} (hq : 1 < q) : 0 < rapidity q := by unfold rapidity; have := Real.log_pos hq; linarith

theorem fall_one {q : ℝ} (hq : 0 < q) : fall q 1 = 1 := by rw [fall, rpow_one, sub_self, rpow_zero, div_self (by linarith)]

theorem fall_mono {q : ℝ} (hq : 1 < q) : StrictMonoOn (fall q) (Ici (1 / 2)) := fun s hs t _ h => by
  have hs : 1 / 2 ≤ s := hs
  have hr := rap_pos hq
  rw [fall_eq (by linarith), fall_eq (by linarith)]
  refine div_lt_div_of_pos_right (cosh_strictMonoOn (mul_nonneg (by linarith) hr.le) (mul_nonneg (by linarith) hr.le) ?_) (cosh_pos _)
  exact mul_lt_mul_of_pos_right (by linarith) hr

/-- **`α` is the distance to the vacuum**: at small charge the place of light is `1 − s = 2πα (q + 1)/((q − 1) log q)`. -/
theorem place_is_distance {q : ℝ} (hq : 1 < q) {s : ℝ → ℝ} (hs : ∀ᶠ α in 𝓝[>] 0, s α ∈ Ioo (1 / 2 : ℝ) 1 ∧ fall q (s α) = plaquette 1 (1 / (4 * π * α))) :
    Tendsto (fun α => (1 - s α) / α) (𝓝[>] 0) (𝓝 (2 * π * (q + 1) / ((q - 1) * Real.log q))) := by
  have hp := pi_pos
  have hq0 : 0 < q := by linarith
  have hl := Real.log_pos hq
  have hrate : Tendsto (fun α => (1 - plaquette 1 (1 / (4 * π * α))) / α) (𝓝[>] 0) (𝓝 (2 * π)) := by
    have h := exch_is_charge.const_mul (2 * π)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα : 0 < α := hα
    rw [lightExch]; field_simp
  have hone : Tendsto (fun α => plaquette 1 (1 / (4 * π * α))) (𝓝[>] 0) (𝓝 1) := by
    have h := (hrate.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0))).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα : 0 < α := hα
    simp only [id]
    field_simp; ring
  have hs1 : Tendsto s (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => hs.mono fun α h => h.1.2.trans hb⟩
    have hm : max a (1 / 2) < 1 := max_lt ha (by norm_num)
    have hi : max a (1 / 2) ∈ Ici (1 / 2 : ℝ) := Set.mem_Ici.2 (le_max_right _ _)
    have hf : fall q (max a (1 / 2)) < 1 := (fall_mono hq hi (show (1 / 2 : ℝ) ≤ 1 by norm_num) hm).trans_eq (fall_one hq0)
    filter_upwards [hs, (tendsto_order.1 hone).1 _ hf] with α h h2
    rw [← h.2] at h2
    exact (le_max_left _ _).trans_lt (((fall_mono hq).lt_iff_lt hi h.1.1.le).1 h2)
  have hs2 : Tendsto s (𝓝[>] 0) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2 ⟨hs1, hs.mono fun α h => h.1.2.ne⟩
  have hd : HasDerivAt (fall q) ((q - 1) * Real.log q / (q + 1)) 1 := by
    have h1 := (hasDerivAt_id' (1 : ℝ)).const_rpow hq0
    have h2 := ((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_rpow hq0
    refine ((h1.fun_add h2).div_const (q + 1)).congr_deriv ?_
    rw [rpow_one, sub_self, rpow_zero]; ring
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).comp hs2
  have hD : (q - 1) * Real.log q / (q + 1) ≠ 0 := (div_pos (mul_pos (by linarith) hl) (by linarith)).ne'
  have h := hrate.div hsl hD
  have e : 2 * π / ((q - 1) * Real.log q / (q + 1)) = 2 * π * (q + 1) / ((q - 1) * Real.log q) := by rw [div_div_eq_mul_div]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hs, self_mem_nhdsWithin] with α h hα
  have hα : 0 < α := hα
  have h3 : fall q (s α) < 1 := by rw [h.2]; exact loop_lt_one (by positivity)
  have h4 : s α - 1 ≠ 0 := by have := h.1.2; linarith
  simp only [Pi.div_apply, Function.comp, slope_def_field, fall_one hq0, ← h.2]
  have h5 : fall q (s α) - 1 ≠ 0 := by linarith
  field_simp; ring

/-! ## What the horizon's own law picks: nothing -/

/-- **Every place between matter and the vacuum is light's at exactly one `α`.** -/
theorem every_place {q s : ℝ} (hq : 1 < q) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : ∃! α, 0 < α ∧ plaquette 1 (1 / (4 * π * α)) = fall q s := by
  have h1 : fall q s < 1 := by rw [← fall_one (show 0 < q by linarith)]; exact fall_mono hq hs.1.le (show (1 / 2 : ℝ) ≤ 1 by norm_num) hs.2
  have h0 : 0 < fall q s := by have : 0 < q := by linarith
                               unfold fall; positivity
  obtain ⟨α, ⟨hα, e⟩, hu⟩ := one_alpha (x := (1 - fall q s) / 2) (by linarith) (by linarith)
  exact ⟨α, ⟨hα, by rw [lightExch] at e; linarith⟩, fun β hβ => hu β ⟨hβ.1, by rw [lightExch, hβ.2]⟩⟩

/-- **The law of the holes allows every one**: at every `α` outside matter there is a hole at light's temperature, and it is at rest under the free energy of `RH.HorizonFreeEnergy`. -/
theorem law_allows_every {d α : ℝ} (hd : 2 < d) (hα : 0 < α) (h : 2 * √(degree d) / (degree d + 1) < plaquette 1 (1 / (4 * π * α))) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ hecke d ρ / hecke d 1 = plaquette 1 (1 / (4 * π * α)) ∧ deriv (RH.HorizonFreeEnergy.offShell d (hecke d ρ)) ρ = 0 := by
  have hq := one_lt_degree hd
  have hb : 0 < 1 / (4 * π * α) := by have := pi_pos; positivity
  obtain ⟨s, ⟨⟨_, h2⟩, e⟩, -⟩ := one_place hq h (loop_lt_one hb)
  have hp : 0 < degree d ^ (s - 1) := rpow_pos_of_pos (by linarith) _
  exact ⟨_, hp, rpow_lt_one_of_one_lt_of_neg hq (by linarith), by rw [hecke_spectral hd, hecke_one hd, e], (RH.HorizonFreeEnergy.deriv_offShell_eq_zero_iff hd hp).2 rfl⟩

/-- **No zero of `ζ` sits at light's place either**: under the Riemann hypothesis, a theorem of the tree, the rung `4s` of `RH.HorizonWindow` is empty. -/
theorem place_is_empty (h : RiemannHypothesis) {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : RH.FoldOrbits.RungDefinite (4 * s) := by
  have hw := (RH.HorizonWindow.window_iff (4 * s)).2 ⟨by linarith [hs.1], by linarith [hs.2], by linarith [hs.1]⟩
  exact RH.HorizonWindow.rh_iff_window_rungs.1 h _ hw.1 hw.2

/-! ## One place at every prime: the coupling runs -/

theorem cosh_mul_cosh (x y : ℝ) : cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2 := by rw [cosh_add, cosh_sub]; ring

/-- **A wave that keeps its place falls off faster at a larger prime**, so its `α` grows with the rapidity `½ log q` of the step. -/
theorem falls_with_scale {s q q' : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (hq : 1 < q) (h : q < q') : fall q' s < fall q s := by
  have hr := rap_pos hq
  have hrr : rapidity q < rapidity q' := by unfold rapidity; have := Real.log_lt_log (by linarith) h; linarith
  obtain ⟨h1, h2⟩ := hs
  rw [fall_eq (by linarith), fall_eq (by linarith), div_lt_div_iff₀ (cosh_pos _) (cosh_pos _), cosh_mul_cosh, cosh_mul_cosh]
  generalize rapidity q = x at *
  generalize rapidity q' = y at *
  have ha0 : 0 < 2 * s - 1 := by linarith
  have ha1 : 2 * s - 1 < 1 := by linarith
  generalize 2 * s - 1 = a at *
  have hx : 0 < a * x := mul_pos ha0 hr
  have hy : 0 < a * y := mul_pos ha0 (hr.trans hrr)
  have e1 : cosh (a * y + x) < cosh (a * x + y) := by
    rw [cosh_lt_cosh, abs_of_pos (by linarith), abs_of_pos (by linarith)]; nlinarith
  have e2 : cosh (a * y - x) < cosh (a * x - y) := by
    rw [cosh_lt_cosh, abs_sub_comm (a * x) y, abs_of_pos (show 0 < y - a * x by nlinarith), abs_lt]
    constructor <;> nlinarith
  linarith

/-- **So one `α` is not one wave at two primes.** -/
theorem no_common_place {α q q' : ℝ} (hq : 1 < q) (h : q < q') : ¬∃ s ∈ Ioo (1 / 2 : ℝ) 1, fall q s = plaquette 1 (1 / (4 * π * α)) ∧ fall q' s = plaquette 1 (1 / (4 * π * α)) := by
  rintro ⟨s, hs, e, e'⟩
  exact absurd (falls_with_scale hs hq h) (by rw [e, e']; exact lt_irrefl _)

/-! ## Up the ladder of dimensions -/

/-- **Matter's edge in the dimension `d`** is `√(1 − 1/(d − 1)²)`. -/
theorem edge_dim {d : ℝ} (hd : 2 < d) : 2 * √(degree d) / (degree d + 1) = √(1 - (1 / (d - 1)) ^ 2) := by
  have h := sech_rapidity_eq (degree_pos hd)
  rw [cosh_rapidity (degree_pos hd), one_div_div] at h
  rw [h]; congr 3
  have h1 : d - 2 ≠ 0 := by linarith
  have h2 : d - 1 ≠ 0 := by linarith
  rw [degree, div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1, div_eq_div_iff (by intro hc; apply h2; linarith) h2]; ring

/-- It rises with the dimension. -/
theorem edge_rises {d d' : ℝ} (hd : 2 < d) (h : d < d') : √(1 - (1 / (d - 1)) ^ 2) < √(1 - (1 / (d' - 1)) ^ 2) := by
  have h1 : 1 / (d' - 1) < 1 / (d - 1) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 0 < 1 / (d' - 1) := one_div_pos.2 (by linarith)
  have h3 : 1 / (d - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- **And closes on the vacuum.** -/
theorem edge_closes : Tendsto (fun d : ℝ => √(1 - (1 / (d - 1)) ^ 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℝ => 1 / (d - 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have h2 := ((h.pow 2).const_sub 1).sqrt
  simpa using h2

/-- Just above `201/4π`. -/
theorem five_low : plaquette 1 (3999/250) ≤ (1936441/2000000 : ℝ) := by
  have hx : (0 : ℝ) < 3999/250 := by norm_num
  have h14 : share 14 (3999/250) ≤ 1333/2500 := (share_start 14 hx).trans (by norm_num)
  have h13 : (2189489/5000000 : ℝ) ≤ share 13 (3999/250) := le_share 13 hx h14 (by norm_num) (by norm_num)
  have h12 : share 12 (3999/250) ≤ 1211649/2500000 := share_le 12 hx h13 (by norm_num) (by norm_num)
  have h11 : (1007539/2000000 : ℝ) ≤ share 11 (3999/250) := le_share 11 hx h12 (by norm_num) (by norm_num)
  have h10 : share 10 (3999/250) ≤ 5321659/10000000 := share_le 10 hx h11 (by norm_num) (by norm_num)
  have h9 : (1122033/2000000 : ℝ) ≤ share 9 (3999/250) := le_share 9 hx h10 (by norm_num) (by norm_num)
  have h8 : share 8 (3999/250) ≤ 5930151/10000000 := share_le 8 hx h9 (by norm_num) (by norm_num)
  have h7 : (6276419/10000000 : ℝ) ≤ share 7 (3999/250) := le_share 7 hx h8 (by norm_num) (by norm_num)
  have h6 : share 6 (3999/250) ≤ 6653977/10000000 := share_le 6 hx h7 (by norm_num) (by norm_num)
  have h5 : (883027/1250000 : ℝ) ≤ share 5 (3999/250) := le_share 5 hx h6 (by norm_num) (by norm_num)
  have h4 : share 4 (3999/250) ≤ 58671/78125 := share_le 4 hx h5 (by norm_num) (by norm_num)
  have h3 : (7992877/10000000 : ℝ) ≤ share 3 (3999/250) := le_share 3 hx h4 (by norm_num) (by norm_num)
  have h2 : share 2 (3999/250) ≤ 8515121/10000000 := share_le 2 hx h3 (by norm_num) (by norm_num)
  have h1 : (4538957/5000000 : ℝ) ≤ share 1 (3999/250) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (3999/250) ≤ 1936441/2000000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- Just below `202/4π`. -/
theorem five_high : (2420723/2500000 : ℝ) ≤ plaquette 1 (8037/500) := by
  have hx : (0 : ℝ) < 8037/500 := by norm_num
  have h11 : share 11 (8037/500) ≤ 2679/4000 := (share_start 11 hx).trans (by norm_num)
  have h10 : (30661/62500 : ℝ) ≤ share 10 (8037/500) := le_share 10 hx h11 (by norm_num) (by norm_num)
  have h9 : share 9 (8037/500) ≤ 5764283/10000000 := share_le 9 hx h10 (by norm_num) (by norm_num)
  have h8 : (18423/31250 : ℝ) ≤ share 8 (8037/500) := le_share 8 hx h9 (by norm_num) (by norm_num)
  have h7 : share 7 (8037/500) ≤ 3154709/5000000 := share_le 7 hx h8 (by norm_num) (by norm_num)
  have h6 : (1664543/2500000 : ℝ) ≤ share 6 (8037/500) := le_share 6 hx h7 (by norm_num) (by norm_num)
  have h5 : share 5 (8037/500) ≤ 3540163/5000000 := share_le 5 hx h6 (by norm_num) (by norm_num)
  have h4 : (7517919/10000000 : ℝ) ≤ share 4 (8037/500) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (8037/500) ≤ 4001633/5000000 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (8520789/10000000 : ℝ) ≤ share 2 (8037/500) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (8037/500) ≤ 9083247/10000000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (2420723/2500000 : ℝ) ≤ share 0 (8037/500) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- Just above `149/4π`. -/
theorem rung_low : plaquette 1 (5929/500) ≤ (478441/500000 : ℝ) := by
  have hx : (0 : ℝ) < 5929/500 := by norm_num
  have h10 : share 10 (5929/500) ≤ 539/1000 := (share_start 10 hx).trans (by norm_num)
  have h9 : (4493119/10000000 : ℝ) ≤ share 9 (5929/500) := le_share 9 hx h10 (by norm_num) (by norm_num)
  have h8 : share 8 (5929/500) ≤ 203327/400000 := share_le 8 hx h9 (by norm_num) (by norm_num)
  have h7 : (5383239/10000000 : ℝ) ≤ share 7 (5929/500) := le_share 7 hx h8 (by norm_num) (by norm_num)
  have h6 : share 6 (5929/500) ≤ 5817467/10000000 := share_le 6 hx h7 (by norm_num) (by norm_num)
  have h5 : (6274621/10000000 : ℝ) ≤ share 5 (5929/500) := le_share 5 hx h6 (by norm_num) (by norm_num)
  have h4 : share 4 (5929/500) ≤ 6799139/10000000 := share_le 4 hx h5 (by norm_num) (by norm_num)
  have h3 : (7382449/10000000 : ℝ) ≤ share 3 (5929/500) := le_share 3 hx h4 (by norm_num) (by norm_num)
  have h2 : share 2 (5929/500) ≤ 2009271/2500000 := share_le 2 hx h3 (by norm_num) (by norm_num)
  have h1 : (1752797/2000000 : ℝ) ≤ share 1 (5929/500) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (5929/500) ≤ 478441/500000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- Just below `150/4π`. -/
theorem rung_high : (9571431/10000000 : ℝ) ≤ plaquette 1 (1492/125) := by
  have hx : (0 : ℝ) < 1492/125 := by norm_num
  have h11 : share 11 (1492/125) ≤ 2486667/5000000 := (share_start 11 hx).trans (by norm_num)
  have h10 : (1068149/2500000 : ℝ) ≤ share 10 (1492/125) := le_share 10 hx h11 (by norm_num) (by norm_num)
  have h9 : share 9 (1492/125) ≤ 2377711/5000000 := share_le 9 hx h10 (by norm_num) (by norm_num)
  have h8 : (157543/312500 : ℝ) ≤ share 8 (1492/125) := le_share 8 hx h9 (by norm_num) (by norm_num)
  have h7 : share 7 (1492/125) ≤ 5421171/10000000 := share_le 7 hx h8 (by norm_num) (by norm_num)
  have h6 : (5830769/10000000 : ℝ) ≤ share 6 (1492/125) := le_share 6 hx h7 (by norm_num) (by norm_num)
  have h5 : share 5 (1492/125) ≤ 629549/1000000 := share_le 5 hx h6 (by norm_num) (by norm_num)
  have h4 : (6815003/10000000 : ℝ) ≤ share 4 (1492/125) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (1492/125) ≤ 924733/1250000 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (8048501/10000000 : ℝ) ≤ share 2 (1492/125) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (1492/125) ≤ 1754431/2000000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (9571431/10000000 : ℝ) ≤ share 0 (1492/125) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

theorem edge_four : √(1 - (1 / ((4 : ℝ) - 1)) ^ 2) < 0.94281 := by rw [sqrt_lt' (by norm_num)]; norm_num

theorem edge_five : 0.968245 < √(1 - (1 / ((5 : ℝ) - 1)) ^ 2) := lt_sqrt_of_sq_lt (by norm_num)

/-- **Light stands clear of matter in the dimensions three and four and in no higher one**, for every `1/α` from `114` to `201`: from the dimension five on, matter's edge has passed it. -/
theorem light_clear_iff {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (h1 : 114 ≤ 1 / α) (h2 : 1 / α ≤ 201) :
    2 * √(degree d) / (degree d + 1) < plaquette 1 (1 / (4 * π * α)) ↔ d ≤ 4 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hp := pi_pos
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < 1 / (4 * π * α) := by positivity
  have e : 1 / (4 * π * α) = 1 / α / (4 * π) := by field_simp
  rw [edge_dim (by linarith)]
  constructor
  · intro h
    by_contra hc
    have h5 : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
    have h6 : √(1 - (1 / ((5 : ℝ) - 1)) ^ 2) ≤ √(1 - (1 / ((d : ℝ) - 1)) ^ 2) := by
      rcases h5.eq_or_lt with h5 | h5
      · rw [h5]
      · exact (edge_rises (by norm_num) h5).le
    have h7 : 1 / (4 * π * α) ≤ 3999 / 250 := by rw [e, div_le_iff₀ (by positivity)]; linarith
    have h8 := plaquette_strictMono.monotoneOn hb.le (show (0 : ℝ) ≤ 3999 / 250 by norm_num) h7
    linarith [five_low, edge_five]
  · intro h
    have h4 : (d : ℝ) ≤ 4 := by exact_mod_cast h
    have h6 : √(1 - (1 / ((d : ℝ) - 1)) ^ 2) ≤ √(1 - (1 / ((4 : ℝ) - 1)) ^ 2) := by
      rcases h4.eq_or_lt with h4 | h4
      · rw [h4]
      · exact (edge_rises (by linarith) h4).le
    have h7 : 907 / 100 ≤ 1 / (4 * π * α) := by rw [e, le_div_iff₀ (by positivity)]; linarith
    have h8 := plaquette_strictMono.monotoneOn (show (0 : ℝ) ≤ 907 / 100 by norm_num) hb.le h7
    linarith [two_high, edge_four]

/-- **These are the dimensions where the prime is whole** (`RH.HorizonHecke.degree_int`). -/
theorem light_clear_iff_whole {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (h1 : 114 ≤ 1 / α) (h2 : 1 / α ≤ 201) :
    2 * √(degree d) / (degree d + 1) < plaquette 1 (1 / (4 * π * α)) ↔ ∃ q : ℤ, q * ((d : ℤ) - 2) = d := by
  rw [light_clear_iff hd hα h1 h2]
  constructor
  · intro h
    obtain rfl | rfl : d = 3 ∨ d = 4 := by omega
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · rintro ⟨q, hq⟩
    rcases degree_int (by exact_mod_cast hd) hq with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- **And that brackets `α`**: light clear of matter in the dimension four and not in five has `1/α` between `113` and `202`. -/
theorem dimension_brackets {α : ℝ} (hα : 0 < α) (h4 : 2 * √(degree 4) / (degree 4 + 1) < plaquette 1 (1 / (4 * π * α))) (h5 : plaquette 1 (1 / (4 * π * α)) < 2 * √(degree 5) / (degree 5 + 1)) :
    113 < 1 / α ∧ 1 / α < 202 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have r1 : (1.4142 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  rw [degree_four] at h4
  rw [edge_dim (by norm_num)] at h5
  have r5 : √(1 - (1 / ((5 : ℝ) - 1)) ^ 2) < 0.968247 := by rw [sqrt_lt' (by norm_num)]; norm_num
  exact ⟨above hα rfl (by norm_num) (two_low.trans_lt (lt_trans (by linarith) h4)) (by linarith), below hα rfl (by norm_num) (lt_of_lt_of_le (h5.trans (r5.trans (by norm_num))) five_high) (by linarith)⟩

/-- **The one whole rung between matter and the vacuum**, `D = 3`, at the prime two, is light's at `1/α` between `149` and `150`. -/
theorem whole_rung {α : ℝ} (hα : 0 < α) (h : plaquette 1 (1 / (4 * π * α)) = RH.HorizonWindow.rungTemp 3 / RH.HorizonWindow.rungTemp 4) : 149 < 1 / α ∧ 1 / α < 150 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hu0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := rpow_pos_of_pos (by norm_num) _
  have hu4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have hu3 : (2 : ℝ) ^ (3 / 4 : ℝ) = ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have a : (1.18920 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := lt_of_pow_lt_pow_left₀ 4 hu0.le (by rw [hu4]; norm_num)
  have b : (2 : ℝ) ^ (1 / 4 : ℝ) < 1.18921 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hu4]; norm_num)
  rw [RH.HorizonWindow.rungTemp_four, RH.HorizonWindow.rungTemp, hu3, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
  generalize (2 : ℝ) ^ (1 / 4 : ℝ) = u at *
  have a3 : (1.18920 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ a (by norm_num) (by norm_num)
  have b3 : u ^ 3 < (1.18921 : ℝ) ^ 3 := pow_lt_pow_left₀ b hu0.le (by norm_num)
  norm_num at a3 b3
  exact ⟨above hα h (by norm_num) (rung_low.trans_lt (by linarith)) (by linarith), below hα h (by norm_num) (lt_of_lt_of_le (by linarith) rung_high) (by linarith)⟩

end RH.JitterbugPhase
