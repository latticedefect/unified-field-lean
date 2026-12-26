import Vendor.Whole.Dec26.RunningElectron.Heat
import Vendor.Whole.Dec26.RunningElectron.LightTorus

/-!
# A smallest area: whole areas only

Tom, 2026-12-26: "yeah smooth needs to disapear at the plank it's the hard limit no averaging that is the point for qunatum gravity".

`LightTorus.lean` has the electron as light's torus over every area, a smooth sum, and there `α`, the unit of area, drops out (`unit_drops`). Here the areas are whole: `ε, 2ε, 3ε, …` and nothing in between, with `ε = 2πα` the area of one plaquette.

* **`whole_eq`**: the torus over whole areas is Planck's quanta, one kind for each mode: `Σ_n 1/(e^{n²ε} − 1)`.
* **`share_lt`**: in the unit of the smooth sum, whose total is `ζ(2)`, it is always less. So the unit no longer drops out. **`share_smooth`**: the smooth law is the limit `ε → 0`; `share_le`: for a large `ε` nothing is left.
* **`hardRate_lt`**: so the rate at which `1/α` falls now knows `α`: it is less than `1/(3π)`, and at most `u/45` for `u = 1/α`.
* **`never_breaks`**: running at that rate `1/α` never reaches zero. With smooth areas it always did (`ends`).

**What it teaches.** The smooth sum was where `α` was lost and where the running broke, and both come from areas as small as one likes. With a smallest area the coupling is seen again, and the end of the running is gone: the stronger the coupling, the larger the smallest area, the fewer areas
there are, the slower it runs.

**Numbers** (run outside Lean). The part of the smooth rate that is left: `0.84` at `1/α = 137`, `0.82` at `105`, `0.31` at `5`, `0.007` at `1`.

**Triviality check.** `whole_eq` is a double sum exchanged, `share_lt` is `e^c > 1 + c`. That the electron's sum over areas should become a sum over whole plaquettes at the lattice's scale is the reading of "no averaging"; that the rate is then `hardRate` is its consequence for the leading term, not a loop
computed on the four-dimensional lattice. It holds the coupling from breaking; it does not select one, since `hardRate` is never zero (`hardRate_lt`).

What is not here: the wobble with whole areas; the four-dimensional lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology MeasureTheory RH.YangMillsTheta

/-- **The Wilson torus over whole areas**: the areas are `ε, 2ε, 3ε, …` and nothing in between. -/
def whole (ε : ℝ) : ℝ := ∑' N : ℕ, heatTrace (ε * (N + 1))

theorem quanta_pos {c : ℝ} (hc : 0 < c) : 0 < quanta c := one_div_pos.2 (exp_sub_pos hc)

theorem quanta_lt {c : ℝ} (hc : 0 < c) : quanta c < 1 / c := one_div_lt_one_div_of_lt hc (by have := add_one_lt_exp hc.ne'; linarith)

theorem quanta_le {c : ℝ} (hc : 0 < c) : quanta c ≤ 2 / c ^ 2 := by
  have h := quadratic_le_exp_of_nonneg hc.le
  rw [quanta, div_le_div_iff₀ (exp_sub_pos hc) (by positivity)]
  linarith

theorem geom {c : ℝ} (hc : 0 < c) : HasSum (fun N : ℕ => exp (-c * (N + 1))) (quanta c) := by
  have hq : exp (-c) < 1 := by have := exp_lt_exp.2 (show -c < 0 by linarith); rwa [exp_zero] at this
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left (exp (-c))
  have e : exp (-c) * (1 - exp (-c))⁻¹ = quanta c := by
    have h1 := (exp_sub_pos hc).ne'
    have h2 := (exp_pos c).ne'
    rw [quanta, exp_neg, show 1 - (exp c)⁻¹ = (exp c - 1) / exp c by field_simp, inv_div]; field_simp
  rw [e] at h
  refine h.congr_fun fun N => ?_
  rw [← exp_nat_mul, ← exp_add]; congr 1; ring

theorem summable_sq : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by simpa using summable_modes 0

theorem summable_whole {ε : ℝ} (hε : 0 < ε) : Summable fun k : ℕ => quanta (((k : ℝ) + 1) ^ 2 * ε) := by
  refine Summable.of_nonneg_of_le (fun k => (quanta_pos (by positivity)).le) (fun k => (quanta_lt (by positivity)).le) ((summable_sq.mul_left (1 / ε)).congr fun k => ?_)
  field_simp

theorem summable_pairs {ε : ℝ} (hε : 0 < ε) : Summable fun p : ℕ × ℕ => exp (-(((p.1 : ℝ) + 1) ^ 2 * ε) * (p.2 + 1)) := by
  let f : ℕ × ℕ → ℝ := fun p => exp (-(((p.1 : ℝ) + 1) ^ 2 * ε) * (p.2 + 1))
  have h0 : 0 ≤ f := fun p => (exp_pos _).le
  have hg : ∀ k : ℕ, HasSum (fun N : ℕ => f (k, N)) (quanta (((k : ℝ) + 1) ^ 2 * ε)) := fun k => geom (show 0 < ((k : ℝ) + 1) ^ 2 * ε by positivity)
  exact (summable_prod_of_nonneg h0).2 ⟨fun k => (hg k).summable, (summable_whole hε).congr fun k => ((hg k).tsum_eq).symm⟩

/-- **Whole areas are Planck's quanta**, one kind for each mode `n²`. -/
theorem whole_eq {ε : ℝ} (hε : 0 < ε) : HasSum (fun k : ℕ => quanta (((k : ℝ) + 1) ^ 2 * ε)) (whole ε) := by
  have hs := summable_pairs hε
  have h1 : whole ε = ∑' k : ℕ, quanta (((k : ℝ) + 1) ^ 2 * ε) := by
    rw [whole]
    have e1 : ∀ N : ℕ, heatTrace (ε * (N + 1)) = ∑' k : ℕ, exp (-(((k : ℝ) + 1) ^ 2 * ε) * (N + 1)) := fun N => by
      rw [← (hasSum_heatTrace (show 0 < ε * ((N : ℝ) + 1) by positivity)).tsum_eq]
      exact tsum_congr fun k => by congr 1; ring
    rw [tsum_congr e1, hs.tsum_comm]
    exact tsum_congr fun k => (geom (show 0 < ((k : ℝ) + 1) ^ 2 * ε by positivity)).tsum_eq
  rw [h1]; exact (summable_whole hε).hasSum

/-- What the sum over whole areas is in the unit of the smooth one: the smooth total is `ζ(2)`. -/
def share (ε : ℝ) : ℝ := ε * whole ε

theorem share_eq {ε : ℝ} (hε : 0 < ε) : HasSum (fun k : ℕ => ε * quanta (((k : ℝ) + 1) ^ 2 * ε)) (share ε) := (whole_eq hε).mul_left ε

theorem sq_total : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  simpa using h

/-- **With a smallest area the total is less than the smooth one**, so the unit no longer drops out. -/
theorem share_lt {ε : ℝ} (hε : 0 < ε) : 0 < share ε ∧ share ε < π ^ 2 / 6 := by
  have h := share_eq hε
  have hp : ∀ k : ℕ, 0 < ((k : ℝ) + 1) ^ 2 * ε := fun k => by positivity
  have hle : ∀ k : ℕ, ε * quanta (((k : ℝ) + 1) ^ 2 * ε) < 1 / ((k : ℝ) + 1) ^ 2 := fun k => by
    have h1 := mul_lt_mul_of_pos_left (quanta_lt (hp k)) hε
    have e : ε * (1 / (((k : ℝ) + 1) ^ 2 * ε)) = 1 / ((k : ℝ) + 1) ^ 2 := by field_simp
    rwa [e] at h1
  constructor
  · rw [← h.tsum_eq]; exact h.summable.tsum_pos (fun k => (mul_pos hε (quanta_pos (hp k))).le) 0 (mul_pos hε (quanta_pos (hp 0)))
  · exact hasSum_lt (fun k => (hle k).le) (hle 0) h sq_total

/-- **The smooth law is the limit of a small area.** -/
theorem share_smooth : Tendsto share (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  have hq : ∀ c : ℝ, 0 < c → Tendsto (fun ε => ε * quanta (c * ε)) (𝓝[>] 0) (𝓝 (1 / c)) := fun c hc => by
    have hd : HasDerivAt (fun ε : ℝ => exp (c * ε)) c 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).exp
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun x hx => (ne_of_gt hx : x ≠ 0))).inv₀ hc.ne'
    rw [← one_div] at h1
    refine h1.congr fun ε => ?_
    rw [slope_def_field, mul_zero, exp_zero, sub_zero, inv_div, quanta, mul_one_div]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ)) (f := fun ε (k : ℕ) => ε * quanta (((k : ℝ) + 1) ^ 2 * ε)) (g := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (bound := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)
    summable_sq (fun k => hq _ (by positivity)) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε k
      have hε : 0 < ε := hε
      have hp : 0 < ((k : ℝ) + 1) ^ 2 * ε := by positivity
      rw [norm_of_nonneg (mul_pos hε (quanta_pos hp)).le]
      have h1 := mul_lt_mul_of_pos_left (quanta_lt hp) hε
      have e : ε * (1 / (((k : ℝ) + 1) ^ 2 * ε)) = 1 / ((k : ℝ) + 1) ^ 2 := by field_simp
      rw [e] at h1; exact h1.le)
  rw [sq_total.tsum_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (share_eq hε).tsum_eq

/-- **And a large smallest area stops everything**: the total is at most `π⁴/45` over it. -/
theorem share_le {ε : ℝ} (hε : 0 < ε) : share ε ≤ π ^ 4 / 45 / ε := by
  have h4 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 4) 1).2 hasSum_zeta_four
    simpa using h
  have h5 := h4.mul_left (2 / ε)
  rw [show 2 / ε * (π ^ 4 / 90) = π ^ 4 / 45 / ε by field_simp; norm_num] at h5
  refine hasSum_le (fun k => ?_) (share_eq hε) h5
  have h1 := mul_le_mul_of_nonneg_left (quanta_le (show 0 < ((k : ℝ) + 1) ^ 2 * ε by positivity)) hε.le
  have e : ε * (2 / (((k : ℝ) + 1) ^ 2 * ε) ^ 2) = 2 / ε * (1 / ((k : ℝ) + 1) ^ 4) := by field_simp
  rwa [e] at h1

/-! ## The running with a smallest area -/

/-- The rate at which `u = 1/α` falls when the areas are whole: the smallest is `2πα = 2π/u`. The smooth rate is `1/(3π)`. -/
def hardRate (u : ℝ) : ℝ := 2 / π ^ 3 * share (2 * π / u)

/-- **Now the rate knows `α`**: it is less than the smooth one, and at most `u/45`. -/
theorem hardRate_lt {u : ℝ} (hu : 0 < u) : 0 < hardRate u ∧ hardRate u < 1 / (3 * π) ∧ hardRate u ≤ u / 45 := by
  have hε : 0 < 2 * π / u := by positivity
  have hp := pi_pos
  have hc : 0 < 2 / π ^ 3 := by positivity
  obtain ⟨h1, h2⟩ := share_lt hε
  refine ⟨mul_pos hc h1, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left h2 hc
    rwa [show 2 / π ^ 3 * (π ^ 2 / 6) = 1 / (3 * π) by field_simp; norm_num] at this
  · have := mul_le_mul_of_nonneg_left (share_le hε) hc.le
    rwa [show 2 / π ^ 3 * (π ^ 4 / 45 / (2 * π / u)) = u / 45 by field_simp] at this

/-- **With a smallest area `α` never breaks**: running at that rate, `1/α` cannot reach zero at any scale `T`; it is at least `u(0) e^{−T/45}`. With smooth areas it always did (`ends`). -/
theorem never_breaks {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T)) (hpos : ∀ η ∈ Ioo 0 T, 0 < u η) (hu : ∀ η ∈ Ioo 0 T, HasDerivAt u (-hardRate (u η)) η) :
    u 0 * exp (-(T / 45)) ≤ u T := by
  have hd : ∀ η ∈ Ioo 0 T, HasDerivAt (fun η => u η * exp (η / 45)) (-hardRate (u η) * exp (η / 45) + u η * (exp (η / 45) * (1 / 45))) η := fun η hη =>
    (hu η hη).mul ((hasDerivAt_id' η).div_const 45).exp
  have hm : MonotoneOn (fun η => u η * exp (η / 45)) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hc.mul (by fun_prop)) (fun η hη => ?_) fun η hη => ?_
    · rw [interior_Icc] at hη; exact (hd η hη).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hη
      rw [(hd η hη).deriv]
      have h1 := (hardRate_lt (hpos η hη)).2.2
      have h2 := exp_pos (η / 45)
      nlinarith
  have h := hm (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [zero_div, exp_zero, mul_one] at h
  have h3 : exp (T / 45) * exp (-(T / 45)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc u 0 * exp (-(T / 45)) ≤ u T * exp (T / 45) * exp (-(T / 45)) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = u T := by rw [mul_assoc, h3, mul_one]

end RH.RunningElectron
