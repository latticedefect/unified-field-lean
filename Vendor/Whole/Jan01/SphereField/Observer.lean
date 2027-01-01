import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Jan01.SphereField.Circle
import Vendor.Whole.Jan01.SphereField.Heat
import Vendor.Whole.Jan01.SphereField.Half
import Vendor.Whole.Jan01.OneConstant.UniverseHorizon
import Vendor.Whole.Jan01.FrontPage.World

/-!
# One observer on the sphere is warm, at the temperature of the horizon

**In plain words.** Take the free field on the sphere, of any dimension from one and any mass above zero. An observer sits still and compares the field with itself a little later. On the sphere "later" is a turn round an axis, and after a full turn everything is back. Reflection positivity turns this circle of
imaginary times into a list of energies with positive weights, so what the observer sees in real time is fixed (`observer_sees`), and it is in heat balance at one temperature and at no other. Nothing is assumed of the vacuum. The temperature is the one of the universe's horizon.

* **`circle_heat`**: for any circle with a mirror: the correlation in imaginary time is that of a positive measure on the energies.
* `Sees k a W`: `W` is the real-time correlation that runs on to `k` in imaginary time. `sees_unique`: there is at most one.
* **`observer_sees`**: on the sphere of radius `1/H` the observer's correlation has exactly one real-time form.
* **`observer_warm`**: it is in heat balance at `β` exactly for `β = 2π/H`.
* **`observer_is_horizon`**: so heat balance of what the observer sees at the temperature `T`, `T = −F′/4π` at the horizon of empty space (`RH.OneConstant.empty_is_inside`), and a horizon that closes smoothly at `T` (`edge_temperature`) are one condition.
* `observer_is_vacuum`: and the same as the balance of any vacuum function of `cosh H(s − t)` (`RH.CascadeBoxes.temperature`).
* **`not_a_world`**: the correlation of the massless conformal field on de Sitter space goes to zero with time. In a world with a list of energies everything comes back (`RH.FrontPage.every_world`). So the universe of this observer is not one of our worlds.

**What it teaches.** The mirror and the closed circle are enough for heat. The mass, the dimension and the vacuum function do not enter.

**What it is not.** The result is classical: Gibbons and Hawking (1977), the vacuum of Bunch and Davies (1978), the reconstruction of Osterwalder and Schrader (1973), for circles Klein and Landau (1981). The observer's test is a mean over the half-plane of one moment, cut off near the horizon, not a value at a point.
It is one correlation of a free field, so one-particle data; the algebra of all observables is not built. `1/H` is put in as the radius; `s` is the mass squared in units of `H²`. `not_a_world` is for the conformal field; that the energies are spread without gaps for every mass when `d ≥ 2` is not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SphereField

open Set Filter Complex MeasureTheory RH.ThermalFlow RH.CascadeBoxes RH.OneConstant RH.DeSitterHole RH.GravityLaw.AdsHole

open scoped Topology Real InnerProductSpace

/-- **A circle with a mirror is warm.** -/
theorem circle_heat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ} {e : ℝ → E} {k : ℝ → ℝ} (ha : 0 < a) (hk : ContinuousOn k (Icc 0 (2 * a)))
    (he : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, ⟪e s, e t⟫_ℝ = k (s + t)) (hs : ∀ α ∈ Icc 0 (2 * a), k (2 * a - α) = k α) :
    ∃ μ : FiniteMeasure ℝ, Integrable (fun x => Real.cosh (a * x)) (μ : Measure ℝ) ∧ ∀ α ∈ Icc 0 (2 * a), wave a μ (α * I) = k α := by
  obtain ⟨μ, hμ⟩ := energies ha hk he
  have c : ∀ β ∈ Icc (-a) a, Integrable (fun x => Real.cosh (β * x)) (μ : Measure ℝ) ∧ ∫ x, Real.cosh (β * x) ∂(μ : Measure ℝ) = k (a + β) := fun β hβ => by
    have h1 := hμ β hβ
    have h2 := hμ (-β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
    have e1 : (fun x => Real.cosh (β * x)) = fun x => (Real.exp (β * x) + Real.exp (-β * x)) / 2 := funext fun x => by rw [Real.cosh_eq, neg_mul]
    rw [e1]
    refine ⟨(h1.1.add h2.1).div_const 2, ?_⟩
    rw [integral_div, integral_add h1.1 h2.1, h1.2, h2.2, show a + -β = 2 * a - (a + β) by ring, hs _ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩]; ring
  refine ⟨μ, (c a ⟨by linarith, le_rfl⟩).1, fun α hα => ?_⟩
  have h := (c (a - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩).2
  rw [show a + (a - α) = 2 * a - α by ring, hs α hα] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show cosh _ = _
  push_cast
  congr 1; linear_combination (α * (x : ℂ)) * I_mul_I

/-- **`W` is what is seen in real time** of the correlation `k` in imaginary time, on a circle of length `2a`. -/
def Sees (k : ℝ → ℝ) (a : ℝ) (W : ℝ → ℂ) : Prop := ∃ F : ℂ → ℂ, ContinuousOn F {z | z.im ∈ Icc 0 (2 * a)} ∧ DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 (2 * a)} ∧
  (∃ C, ∀ z : ℂ, z.im ∈ Icc 0 (2 * a) → ‖F z‖ ≤ C) ∧ (∀ α ∈ Icc 0 (2 * a), F (α * I) = k α) ∧ ∀ t : ℝ, F t = W t

/-- **There is at most one.** -/
theorem sees_unique {k : ℝ → ℝ} {a : ℝ} (ha : 0 < a) {W W' : ℝ → ℂ} (h : Sees k a W) (h' : Sees k a W') : W = W' := by
  obtain ⟨F, c1, d1, -, k1, e1⟩ := h
  obtain ⟨G, c2, d2, -, k2, e2⟩ := h'
  have op : IsOpen {z : ℂ | z.im ∈ Ioo 0 (2 * a)} := isOpen_Ioo.preimage continuous_im
  have pc : IsPreconnected {z : ℂ | z.im ∈ Ioo 0 (2 * a)} := ((convex_Ioo 0 (2 * a)).linear_preimage imLm).isPreconnected
  have im1 : ∀ α : ℝ, ((α : ℂ) * I).im = α := fun α => by simp
  have hz : EqOn (fun z => F z - G z) 0 {z : ℂ | z.im ∈ Ioo 0 (2 * a)} := by
    refine ((d1.sub d2).analyticOnNhd op).eqOn_zero_of_preconnected_of_frequently_eq_zero pc (z₀ := a * I) (by show ((a : ℂ) * I).im ∈ Ioo 0 (2 * a); rw [im1]; exact ⟨ha, by linarith⟩) ?_
    have t1 : Tendsto (fun r : ℝ => ((a + r : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝[≠] (a * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => ((a + r : ℝ) : ℂ) * I := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr h
        have := congrArg Complex.im (show ((a + r : ℝ) : ℂ) * I = a * I from h)
        rw [im1, im1] at this
        have hr : 0 < r := hr
        linarith
    refine t1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT ha] with r hr
    have m : a + r ∈ Icc 0 (2 * a) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    show F _ - G _ = 0
    rw [k1 _ m, k2 _ m, sub_self]
  have cl : closure {z : ℂ | z.im ∈ Ioo 0 (2 * a)} = {z | z.im ∈ Icc 0 (2 * a)} := by
    have := Complex.closure_preimage_im (Ioo 0 (2 * a))
    rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * a)] at this; exact this
  have all := hz.of_subset_closure (c1.sub c2) continuousOn_const (fun z hz => Ioo_subset_Icc_self hz) cl.symm.le
  funext t
  rw [← e1, ← e2]
  exact sub_eq_zero.1 (all (show ((t : ℝ) : ℂ).im ∈ Icc 0 (2 * a) by rw [ofReal_im]; exact ⟨le_rfl, by linarith⟩))

section observer
variable {d : ℕ} (hd : 1 ≤ d) (s : ℝ) [hs : Fact (0 < s)] {H : ℝ}

/-- What the observer sees, by the lapse of the proper time: on the sphere of radius `1/H` the angle is `H` times the time. -/
def lapse (d : ℕ) (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)] (H τ : ℝ) : ℝ := seen d hd s (H * τ)

theorem observer_measure (hH : 0 < H) : ∃ μ : FiniteMeasure ℝ, Integrable (fun x => Real.cosh (π / H * x)) (μ : Measure ℝ) ∧ ∀ α ∈ Icc 0 (2 * (π / H)), wave (π / H) μ (α * I) = lapse d hd s H α := by
  have hp : 0 < π / H := div_pos Real.pi_pos hH
  have sc : ∀ t ∈ Ioo 0 (π / H), H * t ∈ Ioo 0 π := fun t ht => ⟨mul_pos hH ht.1, by have := ht.2; rw [lt_div_iff₀ hH] at this; linarith⟩
  classical
  refine circle_heat (e := fun t => if h : H * t ∈ Ioo 0 π then vec (sphMirror (d := d) (s := s)) (moment hd (H * t)) (moment_half hd h) else 0) hp ((seen_cont hd).comp (by fun_prop)).continuousOn
    (fun t ht r hr => ?_) fun α _ => ?_
  · simp only [dif_pos (sc t ht), dif_pos (sc r hr)]
    rw [moments_inner hd (sc t ht) (sc r hr), lapse, mul_add]
  · rw [lapse, lapse, ← seen_neg hd (H * α), ← seen_full hd (-(H * α))]
    congr 1; field_simp; ring

/-- **What the observer sees in real time** exists and is one. -/
theorem observer_sees (hH : 0 < H) : ∃! W, Sees (lapse d hd s H) (π / H) W := by
  obtain ⟨μ, hi, hk⟩ := observer_measure hd s hH
  have hp : 0 < π / H := div_pos Real.pi_pos hH
  have ex : Sees (lapse d hd s H) (π / H) fun t => wave (π / H) μ t := ⟨wave (π / H) μ, wave_cont hi, wave_diff hi, ⟨_, fun _ hz => wave_le hi hz⟩, hk, fun _ => rfl⟩
  exact ⟨_, ex, fun W hW => sees_unique hp hW ex⟩

/-- **The observer is warm at `β = 2π/H` and at no other temperature**, for every mass and every dimension. -/
theorem observer_warm (hH : 0 < H) {W : ℝ → ℂ} (hW : Sees (lapse d hd s H) (π / H) W) {β : ℝ} (hβ : 0 < β) : Heat β W ↔ β = 2 * π / H := by
  obtain ⟨μ, hi, hk⟩ := observer_measure hd s hH
  have hp : 0 < π / H := div_pos Real.pi_pos hH
  have e := sees_unique hp hW ⟨wave (π / H) μ, wave_cont hi, wave_diff hi, ⟨_, fun _ hz => wave_le hi hz⟩, hk, fun _ => rfl⟩
  have m : π / H ∈ Icc 0 (2 * (π / H)) := ⟨hp.le, by linarith⟩
  have k0 := hk 0 ⟨le_rfl, by linarith⟩
  rw [ofReal_zero, zero_mul] at k0
  rw [e, wave_heat_iff hi hp m (by
    rw [hk _ m, k0, lapse, lapse, mul_div_cancel₀ _ hH.ne', mul_zero]
    intro h; exact (seen_falls hd (s := s)).ne (by exact_mod_cast h)) hβ, mul_div_assoc]

/-- **The observer's temperature is the horizon's**: heat balance of what is seen at `T`, the slope of empty space at its horizon, and the horizon that closes smoothly at `T`, are one condition. -/
theorem observer_is_horizon (hH : 0 < H) {W : ℝ → ℂ} (hW : Sees (lapse d hd s H) (π / H) W) {T : ℝ} (hT : 0 < T) :
    (Heat (1 / T) W ↔ T = -slope (1 / H, H)) ∧ (Heat (1 / T) W ↔ IsInnerTemperature (stat (n := 1) 1 1 (F4 (mass (1 / H, H)) H)) 1 (1 / H) T) := by
  have h := empty_is_inside hH
  have h1 : Heat (1 / T) W ↔ T = -slope (1 / H, H) := by
    rw [observer_warm hd s hH hW (by positivity), h.2.2.1, div_eq_div_iff hT.ne' hH.ne', eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  exact ⟨h1, h1.trans (edge_temperature h.1 T).symm⟩

/-- **And the same as the balance of a vacuum function** of `cosh H(s − t)`. -/
theorem observer_is_vacuum (hH : 0 < H) {W : ℝ → ℂ} (hW : Sees (lapse d hd s H) (π / H) W) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F slit) (hs : Tendsto (fun w => ‖F w‖) (𝓝[slit] 1) atTop) {T : ℝ} (hT : 0 < T) :
    Heat (1 / T) W ↔ Balanced (1 / T) (vac H F) := by
  rw [(observer_is_horizon hd s hH hW hT).1, (empty_is_inside hH).2.2.1, (temperature hH hF hs hT).1]

end observer

/-! ## Not a world with a list of energies -/

/-- The correlation of the massless conformal field, `ε` off the real times. -/
def conf (H : ℝ) (c : ℂ) (ε t : ℝ) : ℂ := vac H (fun w => c / (1 - w)) (t + ε * I)

theorem conf_fades {H : ℝ} (hH : 0 < H) (c : ℂ) (ε : ℝ) : Tendsto (conf H c ε) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => ‖1 - cosh (H * ((t : ℂ) + ε * I))‖) atTop atTop := by
    have h2 : Tendsto (fun t : ℝ => Real.sinh (H * t) - 1) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hH)
      filter_upwards [eventually_ge_atTop 0] with t ht using Real.self_le_sinh_iff.2 (by positivity)
    refine tendsto_atTop_mono (fun t => ?_) h2
    have h3 : Real.sinh (H * t) ≤ ‖cosh (H * ((t : ℂ) + ε * I))‖ := by
      have r : ((H : ℂ) * ((t : ℂ) + ε * I)).re = H * t := by simp
      rw [Complex.cosh, norm_div, Complex.norm_ofNat, Real.sinh_eq]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have := norm_sub_norm_le (cexp (H * ((t : ℂ) + ε * I))) (-cexp (-(H * ((t : ℂ) + ε * I))))
      rwa [norm_neg, sub_neg_eq_add, norm_exp, norm_exp, neg_re, r] at this
    have h4 := norm_sub_norm_le (cosh (H * ((t : ℂ) + ε * I))) 1
    rw [norm_sub_rev, norm_one] at h4
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h5 := (h1.inv_tendsto_atTop).const_mul ‖c‖
  rw [mul_zero] at h5
  exact h5.congr fun t => by rw [conf, vac, norm_div]; rfl

/-- **The observer's universe is not a world with a list of energies**: no state of such a world has the correlation of the massless conformal field on de Sitter space. -/
theorem not_a_world {H : ℝ} (hH : 0 < H) {c : ℂ} (hc : c ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 (2 * π / H)) (W : RH.FrontPage.World) (φ : W.State) (a b : W.Observable) :
    ¬ ∀ t, φ.mean (a * W.later t b) = conf H c ε t := fun h => by
  have r := (RH.FrontPage.every_world W).returns φ a b
  have e : (fun t => φ.mean (a * W.later t b)) = conf H c ε := funext h
  rw [e] at r
  have z := r.still (conf_fades hH c ε) 0
  have m : cosh (H * ((0 : ℝ) + ε * I)) ∈ slit := cosh_mem hH (by show (((0 : ℝ) : ℂ) + ε * I).im ∈ Ioo 0 (2 * π / H); simpa using hε)
  rw [conf, vac, div_eq_zero_iff] at z
  rcases z with z | z
  · exact hc z
  · exact m (by rw [← sub_eq_zero.1 z]; simp)

end RH.SphereField
