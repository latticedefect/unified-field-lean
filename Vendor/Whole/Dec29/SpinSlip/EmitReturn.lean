import Vendor.Whole.Dec26.ScratchAlpha.WilsonZeta
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec29.SpinSlip.SpinSlip

/-!
# What a kicked electron gives off and what it takes back are the sides of one right triangle, and its angle is the Wick angle

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics; "given off" and "taken back" are readings, and the size of `α` is put in.

Tom, 2026-12-29: "alpha relates to the probbabilt of an electron absorbing or emitting a photon"; "you don't nkow the electorn"; "Prove it in Lean".

**What the tree had**, used here by name. The bend `η coth η − 1` of a line kicked by the rapidity `η` (`RH.RunningElectron.bend`), put in there as the light it gives off; the anomaly `α/2π · η/sinh η` (`anomaly`,
`wobble`); light's two tori over every area, with no angle and with the angle `π` (`run_and_wobble`); the Gudermannian and the Wick angle of a step
(`WickAngle.gd`, `cos_gd`, `sin_gd`, `wickAngle`, `cos_wickAngle`). Beside these, not used in a proof: `free_cannot`, a free electron neither emits nor absorbs.

* **What is given off, from the current.** `kick η c`: minus the square of the classical current `u'/(u'·n) − u/(u·n)` of a charge at rest that is kicked to the rapidity `η`, seen from the direction with cosine `c`.
  `kick_sideways`: it is `(sinh η/(cosh η − c sinh η))² (1 − c²)`, nothing straight ahead and nothing straight behind. **`kick_integral`**: over all directions it is `4 (η coth η − 1)`, four times the tree's bend.
  `given α η`: the mean number of photons for each e-fold of frequency, `(α/2π)` times that integral over `c`; **`given_eq`**: `(2α/π)(η coth η − 1)`. `given_free`: with no kick it is nothing.
* **The law.** `out η = η coth η`, `back η = η/sinh η`. **`law`**: `out² − back² = η²`. **`law_measured`**: the same for the photons given off and the anomaly, for every `α ≠ 0`.
  **`tori_law`**: so light's torus with no angle and light's torus with the angle `π`, over every area, have squares that differ by `η²`.
* **The triangle.** **`triangle`**: `back = out · cos (gd η)` and `η = out · sin (gd η)`. **`share_step`**: for the kick `η = ½ log q` of a step at `q` the share that comes back is `cos (wickAngle q) = 2√q/(q + 1)`,
  the contraction of the tree's step; `share_two`: at `q = 2` it is `2√2/3`.
* **The split.** `out_mono`, `back_anti`: the harder the kick, the more is given off and the less comes back. `back_rest`, `given_rest`: as the kick goes to nothing all of it comes back and nothing is given off.

**What it teaches.** The kick fixes how light is split between leaving and coming back, by a right triangle whose angle is the Wick turn of the kick. `α` is only the size of the triangle's unit, the same for both sides, so the
law holds for every `α` and can select none.

**Triviality check.** `law` is `cosh² − sinh² = 1`, and `triangle` is the same in the Gudermannian. The content is `kick_integral`, which gets the bend from the current instead of putting it in, and that the tree's three objects, the
bend, the anomaly and the step's contraction, are the three parts of one triangle. The current of a kicked charge and the count of photons from it are classical and put in.

The count of photons is Poisson's, which turns the mean number into a chance: `PhotonCount.lean`, beside this file. What is not here: recoil, and more than one loop; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set Filter Topology MeasureTheory RH.RunningElectron

/-! ## What is given off -/

/-- `u'·n`, for the charge kicked to the rapidity `η` and the direction with cosine `c`. -/
def ahead (η c : ℝ) : ℝ := cosh η - sinh η * c

/-- Minus the square of the current `u'/(u'·n) − u/(u·n)`, time part and part along the kick; `u` is at rest. -/
def kick (η c : ℝ) : ℝ := (sinh η / ahead η c) ^ 2 - (cosh η / ahead η c - 1) ^ 2

theorem ahead_pos (η : ℝ) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : 0 < ahead η c := by
  have h3 : |sinh η| < cosh η := abs_lt.2 ⟨by linarith [exp_pos η, cosh_add_sinh η], sinh_lt_cosh η⟩
  have h4 : sinh η * c ≤ |sinh η| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩))
  rw [ahead]; linarith

/-- **Nothing straight ahead, nothing straight behind**: the light goes out to the sides, as `1 − c²`. -/
theorem kick_sideways (η : ℝ) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : kick η c = (sinh η / ahead η c) ^ 2 * (1 - c ^ 2) := by
  have h := (ahead_pos η h1 h2).ne'
  have e : cosh η / ahead η c - 1 = c * (sinh η / ahead η c) := by field_simp; rw [ahead]; ring
  rw [kick, e]; ring

theorem kick_eq (η : ℝ) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : kick η c = 2 * cosh η / ahead η c - 1 / ahead η c ^ 2 - 1 := by
  have h := (ahead_pos η h1 h2).ne'
  rw [kick]; field_simp; linear_combination -cosh_sq η

/-- **Over all directions the kicked charge gives off four times the tree's bend.** -/
theorem kick_integral {η : ℝ} (hη : 0 < η) : ∫ c in (-1 : ℝ)..1, kick η c = 4 * bend η := by
  have hs := sinh_pos_iff.2 hη
  have h11 : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  let P : ℝ → ℝ := fun c => -(2 * cosh η / sinh η) * log (ahead η c) - 1 / (sinh η * ahead η c) - c
  have hd : ∀ c ∈ uIcc (-1 : ℝ) 1, HasDerivAt P (kick η c) c := fun c hc => by
    rw [h11] at hc
    have ha := ahead_pos η hc.1 hc.2
    have h0 : HasDerivAt (fun c => ahead η c) (-sinh η) c := by
      simpa [ahead] using ((hasDerivAt_id' c).const_mul (sinh η)).const_sub (cosh η)
    have h1 := (h0.log ha.ne').const_mul (-(2 * cosh η / sinh η))
    have h2 := ((h0.const_mul (sinh η)).fun_inv (by positivity : sinh η * ahead η c ≠ 0))
    refine (((h1.fun_sub h2).fun_sub (hasDerivAt_id' c)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp only [P, one_div])
    rw [kick_eq η hc.1 hc.2]
    have := ha.ne'
    field_simp
  have hi : IntervalIntegrable (fun c => kick η c) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [h11]
    have hc : ContinuousOn (fun c => ahead η c) (Icc (-1) 1) := by unfold ahead; fun_prop
    have hn : ∀ c ∈ Icc (-1 : ℝ) 1, ahead η c ≠ 0 := fun c hc => (ahead_pos η hc.1 hc.2).ne'
    unfold kick
    exact ((continuousOn_const.div hc hn).pow 2).sub (((continuousOn_const.div hc hn).sub continuousOn_const).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have e1 : ahead η 1 = exp (-η) := by rw [ahead, ← cosh_sub_sinh]; ring
  have e2 : ahead η (-1) = exp η := by rw [ahead, ← cosh_add_sinh]; ring
  have e3 : exp η * exp (-η) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e4 : exp η - exp (-η) = 2 * sinh η := by rw [sinh_eq]; ring
  simp only [P, e1, e2, log_exp, bend, coth]
  have h1 := (exp_pos η).ne'
  have h2 := (exp_pos (-η)).ne'
  have h3 := hs.ne'
  have e5 : 1 / (sinh η * exp (-η)) - 1 / (sinh η * exp η) = 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_iff (by positivity)]
    linear_combination sinh η * e4 - 2 * sinh η ^ 2 * e3
  linear_combination -e5

/-- The mean number of photons a kick gives off for each e-fold of frequency, with the coupling `α`. -/
def given (α η : ℝ) : ℝ := α / (2 * π) * ∫ c in (-1 : ℝ)..1, kick η c

/-- **It is `(2α/π)(η coth η − 1)`.** -/
theorem given_eq (α : ℝ) {η : ℝ} (hη : 0 < η) : given α η = 2 * α / π * bend η := by
  have := pi_pos.ne'
  rw [given, kick_integral hη]; field_simp; ring

/-- **With no kick nothing is given off**, whatever `α` is. -/
theorem given_free (α : ℝ) : given α 0 = 0 := by simp [given, kick, ahead]

/-! ## The law -/

/-- What gets away, with the straight line's `1`: `η coth η`. -/
def out (η : ℝ) : ℝ := η * coth η

/-- What comes back: `η/sinh η`. -/
def back (η : ℝ) : ℝ := η / sinh η

/-- **The law**: `out² − back² = η²`. -/
theorem law {η : ℝ} (hη : 0 < η) : out η ^ 2 - back η ^ 2 = η ^ 2 := by
  have hs := (sinh_pos_iff.2 hη).ne'
  rw [out, back, coth]; field_simp; linear_combination cosh_sq η

theorem given_out {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) : 1 + π * given α η / (2 * α) = out η := by
  have := pi_pos.ne'
  rw [given_eq α hη, bend, out]; field_simp; ring

theorem anomaly_back {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) : 2 * π * anomaly α η / α = back η := by
  have := pi_pos.ne'
  rw [wobble α hη, back]; field_simp

/-- **The law for the photons given off and the anomaly**: it holds for every `α`, so it selects none. -/
theorem law_measured {η : ℝ} (hη : 0 < η) : ∀ α ≠ 0, (1 + π * given α η / (2 * α)) ^ 2 - (2 * π * anomaly α η / α) ^ 2 = η ^ 2 :=
  fun _ hα => by rw [given_out hα hη, anomaly_back hα hη, law hη]

/-- **Light's two tori**: over every area, the squares of the one with no angle and of the one with the angle `π` differ by `η²`. -/
theorem tori_law {η : ℝ} (hη : 0 < η) :
    ((η / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(η / π) ^ 2 * A) * light 0 A) ^ 2 - ((η / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(η / π) ^ 2 * A) * light π A) ^ 2 = η ^ 2 := by
  rw [← (run_and_wobble hη).1, ← (run_and_wobble hη).2]; exact law hη

/-! ## The triangle -/

/-- **A right triangle**: `out` is its longest side, `back` and the kick are the other two, and its angle is the Wick turn of the kick. -/
theorem triangle {η : ℝ} (hη : 0 < η) : back η = out η * cos (WickAngle.gd η) ∧ η = out η * sin (WickAngle.gd η) := by
  have hs := (sinh_pos_iff.2 hη).ne'
  have hc := (cosh_pos η).ne'
  rw [WickAngle.cos_gd, WickAngle.sin_gd, tanh_eq_sinh_div_cosh, out, back, coth]
  constructor <;> field_simp

/-- **The share that comes back from the kick of a step at `q`** is the cosine of the step's Wick angle, `2√q/(q + 1)`: the step's contraction. -/
theorem share_step {q : ℝ} (hq : 1 < q) : back (log q / 2) / out (log q / 2) = cos (WickAngle.wickAngle q) ∧ cos (WickAngle.wickAngle q) = 2 * √q / (q + 1) := by
  have hη : 0 < log q / 2 := by have := log_pos hq; linarith
  have h0 : out (log q / 2) ≠ 0 := by
    rw [out, coth]
    exact (mul_pos hη (div_pos (cosh_pos _) (sinh_pos_iff.2 hη))).ne'
  refine ⟨?_, WickAngle.cos_wickAngle (by linarith)⟩
  rw [(triangle hη).1, mul_div_cancel_left₀ _ h0]; rfl

/-- At `q = 2`, twice the magic angle less a right angle, the share is `2√2/3`. -/
theorem share_two : back (log 2 / 2) / out (log 2 / 2) = 2 * √2 / 3 ∧ WickAngle.wickAngle 2 = 2 * WickAngle.magicAngle - π / 2 := by
  obtain ⟨h1, h2⟩ := share_step (q := 2) (by norm_num)
  exact ⟨by rw [h1, h2]; norm_num, WickAngle.wickAngle_two⟩

/-! ## The split -/

/-- `sinh η < η cosh η`. -/
theorem sinh_lt {η : ℝ} (hη : 0 < η) : sinh η < η * cosh η := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x := fun x =>
    (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).fun_sub (hasDerivAt_sinh x)).congr_deriv (by ring)
  have hm : StrictMonoOn (fun x : ℝ => x * cosh x - sinh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; exact mul_pos hx (sinh_pos_iff.2 hx)
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hη.le) hη
  simp at this; linarith

/-- **A real kick gives off light**, for a positive `α`. -/
theorem given_pos {α η : ℝ} (hα : 0 < α) (hη : 0 < η) : 0 < given α η := by
  have hs := sinh_pos_iff.2 hη
  have hb : 0 < bend η := by
    rw [bend, coth, ← mul_div_assoc, sub_pos, lt_div_iff₀ hs, one_mul]; exact sinh_lt hη
  rw [given_eq α hη]; positivity

/-- **The harder the kick, the less comes back.** -/
theorem back_anti : StrictAntiOn back (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt back ((sinh x - x * cosh x) / sinh x ^ 2) x := fun x hx =>
    ((hasDerivAt_id' x).div (hasDerivAt_sinh x) (sinh_pos_iff.2 hx).ne').congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hs := sinh_pos_iff.2 hx
  rw [(hd x hx).deriv]
  exact div_neg_of_neg_of_pos (by linarith [sinh_lt hx]) (by positivity)

/-- **The harder the kick, the more gets away.** -/
theorem out_mono : StrictMonoOn out (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt out ((sinh x * cosh x - x) / sinh x ^ 2) x := fun x hx => by
    have hs := (sinh_pos_iff.2 hx).ne'
    refine ((hasDerivAt_id' x).mul ((hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp; linear_combination -x * cosh_sq x
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx' : 0 < x := hx
  have hs := sinh_pos_iff.2 hx'
  rw [(hd x hx).deriv]
  refine div_pos ?_ (by positivity)
  nlinarith [self_lt_sinh_iff.2 hx', one_le_cosh x]

/-- **As the kick goes to nothing all of it comes back**: the anomaly's `2π anomaly/α` goes to `1`, the slip to `α`. -/
theorem back_rest : Tendsto back (𝓝[>] 0) (𝓝 1) := by
  have h := (sinh_ratio 1).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun x => ?_
  rw [one_mul, inv_div, back]

/-- And nothing is given off. -/
theorem given_rest (α : ℝ) : Tendsto (given α) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto cosh (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have := (continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))); rwa [cosh_zero] at this
  have h := (((hc.mul back_rest).sub_const 1).const_mul (2 * α / π))
  rw [one_mul, sub_self, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [given_eq α hx, bend, back, coth]; ring

end RH.SpinSlip

end
