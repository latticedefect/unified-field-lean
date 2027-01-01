import Vendor.Whole.Dec31.SixBodies.SixBodies

/-!
# Four, five, six: why the thresholds are there

Tom, 2027-01-01: "mine this". OpenAI's second pair of theorems (family 391, `lean/ComparatorChallenges/SuperhyperbolicEscapeThreshold.lean` at `a2bbc6fd79ca`, copied word for word), and the count of phase volume in §3 of their paper, which says where the numbers come from.

* `AlmostEverywhereAsymptoticVelocity`: with two to four bodies almost every motion lasts for ever and every body has a mean velocity. `PositiveVolumeSuperhyperbolic`: from five on, a set of positive volume lasts for ever and outruns every speed.
* **`three_kinds`**: up to four bodies, motions with velocities; at five, motions that last and have none; from six on, motions that do not last.

**The count.** A pair of speed `V` flies between single bodies at distances `V^(p − 2)`. The volume of states, per unit time, that can make one more flight is `V^(p k − f)`, with `k = d(N − 4) − q + 1`, `f = d(N − 1) − 1 − q`, `q = d(d − 1)/2` (their (3.1)). It must grow. The times `V^(p − 3)` of the flights have a finite sum when `p < 3`.

* **`margin`**: at `p = 3` the exponent is `d(2N − 10 − d) + 4`. It is `1` for six bodies in space (`six_in_space`): they pass by one. It is `0` for five in the plane (`five_in_plane`), which sit exactly on the edge, and `−5` for five in space.
* **`explosive_iff`**: the flux can grow with a finite total time exactly from six bodies on. **`outrun_iff`**: with an infinite one exactly from five on.
* `five_space_power`, `six_space_power`: the cut-offs `6/5` and `3` of their Table 1 are the places where the exponent changes sign.
* **`count_decides_escape`**, **`count_decides_outrun`**: on their theorems, in space, the sign of this one exponent decides whether the set has positive volume.

**Since the same day** all four statements are theorems here (`FiveBodies.lean`, `SixFly.lean`: `count_decides` has no hypothesis).

**Triviality check.** The count is arithmetic. That the count decides is their theorem, in both directions, and is the content of `count_decides_*`; here it is used and not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies

/-! ## 1. OpenAI's statements -/

/-- OpenAI's `almostEverywhereAsymptoticVelocity`: through four bodies, almost every launch is global and has a limiting
position divided by elapsed time in each direction. -/
def AlmostEverywhereAsymptoticVelocity : Prop := ∀ {n d : ℕ} (_ : 2 ≤ n) (_ : n ≤ 4)
    (_ : d = 2 ∨ d = 3) (m : Mass (Fin n)) (_ : ∀ i, 0 < m i),
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f (-t)).1) atTop (𝓝 v))

/-- OpenAI's `positiveVolumeSuperhyperbolic`: from five bodies on, a positive volume of global trajectories has
diameter growing faster than linearly in both time directions. -/
def PositiveVolumeSuperhyperbolic : Prop := ∀ {n d : ℕ} (_ : 5 ≤ n) (_ : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (_ : ∀ i, 0 < m i),
    0 < volume {z : Phase (Fin n) d | ∃ f, IsNewtonianMotion m z univ f ∧
      Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop ∧
      Tendsto (fun t => Metric.diam (range (f (-t)).1) / t) atTop atTop}

/-! ## 2. The count -/

/-- The power of the flight's length in the flux. -/
def room (d N : ℕ) : ℝ := d * (N - 4) - d * (d - 1) / 2 + 1

/-- The power of the speed that is lost. -/
def toll (d N : ℕ) : ℝ := d * (N - 1) - 1 - d * (d - 1) / 2

/-- **The exponent where the total time turns finite.** -/
theorem margin (d N : ℕ) : 3 * room d N - toll d N = d * (2 * N - 10 - d) + 4 := by unfold room toll; ring

theorem six_in_space : 3 * room 3 6 - toll 3 6 = 1 := by rw [margin]; norm_num
theorem five_in_plane : 3 * room 2 5 - toll 2 5 = 0 := by rw [margin]; norm_num
theorem five_in_space : 3 * room 3 5 - toll 3 5 = -5 := by rw [margin]; norm_num

/-- **The flux can grow with a finite total time exactly from six bodies on.** -/
theorem explosive_iff {d N : ℕ} (hd : d = 2 ∨ d = 3) (hN : 2 ≤ N) : (∃ p : ℝ, 2 < p ∧ p < 3 ∧ toll d N < p * room d N) ↔ 6 ≤ N := by
  constructor
  · rintro ⟨p, h2, h3, h⟩
    by_contra hc
    have h5 : N ≤ 5 := by omega
    rcases hd with rfl | rfl <;> interval_cases N <;> norm_num [room, toll] at h <;> linarith
  · intro h6
    have h6' : (6 : ℝ) ≤ N := by exact_mod_cast h6
    refine ⟨14 / 5, by norm_num, by norm_num, ?_⟩
    rcases hd with rfl | rfl <;> norm_num [room, toll] <;> linarith

/-- **With an infinite total time, exactly from five on.** -/
theorem outrun_iff {d N : ℕ} (hd : d = 2 ∨ d = 3) (hN : 2 ≤ N) : (∃ p : ℝ, 3 < p ∧ toll d N < p * room d N) ↔ 5 ≤ N := by
  constructor
  · rintro ⟨p, h3, h⟩
    by_contra hc
    have h5 : N ≤ 4 := by omega
    rcases hd with rfl | rfl <;> interval_cases N <;> norm_num [room, toll] at h <;> linarith
  · intro h5
    have h5' : (5 : ℝ) ≤ N := by exact_mod_cast h5
    refine ⟨11, by norm_num, ?_⟩
    rcases hd with rfl | rfl <;> norm_num [room, toll] <;> linarith

/-- Five bodies in space: the growth power `(p − 2)/(p − 3)` of a flight with flux to spare is below `6/5`. -/
theorem five_space_power {p : ℝ} (hp : 3 < p) : toll 3 5 < p * room 3 5 ↔ (p - 2) / (p - 3) < 6 / 5 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  norm_num [room, toll]
  constructor <;> intro h <;> linarith

/-- Six bodies in space: the growth power `(p − 2)/(3 − p)` is above `3`. -/
theorem six_space_power {p : ℝ} (hp : p < 3) : toll 3 6 < p * room 3 6 ↔ 3 < (p - 2) / (3 - p) := by
  rw [lt_div_iff₀ (by linarith)]
  norm_num [room, toll]
  constructor <;> intro h <;> linarith

/-! ## 3. The count decides -/

variable {N : ℕ} {m : Fin N → ℝ}

/-- **Flights to infinity**: the sign of the exponent decides, on OpenAI's two theorems. -/
theorem count_decides_escape (H₅ : AlmostEverywhereComplete) (H₆ : PositiveVolumeEscape) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (∃ p : ℝ, 2 < p ∧ p < 3 ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} := by
  rw [explosive_iff (Or.inr rfl) h2]
  refine ⟨fun h6 => H₆ (d := 3) h6 (Or.inr rfl) m hm 0 1 le_rfl one_pos, fun h => ?_⟩
  by_contra hc
  refine h.ne' (measure_mono_null ?_ (bs1A_to_five H₅ h2 (by omega) hm))
  rintro z ⟨T, hT, f, hf, hd⟩
  exact ⟨fun i j hij he => hij ((hf.2 0 ⟨le_rfl, hT.1⟩).1 (by rw [hf.1]; exact he)), no_global hT.1 hf hd⟩

/-- To outrun every speed is to have no mean velocity. -/
theorem no_velocity {d : ℕ} {x : ℝ → Config (Fin N) d} (h : Tendsto (fun t => Metric.diam (range (x t)) / t) atTop atTop) : ¬ ∃ v, Tendsto (fun t => t⁻¹ • x t) atTop (𝓝 v) := by
  rintro ⟨v, hv⟩
  have h1 : ∀ᶠ t in atTop, ‖t⁻¹ • x t‖ < ‖v‖ + 1 := hv.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t, h2, h3, ht⟩ := (h1.and ((h.eventually_gt_atTop (2 * (‖v‖ + 1))).and (eventually_gt_atTop 0))).exists
  have h4 : Metric.diam (range (x t)) ≤ 2 * ‖x t‖ := Metric.diam_le_of_forall_dist_le (by positivity) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    linarith [norm_sub_le (x t i) (x t j), norm_le_pi_norm (x t) i, norm_le_pi_norm (x t) j])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← div_eq_inv_mul, div_lt_iff₀ ht] at h2
  rw [lt_div_iff₀ ht] at h3
  nlinarith

/-- Two motions that last for ever from one state are one. -/
theorem global_unique {z : Phase (Fin N) 3} {f g : ℝ → Phase (Fin N) 3} (hf : IsNewtonianMotion m z univ f) (hg : IsNewtonianMotion m z univ g) {t : ℝ} (ht : 0 ≤ t) : f t = g t :=
  unique (curve_of_motion (T := t + 1) ⟨hf.1, fun s _ => hf.2 s (mem_univ s)⟩) (curve_of_motion (T := t + 1) ⟨hg.1, fun s _ => hg.2 s (mem_univ s)⟩) (by rw [hf.1, hg.1]) t ⟨ht, by linarith⟩

/-- **Motions that last and outrun every speed**: the sign of the exponent decides, on OpenAI's two theorems. -/
theorem count_decides_outrun (H₄ : AlmostEverywhereAsymptoticVelocity) (H₅ : PositiveVolumeSuperhyperbolic) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (∃ p : ℝ, 3 < p ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop} := by
  rw [outrun_iff (Or.inr rfl) h2]
  refine ⟨fun h5 => (H₅ (d := 3) h5 (Or.inr rfl) m hm).trans_le (measure_mono fun z ⟨f, h1, h3, _⟩ => ⟨f, h1, h3⟩), fun h => ?_⟩
  by_contra hc
  refine h.ne' (measure_mono_null ?_ (ae_iff.1 (H₄ (d := 3) h2 (by omega) (Or.inr rfl) m hm)))
  rintro z ⟨g, hg, hd⟩ ⟨f, hf, ⟨v, hv⟩, _⟩
  refine no_velocity hd ⟨v, hv.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [global_unique hf hg ht]

/-- **Four, five, six.** -/
theorem three_kinds (H₄ : AlmostEverywhereAsymptoticVelocity) (H₅ : AlmostEverywhereComplete) (H₅' : PositiveVolumeSuperhyperbolic) (H₆ : PositiveVolumeEscape) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (N ≤ 4 → ∀ᵐ z : Phase (Fin N) 3, ∃ f, IsNewtonianMotion m z univ f ∧ ∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
    (N = 5 → (∀ᵐ z : Phase (Fin N) 3, ∃ f, IsNewtonianMotion m z univ f) ∧
      0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ ¬ ∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)}) ∧
    (6 ≤ N → 0 < volume {z : Phase (Fin N) 3 | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z}) := by
  refine ⟨fun h => (H₄ h2 h (Or.inr rfl) m hm).mono fun z ⟨f, h1, h3, _⟩ => ⟨f, h1, h3⟩, fun h => ⟨H₅ h2 h.le (Or.inr rfl) m hm, ?_⟩, fun h => bs1A_fails_from_six H₆ h hm⟩
  exact (H₅' (d := 3) h.ge (Or.inr rfl) m hm).trans_le (measure_mono fun z ⟨f, h1, h3, _⟩ => ⟨f, h1, no_velocity h3⟩)

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.margin
#print axioms RH.ShrinkingPair.explosive_iff
#print axioms RH.ShrinkingPair.outrun_iff
#print axioms RH.ShrinkingPair.count_decides_escape
#print axioms RH.ShrinkingPair.count_decides_outrun
#print axioms RH.ShrinkingPair.three_kinds
