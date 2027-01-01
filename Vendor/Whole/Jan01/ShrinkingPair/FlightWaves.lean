import Vendor.Whole.Jan01.ShrinkingPair.SixFly
import Vendor.Whole.Jan01.PairWaves.Interference

/-!
# The waves of the flight: what six bodies send, and what a speed limit does to it

Tom, 2027-01-01: "look at what we have in the tree the pshysics should show you the wavena nd interfences". The tree has the waves of two bodies on a circle (`RH.PairWaves`, join 870) and the flight of six (`RH.ShrinkingPair.six_fly_off`). They meet in one sum, `Σ m x x`: its second change is the source of the wave, and its trace is the sum in the energy identity (`virial`).

* **`first_silent`**: for any number of bodies under Newton's pull, on any path, the first-order waves cancel at every instant. `first_cancels` is this for two bodies on a circle. So the flight of six bodies sends no such wave, up to its very end (`first_moment_line`: `Σ m x` moves on a straight line at a constant speed).
* **`trace_is_energy`**: at the next order the trace of the source is `4K − 2U`, the Lagrange–Jacobi sum. **`source_diverges`**: in every flight to infinity it passes every bound before the end. `trace_capped`: with every speed at most `c` it is never above `2Mc²`.
* **`strain_is_the_well`**: for two bodies on Kepler's circle the strain is `4U/R`, with `U` the depth of the well. It is the well that pays for the flight (`well_deepens`: it has no bottom there).
* **`strain_is_speeds`**, `face_on_speeds`: it is also `4 M v₀ v₁/R`, the product of the two bodies' speeds. **`strain_capped`**: so with both slower than light the strain is below `4M/R`, twice the pair's horizon over the distance. **`strain_outside_horizon`**: outside its own horizon the pair's strain is at most `M/2R`. `newton_has_no_cap`: in Newton's mechanics there is no bound.

**What it teaches.** What pays for the flight and what makes the wave loud are one number, the depth of the well. The speed limit that ends the flight also puts a ceiling on the wave.

**Triviality check.** Each proof is short: momentum is conserved, `virial` is known, and the strain of a Kepler pair is `face_on` with Kepler's law put in. New is the join.

**Where the rest is.** A detector does not feel the trace. It feels the part of the source across the line of sight with the trace taken out; for any number of bodies seen from above that is `strain_is_holonomy` (`Holonomy.lean`). The source formula is the one for slow bodies and is put in here. For two bodies on Kepler's circle it is derived from Einstein's first-order equations in `PairWaves/Pair.lean` (`pair_quadrupole`, `formula_derived`), up to an error that goes to zero beside the wave as the orbit gets wide (`wide_pair`).

**Not here.** That the part a detector feels passes every bound in a flight: `source_diverges` is about the trace. Before the end of a flight some body is faster than light (`leaves_newton`), so near the end the formula says what Newton's bodies would send and not what real ones do. The energy that the wave takes from the bodies.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.FlightWaves

open Set Filter Topology RH.ColeyProblems RH.SixBodies RH.PairWaves RH.KerrComplexTime
open RH.GravityLaw (Coord)
open RH.GravityLaw.Linearised (space radius)
open scoped InnerProductSpace

variable {N : ℕ} {m : Fin N → ℝ} {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3}

/-! ## 1. At the first order nothing is sent -/

/-- **The first-order waves of any number of bodies cancel**: the second change of `Σ m x` is zero at every instant, on any path. -/
theorem first_silent (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => ∑ i, m i • q t i) (∑ i, m i • v t i) (Ici 0) t ∧ HasDerivWithinAt (fun t => ∑ i, m i • v t i) 0 (Ici 0) t := by
  refine ⟨HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pi.1 (h.2.2 t ht).2.1 i).const_smul (m i), ?_⟩
  rw [← sum_accel m (q t)]
  exact HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pi.1 (h.2.2 t ht).2.2 i).const_smul (m i)

/-- `Σ m x` moves on a straight line at a constant speed. -/
theorem first_moment_line (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) : ∑ i, m i • q t i = ∑ i, m i • x₀ i + t • ∑ i, m i • v₀ i := by
  have hI : ∀ s ∈ Icc 0 t, s ∈ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hv : ∀ s ∈ Icc 0 t, ∑ i, m i • v s i = ∑ i, m i • v₀ i := fun s hs => by
    have := constant_of_has_deriv_right_zero (f := fun t => ∑ i, m i • v t i) (a := 0) (b := t) (fun r hr => (first_silent h (hI r hr)).2.continuousWithinAt.mono Icc_subset_Ici_self)
      (fun r hr => (first_silent h (hI r ⟨hr.1, hr.2.le⟩)).2.mono (Ici_subset_Ici.2 hr.1)) s hs
    simpa [h.2.1] using this
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => ∑ i, m i • q s i - s • ∑ i, m i • v₀ i) 0 (Ici 0) s := fun s hs => by
    have h1 := (first_silent h (hI s hs)).1.sub ((hasDerivWithinAt_id s (Ici 0)).smul_const (∑ i, m i • v₀ i))
    rw [hv s hs, one_smul, sub_self] at h1
    exact h1
  have := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun r hr => (hd r hr).continuousWithinAt.mono Icc_subset_Ici_self) (fun r hr => (hd r ⟨hr.1, hr.2.le⟩).mono (Ici_subset_Ici.2 hr.1)) t (right_mem_Icc.2 ht.1)
  simp only [h.1, zero_smul, sub_zero] at this
  exact sub_eq_iff_eq_add.1 this

/-! ## 2. The source at the second order, and the energy -/

/-- The source of the wave, as `RH.PairWaves.moment` for two bodies: the second moment `Σ m x_j x_k`. -/
def second (m : Fin N → ℝ) (x : Fin N → E3) (j k : Fin 3) : ℝ := ∑ i, m i * (x i j * x i k)

/-- Its second change under Newton's pull. The wave is twice this over the distance (`RH.PairWaves.sourceWave_space`). -/
def source (m : Fin N → ℝ) (x v : Fin N → E3) (j k : Fin 3) : ℝ := ∑ i, m i * (2 * (v i j * v i k) + accel m x i j * x i k + x i j * accel m x i k)

/-- The source is the second change of the second moment. -/
theorem source_is_second_change (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) (j k : Fin 3) :
    HasDerivWithinAt (fun t => second m (q t) j k) (∑ i, m i * (v t i j * q t i k + q t i j * v t i k)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => ∑ i, m i * (v t i j * q t i k + q t i j * v t i k)) (source m (q t) (v t) j k) (Ici 0) t := by
  have hq := fun i l => coord_deriv (h.2.2 t ht).2.1 i l
  have hv := fun i l => coord_deriv (h.2.2 t ht).2.2 i l
  refine ⟨HasDerivWithinAt.fun_sum fun i _ => ((hq i j).mul (hq i k)).const_mul (m i), ?_⟩
  refine HasDerivWithinAt.fun_sum fun i _ => ((((hv i j).mul (hq i k)).add ((hq i j).mul (hv i k))).const_mul (m i)).congr_deriv ?_
  ring

/-- **The trace of the source is the energy's sum `4K − 2U`** (`virial`). -/
theorem trace_is_energy (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) : ∑ j, source m (q t) (v t) j j = 4 * kin m (v t) - 2 * pull m (q t) := by
  have h1 : HasDerivWithinAt (fun t => ∑ j : Fin 3, ∑ i, m i * (v t i j * q t i j + q t i j * v t i j)) (∑ j, source m (q t) (v t) j j) (Ici 0) t := HasDerivWithinAt.fun_sum fun j _ => (source_is_second_change h ht j j).2
  have e : (fun t => ∑ j : Fin 3, ∑ i, m i * (v t i j * q t i j + q t i j * v t i j)) = fun t => ∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ) := by
    funext s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, ← Finset.mul_sum, Finset.mul_sum (a := 2)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [e] at h1
  exact (uniqueDiffOn_Ici 0 t ht.1).eq_deriv _ h1 (virial h ht).2

/-- In a flight the kinetic energy passes every bound. -/
theorem kin_diverges (hm : ∀ i, 0 < m i) (hT : 0 < T) (h : FliesOff m T x₀ v₀ q v) : Tendsto (fun t => kin m (v t)) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hW := invMass_nonneg hm
  filter_upwards [speeds_diverge hm hT h (√(2 * (invMass m + 1) * |b|))] with t ⟨i, hi⟩
  have h1 : 2 * (invMass m + 1) * |b| < ‖v t i‖ ^ 2 := (Real.sqrt_lt_sqrt_iff (by positivity)).1 (by rwa [Real.sqrt_sq (norm_nonneg _)])
  have h2 := speed_sq_le hm (v t) i
  have h3 := kin_nonneg hm (v t)
  have h4 : (invMass m + 1) * |b| ≤ (invMass m + 1) * kin m (v t) := by nlinarith
  exact (le_abs_self b).trans (le_of_mul_le_mul_left h4 (by linarith))

/-- **The well that pays for the flight has no bottom.** -/
theorem well_deepens (hm : ∀ i, 0 < m i) (hT : 0 < T) (h : FliesOff m T x₀ v₀ q v) : Tendsto (fun t => pull m (q t)) (𝓝[<] T) atTop := by
  refine (tendsto_atTop_add_const_right _ (-energy m x₀ v₀) (kin_diverges hm hT h)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  have := energy_conserved h.1 ht
  unfold energy at this ⊢
  linarith

/-- **In every flight to infinity the source of the wave passes every bound before the end.** -/
theorem source_diverges (hm : ∀ i, 0 < m i) (hT : 0 < T) (h : FliesOff m T x₀ v₀ q v) : Tendsto (fun t => ∑ j, source m (q t) (v t) j j) (𝓝[<] T) atTop := by
  refine (tendsto_atTop_add_const_right _ (2 * energy m x₀ v₀) ((kin_diverges hm hT h).const_mul_atTop two_pos)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [trace_is_energy h.1 ht]
  have := energy_conserved h.1 ht
  unfold energy at this ⊢
  linarith

/-- **With a speed limit it does not**: with every speed at most `c` the trace is at most `2Mc²`. -/
theorem trace_capped (hm : ∀ i, 0 < m i) (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) {c : ℝ} (hv : ∀ i, ‖v t i‖ ≤ c) : ∑ j, source m (q t) (v t) j j ≤ 2 * (∑ i, m i) * c ^ 2 := by
  rw [trace_is_energy h ht]
  have h1 := pull_nonneg hm (q t)
  have h2 : ∑ i, m i * ‖v t i‖ ^ 2 ≤ (∑ i, m i) * c ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (hm i).le
  unfold kin
  linarith

/-- **Six bodies**: some flight sends nothing at the first order from start to end, and its source at the second order passes every bound in less than one unit of time. -/
theorem six_bodies_source (hN : 6 ≤ N) (hm : ∀ i, 0 < m i) :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∃ x₀ v₀ q v, FliesOff m T x₀ v₀ q v ∧ (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ∑ i, m i • v t i) 0 (Ici 0) t) ∧ Tendsto (fun t => ∑ j, source m (q t) (v t) j j) (𝓝[<] T) atTop := by
  obtain ⟨z, T, hT, f, hf, hd⟩ := MeasureTheory.nonempty_of_measure_ne_zero (six_fly_off (d := 3) hN (Or.inr rfl) m hm 0 1 le_rfl one_pos).ne'
  have h : FliesOff m T z.1 z.2 (fun t => (f t).1) fun t => (f t).2 := ⟨solution_of_motion hf, hd⟩
  exact ⟨T, hT, _, _, _, _, h, fun t ht => (first_silent h.1 ht).2, source_diverges hm hT.1 h⟩

/-! ## 3. The pair on Kepler's circle -/

section pair
variable {m : Fin 2 → ℝ}

/-- The velocity of body `i` of the pair, as in `kepler_third`. -/
def bodyVel (m : Fin 2 → ℝ) (r Ω t : ℝ) (i : Fin 2) : E3 := arm m r i • dir' Ω t

theorem norm_dir' (Ω t : ℝ) : ‖dir' Ω t‖ = |Ω| := by
  have h : ‖dir' Ω t‖ ^ 2 = Ω ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dir', mul_pow]
    linear_combination Ω ^ 2 * Real.sin_sq_add_cos_sq (Ω * t)
  rw [← Real.sqrt_sq (norm_nonneg (dir' Ω t)), h, Real.sqrt_sq_eq_abs]

theorem dist_pair (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) : ‖body m r Ω t 1 - body m r Ω t 0‖ = r := by
  rw [body, body, ← sub_smul, arm_sub hm, norm_smul, norm_dir, mul_one, norm_neg, Real.norm_of_nonneg hr.le]

/-- The depth of the pair's well. -/
theorem pull_pair (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) : pull m (body m r Ω t) = m 0 * m 1 / r := by
  have h1 := dist_pair hm hr Ω t
  have h2 : ‖body m r Ω t 0 - body m r Ω t 1‖ = r := by rw [norm_sub_rev, h1]
  simp only [pull, Fin.sum_univ_two, if_true, one_ne_zero, zero_ne_one, if_false, h1, h2]
  ring

/-- **The strain is four times the depth of the well, over the distance.** The left side is the strain of `RH.PairWaves.face_on`. -/
theorem strain_is_the_well (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t R : ℝ) : 4 * m 0 * m 1 / (r * R) = 4 * pull m (body m r Ω t) / R := by
  rw [pull_pair hm hr, mul_div_assoc', div_div, mul_assoc]

/-- **On Kepler's circle the depth of the well is the whole mass times the product of the two speeds.** -/
theorem strain_is_speeds (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) : m 0 * m 1 / r = (m 0 + m 1) * (‖bodyVel m r Ω t 0‖ * ‖bodyVel m r Ω t 1‖) := by
  have h0 := hm 0
  have h1 := hm 1
  have hM : 0 < m 0 + m 1 := add_pos h0 h1
  have e : ‖bodyVel m r Ω t 0‖ * ‖bodyVel m r Ω t 1‖ = m 0 * m 1 / (m 0 + m 1) ^ 2 * r ^ 2 * Ω ^ 2 := by
    simp only [bodyVel, norm_smul, norm_dir', arm, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← sq_abs Ω]
    field_simp
  rw [e, ← kepler_size hm hr hk]
  field_simp

/-- The wave above the orbit (`RH.PairWaves.face_on`) with the two speeds in it. -/
theorem face_on_speeds (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) {p : Coord 4} (hp : space p ≠ 0) (t : ℝ) :
    (pairWave m r Ω p 1 1 - pairWave m r Ω p 2 2) / 2 = -(4 * (m 0 + m 1) * (‖bodyVel m r Ω t 0‖ * ‖bodyVel m r Ω t 1‖) / radius (space p) * Real.cos (2 * Ω * (p 0 - radius (space p)))) := by
  have e : 4 * m 0 * m 1 / (r * radius (space p)) = 4 * (m 0 + m 1) * (‖bodyVel m r Ω t 0‖ * ‖bodyVel m r Ω t 1‖) / radius (space p) := by
    rw [mul_assoc 4 (m 0 + m 1), ← strain_is_speeds hm hr hk t, mul_div_assoc', div_div, mul_assoc]
  rw [(face_on hm hr hk hp).1, e]

/-- **A speed limit puts a ceiling on the wave**: with both bodies slower than `c` the strain is below `4Mc²/R`. For light, `c = 1`, that is twice the pair's horizon `2M` over the distance. -/
theorem strain_capped (hm : ∀ i, 0 < m i) {r Ω c R : ℝ} (hr : 0 < r) (hR : 0 < R) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) (hv : ∀ i, ‖bodyVel m r Ω t i‖ < c) : 4 * m 0 * m 1 / (r * R) < 4 * (m 0 + m 1) * c ^ 2 / R := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  have h1 : ‖bodyVel m r Ω t 0‖ * ‖bodyVel m r Ω t 1‖ < c ^ 2 := by
    rw [sq]; exact mul_lt_mul'' (hv 0) (hv 1) (norm_nonneg _) (norm_nonneg _)
  have h2 := strain_is_speeds hm hr hk t
  have e : 4 * m 0 * m 1 / (r * R) = 4 * (m 0 * m 1 / r) / R := by field_simp
  rw [e, h2]
  refine div_lt_div_of_pos_right ?_ hR
  nlinarith [mul_lt_mul_of_pos_left h1 hM]

/-- **Outside its own horizon** the pair's strain is at most `M/2R` (`pull_at_horizon_le`). -/
theorem strain_outside_horizon (hm : ∀ i, 0 < m i) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hh : rp (m 0 + m 1) 0 ≤ r) : 4 * m 0 * m 1 / (r * R) ≤ (m 0 + m 1) / (2 * R) := by
  have h1 := dist_pair hm hr 0 0
  have h2 : pull m (body m r 0 0) ≤ (m 0 + m 1) / 8 := by
    refine (pull_at_horizon_le hm fun i j hij => ?_).trans (by rw [Fin.sum_univ_two]; push_cast; linarith)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show rp (m 0 + m 1) 0 ≤ ‖body m r 0 0 0 - body m r 0 0 1‖
      rwa [norm_sub_rev, h1]
    · show rp (m 1 + m 0) 0 ≤ ‖body m r 0 0 1 - body m r 0 0 0‖
      rwa [add_comm, h1]
    · exact absurd rfl hij
  rw [strain_is_the_well hm hr 0 0 R]
  have e : (m 0 + m 1) / (2 * R) = 4 * ((m 0 + m 1) / 8) / R := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hR.le

/-- **In Newton's mechanics the wave has no ceiling**: some pair on Kepler's circle is louder than any bound. -/
theorem newton_has_no_cap (hm : ∀ i, 0 < m i) {R : ℝ} (hR : 0 < R) (C : ℝ) : ∃ r > 0, ∃ Ω, Ω ^ 2 * r ^ 3 = m 0 + m 1 ∧ C < 4 * m 0 * m 1 / (r * R) := by
  have h0 := hm 0
  have h1 := hm 1
  have hK : 0 < 4 * m 0 * m 1 / ((|C| + 1) * R) := by positivity
  refine ⟨_, hK, √((m 0 + m 1) / (4 * m 0 * m 1 / ((|C| + 1) * R)) ^ 3), ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · have e : 4 * m 0 * m 1 / (4 * m 0 * m 1 / ((|C| + 1) * R) * R) = |C| + 1 := by field_simp
    rw [e]; linarith [le_abs_self C]

end pair

end RH.ShrinkingPair.FlightWaves

end

#print axioms RH.ShrinkingPair.FlightWaves.first_silent
#print axioms RH.ShrinkingPair.FlightWaves.first_moment_line
#print axioms RH.ShrinkingPair.FlightWaves.trace_is_energy
#print axioms RH.ShrinkingPair.FlightWaves.well_deepens
#print axioms RH.ShrinkingPair.FlightWaves.source_diverges
#print axioms RH.ShrinkingPair.FlightWaves.trace_capped
#print axioms RH.ShrinkingPair.FlightWaves.six_bodies_source
#print axioms RH.ShrinkingPair.FlightWaves.strain_is_the_well
#print axioms RH.ShrinkingPair.FlightWaves.strain_is_speeds
#print axioms RH.ShrinkingPair.FlightWaves.face_on_speeds
#print axioms RH.ShrinkingPair.FlightWaves.strain_capped
#print axioms RH.ShrinkingPair.FlightWaves.strain_outside_horizon
#print axioms RH.ShrinkingPair.FlightWaves.newton_has_no_cap
