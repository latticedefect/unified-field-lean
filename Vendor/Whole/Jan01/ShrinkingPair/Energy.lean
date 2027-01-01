import Vendor.Whole.Dec31.SixBodies.SixBodies
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Who pays for the flight to infinity: the closest pair

Tom, 2027-01-01: "mine this" (OpenAI: six bodies under Newton's gravity can travel infinitely far in less than a second). The theorem itself is `RH.SixBodies.PositiveVolumeEscape`, named on 31 December. Here is what can be said of *every* such flight with no hypothesis, for any number of bodies and any positive masses.
The ideas are in §§2.1, 2.2 and 14 of OpenAI's "Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape" (Painlevé, von Zeipel, Saari); the proofs here are short ones from the energy.

* **`energy_conserved`**: `K − U` is constant along a motion. `virial`: the Lagrange–Jacobi identity, `(Σ 2m⟨q, v⟩)' = 4K − 2U`.
* **`rescale`, `any_lifetime`**: "in less than a second" is Newton's similarity `(x, v, t) → (a²x, v/a, a³t)`. One flight to infinity, in any time, gives one with the same masses in every time. The content of the theorem is that the time is finite, and not that it is short.
* **`pair_closes`**: as the bodies fly apart, the distance of the closest pair tends to zero. `speeds_diverge`: and the greatest speed to infinity.
* **`slow_pair`**, **`pair_closes_fast`**: if the closest pair stays at `c (T − t)^a` with `a < 2`, nobody gets to infinity. So the pair must close faster than every power below the square of the time that is left. Two bodies that fall on each other close as `(T − t)^(2/3)`: a collision is far too slow to pay (`free_fall_is_too_slow`).
* **`floor_stops_it`**: a least distance, however small, stops it. The flight is paid for by a well with no bottom.

**Triviality check.** Energy is conserved and `1/r` is unbounded; the rest is one integration, `∫ (T − t)^(−a/2) dt < ∞` for `a < 2`. The exponent `2` is the boundary of what energy alone can say: in OpenAI's table the planar six-body flights have every power `D ~ (T − t)^(−γ)`, `γ > 0`, and a pair of size `(T − t)^(2(γ + 1))`.

**That such flights exist** is OpenAI's theorem, compiled here: `SixFly.lean`, `six_fly_off`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies
open scoped InnerProductSpace Pointwise

variable {N : ℕ} {m : Fin N → ℝ}

/-! ## 1. Energy -/

/-- The kinetic energy. -/
def kin (m : Fin N → ℝ) (v : Fin N → E3) : ℝ := (∑ i, m i * ‖v i‖ ^ 2) / 2

/-- Newton's potential with its sign changed: the depth of the well. -/
def pull (m : Fin N → ℝ) (x : Fin N → E3) : ℝ := (∑ i, ∑ j, if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹) / 2

/-- The energy. -/
def energy (m : Fin N → ℝ) (x v : Fin N → E3) : ℝ := kin m v - pull m x

/-- The derivative of `1/distance`. -/
theorem hasDeriv_inv_norm {w : ℝ → E3} {w' : E3} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt w w' s t) (h0 : w t ≠ 0) :
    HasDerivWithinAt (fun t => ‖w t‖⁻¹) (-(‖w t‖⁻¹ ^ 3 * ⟪w t, w'⟫_ℝ)) s t := by
  have hn : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := h.norm_sq.sqrt (pow_ne_zero 2 hn)
  have e : (fun y => √(‖w y‖ ^ 2)) = fun y => ‖w y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h1
  refine (h1.inv hn).congr_deriv ?_
  field_simp

/-- The two halves of a sum over ordered pairs. -/
theorem sum_pairs (g : Fin N → Fin N → ℝ) : ∑ i, ∑ j, (g i j + g j i) = 2 * ∑ i, ∑ j, g i j := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => g j i)]
  ring

/-- The work of Newton's forces. -/
theorem work (m : Fin N → ℝ) (x v : Fin N → E3) : ∑ i, m i * ⟪v i, accel m x i⟫_ℝ = ∑ i, ∑ j, if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹ ^ 3 * ⟪v i, x j - x i⟫_ℝ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold accel
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp
  · rw [inner_smul_right]; ring

theorem hasDeriv_kin {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => kin m (v t)) (∑ i, m i * ⟪v t i, accel m (q t) i⟫_ℝ) (Ici 0) t := by
  have h2 := hasDerivWithinAt_pi.1 (h.2.2 t ht).2.2
  have := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => ((h2 i).norm_sq.const_mul (m i))).div_const 2
  refine this.congr_deriv ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hasDeriv_pull {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => pull m (q t)) (∑ i, m i * ⟪v t i, accel m (q t) i⟫_ℝ) (Ici 0) t := by
  have h1 := hasDerivWithinAt_pi.1 (h.2.2 t ht).2.1
  have hne := (h.2.2 t ht).1
  let g : Fin N → Fin N → ℝ := fun i j => if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹ ^ 3 * ⟪v t i, q t j - q t i⟫_ℝ
  have hd : ∀ i j, HasDerivWithinAt (fun t => if j = i then (0 : ℝ) else m i * m j * ‖q t j - q t i‖⁻¹) (g i j + g j i) (Ici 0) t := fun i j => by
    by_cases hj : j = i
    · subst hj; simpa [g] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · simp only [hj, if_false]
      refine ((hasDeriv_inv_norm ((h1 j).sub (h1 i)) (sub_ne_zero.2 (hne j i hj))).const_mul (m i * m j)).congr_deriv ?_
      have e : ‖q t i - q t j‖ = ‖q t j - q t i‖ := norm_sub_rev _ _
      simp only [g, hj, Ne.symm hj, if_false, e, Pi.sub_apply]
      rw [inner_sub_right, real_inner_comm (v t j), real_inner_comm (v t i), ← neg_sub (q t j) (q t i), inner_neg_right]
      ring
  have := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => hd i j).div_const 2
  refine this.congr_deriv ?_
  rw [sum_pairs, work]
  ring

/-- **Energy is conserved.** -/
theorem energy_conserved {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) : energy m (q t) (v t) = energy m x₀ v₀ := by
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun t => energy m (q t) (v t)) 0 (Ici 0) s := fun s hs => ((hasDeriv_kin h hs).sub (hasDeriv_pull h hs)).congr_deriv (sub_self _)
  have hc : ContinuousOn (fun t => energy m (q t) (v t)) (Icc 0 t) := fun s hs => (hd s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self
  have := constant_of_has_deriv_right_zero hc (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht.1)
  rw [this, h.1, h.2.1]

/-- **The Lagrange–Jacobi identity**: the second derivative of `Σ m|q|²` is `4K − 2U`. -/
theorem virial {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => ∑ i, m i * ‖q t i‖ ^ 2) (∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => ∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) (4 * kin m (v t) - 2 * pull m (q t)) (Ici 0) t := by
  have h1 := hasDerivWithinAt_pi.1 (h.2.2 t ht).2.1
  have h2 := hasDerivWithinAt_pi.1 (h.2.2 t ht).2.2
  have hne := (h.2.2 t ht).1
  refine ⟨HasDerivWithinAt.fun_sum fun i _ => (h1 i).norm_sq.const_mul (m i), ?_⟩
  refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (((h1 i).inner ℝ (h2 i)).const_mul 2).const_mul (m i)).congr_deriv ?_
  have e1 : ∑ i, m i * ⟪q t i, accel m (q t) i⟫_ℝ = -pull m (q t) := by
    rw [work, pull]
    have := sum_pairs fun i j => if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹ ^ 3 * ⟪q t i, q t j - q t i⟫_ℝ
    have e2 : ∑ i, ∑ j, ((if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹ ^ 3 * ⟪q t i, q t j - q t i⟫_ℝ) + (if i = j then 0 else m j * m i * ‖q t i - q t j‖⁻¹ ^ 3 * ⟪q t j, q t i - q t j⟫_ℝ))
        = -∑ i, ∑ j, if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · have hn : ‖q t j - q t i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne j i hj))
        simp only [hj, Ne.symm hj, if_false]
        rw [norm_sub_rev (q t i) (q t j), ← neg_sub (q t j) (q t i), inner_neg_right]
        have e3 : ⟪q t i, q t j - q t i⟫_ℝ - ⟪q t j, q t j - q t i⟫_ℝ = -‖q t j - q t i‖ ^ 2 := by
          rw [← inner_sub_left, ← neg_sub (q t j) (q t i), inner_neg_left, real_inner_self_eq_norm_sq]
        have e4 : m i * m j * ‖q t j - q t i‖⁻¹ ^ 3 * ⟪q t i, q t j - q t i⟫_ℝ + m j * m i * ‖q t j - q t i‖⁻¹ ^ 3 * -⟪q t j, q t j - q t i⟫_ℝ
            = m i * m j * ‖q t j - q t i‖⁻¹ ^ 3 * (⟪q t i, q t j - q t i⟫_ℝ - ⟪q t j, q t j - q t i⟫_ℝ) := by ring
        rw [e4, e3]
        field_simp
    linarith
  have e5 : ∑ i, m i * (2 * (⟪q t i, accel m (q t) i⟫_ℝ + ⟪v t i, v t i⟫_ℝ)) = 2 * ∑ i, m i * ⟪q t i, accel m (q t) i⟫_ℝ + 2 * ∑ i, m i * ‖v t i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq]; ring
  rw [e5, e1, kin]
  ring

/-! ## 2. "In less than a second" is a similarity -/

/-- A flight to infinity in the finite time `T`. -/
def FliesOff (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3) : Prop :=
  IsNBodySolution m T x₀ v₀ q v ∧ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop

theorem accel_smul {a : ℝ} (ha : 0 < a) (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) : accel m (a ^ 2 • x) i = (a ^ 4)⁻¹ • accel m x i := by
  unfold accel
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp
  · rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul, smul_smul]
    congr 1
    field_simp

/-- **Newton's similarity**: lengths by `a²`, speeds by `1/a`, times by `a³`. -/
theorem rescale {a T : ℝ} (ha : 0 < a) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) :
    IsNBodySolution m (a ^ 3 * T) (a ^ 2 • x₀) (a⁻¹ • v₀) (fun t => a ^ 2 • q ((a ^ 3)⁻¹ * t)) (fun t => a⁻¹ • v ((a ^ 3)⁻¹ * t)) := by
  have h3 : 0 < (a ^ 3)⁻¹ := by positivity
  refine ⟨by simp [h.1], by simp [h.2.1], fun t ht => ?_⟩
  have hs : (a ^ 3)⁻¹ * t ∈ Ico 0 T := ⟨mul_nonneg h3.le ht.1, by rw [inv_mul_lt_iff₀ (by positivity)]; exact ht.2⟩
  obtain ⟨h1, h2, h4⟩ := h.2.2 _ hs
  have hl : HasDerivWithinAt (fun t : ℝ => (a ^ 3)⁻¹ * t) (a ^ 3)⁻¹ (Ici 0) t := by simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul (a ^ 3)⁻¹)
  have hm : MapsTo (fun t : ℝ => (a ^ 3)⁻¹ * t) (Ici 0) (Ici 0) := fun s hs => mul_nonneg h3.le hs
  refine ⟨fun i j hij he => h1 i j hij ?_, ?_, ?_⟩
  · exact smul_right_injective E3 (pow_ne_zero 2 ha.ne') he
  · refine ((h2.scomp t hl hm).const_smul (a ^ 2)).congr_deriv ?_
    rw [smul_smul]; congr 1; field_simp
  · refine ((h4.scomp t hl hm).const_smul a⁻¹).congr_deriv ?_
    funext i
    rw [accel_smul ha, Pi.smul_apply, Pi.smul_apply, smul_smul]; congr 1; field_simp

theorem energy_rescale {a : ℝ} (ha : 0 < a) (m : Fin N → ℝ) (x v : Fin N → E3) : energy m (a ^ 2 • x) (a⁻¹ • v) = (a ^ 2)⁻¹ * energy m x v := by
  have e1 : kin m (a⁻¹ • v) = (a ^ 2)⁻¹ * kin m v := by
    unfold kin
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have e2 : pull m (a ^ 2 • x) = (a ^ 2)⁻¹ * pull m x := by
    unfold pull
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp
    · rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_inv]; ring
  rw [energy, energy, e1, e2]; ring

/-- **One flight to infinity gives one in every time**, with the same masses. -/
theorem any_lifetime {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) {τ : ℝ} (hτ : 0 < τ) :
    ∃ x₁ v₁ q₁ v₁', FliesOff m τ x₁ v₁ q₁ v₁' := by
  set a : ℝ := (τ / T) ^ ((1 : ℝ) / 3) with ha'
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hτ hT) _
  have ha3 : a ^ 3 = τ / T := by
    rw [ha', ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hτ hT).le]; norm_num
  have haT : a ^ 3 * T = τ := by rw [ha3]; field_simp
  refine ⟨_, _, _, _, haT ▸ rescale ha h.1, ?_⟩
  have h3 : 0 < (a ^ 3)⁻¹ := by positivity
  have ht : Tendsto (fun t : ℝ => (a ^ 3)⁻¹ * t) (𝓝[<] τ) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ => (a ^ 3)⁻¹ * t) (𝓝 τ) (𝓝 ((a ^ 3)⁻¹ * τ)) := (continuous_const.mul continuous_id).tendsto τ
      rw [show (a ^ 3)⁻¹ * τ = T by rw [← haT]; field_simp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (a ^ 3)⁻¹ * t < (a ^ 3)⁻¹ * τ := mul_lt_mul_of_pos_left ht h3
      rwa [show (a ^ 3)⁻¹ * τ = T by rw [← haT]; field_simp] at this
  have e : (fun t => Metric.diam (range (a ^ 2 • q ((a ^ 3)⁻¹ * t)))) = fun t => a ^ 2 * Metric.diam (range (q ((a ^ 3)⁻¹ * t))) := by
    funext t
    have : range (a ^ 2 • q ((a ^ 3)⁻¹ * t)) = a ^ 2 • range (q ((a ^ 3)⁻¹ * t)) := by
      rw [← image_smul, ← range_comp]; rfl
    rw [this, diam_smul₀, Real.norm_of_nonneg (by positivity)]
  show Tendsto (fun t => Metric.diam (range (a ^ 2 • q ((a ^ 3)⁻¹ * t)))) (𝓝[<] τ) atTop
  rw [e]
  exact (h.2.comp ht).const_mul_atTop (by positivity)

/-! ## 3. What the speeds cost -/

/-- The sum of the inverse masses: it bounds every `1/m_i`. -/
def invMass (m : Fin N → ℝ) : ℝ := ∑ i, (m i)⁻¹

theorem inv_le_invMass (hm : ∀ i, 0 < m i) (i : Fin N) : (m i)⁻¹ ≤ invMass m :=
  Finset.single_le_sum (f := fun i => (m i)⁻¹) (fun j _ => (inv_pos.2 (hm j)).le) (Finset.mem_univ i)

theorem invMass_nonneg (hm : ∀ i, 0 < m i) : 0 ≤ invMass m := Finset.sum_nonneg fun j _ => (inv_pos.2 (hm j)).le

theorem speed_sq_le (hm : ∀ i, 0 < m i) (v : Fin N → E3) (i : Fin N) : ‖v i‖ ^ 2 ≤ 2 * invMass m * kin m v := by
  have h1 : m i * ‖v i‖ ^ 2 ≤ 2 * kin m v := by
    have := Finset.single_le_sum (f := fun i => m i * ‖v i‖ ^ 2) (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)
    unfold kin; linarith
  have hk : 0 ≤ 2 * kin m v := (mul_nonneg (hm i).le (sq_nonneg _)).trans h1
  calc ‖v i‖ ^ 2 = (m i)⁻¹ * (m i * ‖v i‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ (hm i).ne', one_mul]
    _ ≤ invMass m * (2 * kin m v) := mul_le_mul (inv_le_invMass hm i) h1 (mul_nonneg (hm i).le (sq_nonneg _)) (invMass_nonneg hm)
    _ = _ := by ring

theorem pull_le (hm : ∀ i, 0 < m i) {x : Fin N → E3} {r : ℝ} (hr : 0 < r) (h : ∀ i j, i ≠ j → r ≤ ‖x i - x j‖) : pull m x ≤ (∑ i, m i) ^ 2 / (2 * r) := by
  have : ∑ i, ∑ j, (if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹) ≤ ∑ i, ∑ j, m i * m j * r⁻¹ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hp := mul_pos (hm i) (hm j)
    split_ifs with hj
    · positivity
    · exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (h j i hj)) hp.le
  have e : ∑ i, ∑ j, m i * m j * r⁻¹ = (∑ i, m i) ^ 2 * r⁻¹ := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  unfold pull
  rw [e] at this
  calc _ ≤ (∑ i, m i) ^ 2 * r⁻¹ / 2 := by linarith
    _ = _ := by field_simp

/-- At a least distance `r` the speeds are bounded by the energy and `1/r`. -/
theorem speed_le (hm : ∀ i, 0 < m i) {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {t : ℝ} (ht : t ∈ Ico 0 T) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i j, i ≠ j → r ≤ ‖q t i - q t j‖) : ‖v t‖ ≤ √(2 * invMass m * (|energy m x₀ v₀| + (∑ i, m i) ^ 2 / (2 * r))) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ((speed_sq_le hm _ i).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le (invMass_nonneg hm))
  have h1 := energy_conserved h ht
  have h2 := pull_le hm hr hs
  have h3 := le_abs_self (energy m x₀ v₀)
  unfold energy at h1 h3 ⊢
  linarith

/-! ## 4. A slow pair cannot pay -/

theorem not_bounded {T : ℝ} {q : ℝ → Fin N → E3} (h : Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop) {C : ℝ} (hC : ∀ᶠ t in 𝓝[<] T, ‖q t‖ ≤ C) : False := by
  obtain ⟨t, h1, h2⟩ := (hC.and (h.eventually_gt_atTop (2 * C))).exists
  have h0 : 0 ≤ C := (norm_nonneg _).trans h1
  have : Metric.diam (range (q t)) ≤ 2 * C := Metric.diam_le_of_forall_dist_le (by positivity) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    linarith [norm_sub_le (q t i) (q t j), norm_le_pi_norm (q t) i, norm_le_pi_norm (q t) j])
  linarith

/-- **If every pair stays at `c (T − t)^a` or farther, `a < 2`, nobody gets to infinity in the time `T`.** -/
theorem slow_pair (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {a c : ℝ} (ha : a < 2) (hc : 0 < c)
    (hs : ∀ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → c * (T - t) ^ a ≤ ‖q t i - q t j‖) : ∃ C, ∀ᶠ t in 𝓝[<] T, ‖q t‖ ≤ C := by
  obtain ⟨s, ⟨hs0, hsT⟩, hs1⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 hs
  set s' := (s + T) / 2
  have hs's : s < s' := by simp only [s']; linarith [show s < T from hsT]
  have hs'T : s' < T := by simp only [s']; linarith [show s < T from hsT]
  have hs'0 : 0 ≤ s' := (show 0 ≤ s from hs0).trans hs's.le
  set A := 2 * invMass m * |energy m x₀ v₀|
  set B := invMass m * (∑ i, m i) ^ 2 / c
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg two_pos.le (invMass_nonneg hm)) (abs_nonneg _)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (invMass_nonneg hm) (sq_nonneg _)) hc.le
  set b := 1 - a / 2
  have hb : 0 < b := by simp only [b]; linarith
  have hv : ∀ t ∈ Ico s' T, ‖v t‖ ≤ √A + √B * (T - t) ^ (b - 1) := fun t ht => by
    have hp : 0 < T - t := sub_pos.2 ht.2
    have hpa : 0 < (T - t) ^ a := Real.rpow_pos_of_pos hp a
    refine (speed_le hm h ⟨hs'0.trans ht.1, ht.2⟩ (mul_pos hc hpa) (hs1 ⟨hs's.trans_le ht.1, ht.2⟩)).trans ?_
    have e : 2 * invMass m * (|energy m x₀ v₀| + (∑ i, m i) ^ 2 / (2 * (c * (T - t) ^ a))) = A + B * ((T - t) ^ (b - 1)) ^ 2 := by
      have : ((T - t) ^ (b - 1)) ^ 2 = ((T - t) ^ a)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le]; congr 1; simp only [b]; push_cast; ring
      rw [this]; simp only [A, B]; field_simp
    rw [e]
    have hw : 0 ≤ (T - t) ^ (b - 1) := (Real.rpow_pos_of_pos hp _).le
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, mul_nonneg (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)) hw]
  let F : ℝ → ℝ := fun t => ‖q s'‖ + √A * (t - s') + √B / b * ((T - s') ^ b - (T - t) ^ b)
  have hF : ∀ t < T, HasDerivAt F (√A + √B * (T - t) ^ (b - 1)) t := fun t ht => by
    have h1 : HasDerivAt (fun t => (T - t) ^ b) (-1 * b * (T - t) ^ (b - 1)) t := ((hasDerivAt_id t).const_sub T).rpow_const (Or.inl (sub_pos.2 ht).ne')
    have h2 := (((((hasDerivAt_id t).sub_const s').const_mul (√A)).const_add ‖q s'‖)).add ((h1.const_sub ((T - s') ^ b)).const_mul (√B / b))
    refine h2.congr_deriv ?_
    field_simp
  refine ⟨‖q s'‖ + √A * (T - s') + √B / b * (T - s') ^ b, ?_⟩
  filter_upwards [Ico_mem_nhdsLT hs'T] with t ht
  have hq : ∀ x ∈ Icc s' t, HasDerivWithinAt q (v x) (Ici x) x := fun x hx => (h.2.2 x ⟨hs'0.trans hx.1, hx.2.trans_lt ht.2⟩).2.1.mono (Ici_subset_Ici.2 (hs'0.trans hx.1))
  have hqc : ContinuousOn q (Icc s' t) := fun x hx => ((h.2.2 x ⟨hs'0.trans hx.1, hx.2.trans_lt ht.2⟩).2.1.continuousWithinAt).mono fun y hy => hs'0.trans hy.1
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := q) (f' := v) (B := F) (B' := fun t => √A + √B * (T - t) ^ (b - 1)) hqc (fun x hx => hq x ⟨hx.1, hx.2.le⟩) (by simp [F])
    (fun x hx => (hF x (hx.2.trans_lt ht.2)).continuousAt.continuousWithinAt) (fun x hx => (hF x (hx.2.trans ht.2)).hasDerivWithinAt) (fun x hx => hv x ⟨hx.1, hx.2.trans ht.2⟩) (right_mem_Icc.2 ht.1)
  refine key.trans ?_
  have h5 : 0 ≤ (T - t) ^ b := (Real.rpow_pos_of_pos (sub_pos.2 ht.2) b).le
  have h6 : √A * (t - s') ≤ √A * (T - s') := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
  have h7 : √B / b * ((T - s') ^ b - (T - t) ^ b) ≤ √B / b * (T - s') ^ b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simp only [F]
  linarith

/-- **The pair closes faster than every power below the square of the time that is left.** -/
theorem pair_closes_fast (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) {a c : ℝ} (ha : a < 2) (hc : 0 < c) :
    ∃ᶠ t in 𝓝[<] T, ∃ i j, i ≠ j ∧ ‖q t i - q t j‖ < c * (T - t) ^ a := by
  intro hn
  obtain ⟨C, hC⟩ := slow_pair hm hT h.1 ha hc (hn.mono fun t ht i j hij => not_lt.1 fun hl => ht ⟨i, j, hij, hl⟩)
  exact not_bounded h.2 hC

/-- **Falling together is too slow to pay**: two bodies that meet close as `(T − t)^(2/3)`. If no pair ever closes faster than that, nobody gets to infinity. -/
theorem free_fall_is_too_slow (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → c * (T - t) ^ ((2 : ℝ) / 3) ≤ ‖q t i - q t j‖) : ¬ FliesOff m T x₀ v₀ q v := fun hf => by
  obtain ⟨C, hC⟩ := slow_pair hm hT h (by norm_num) hc hs
  exact not_bounded hf.2 hC

/-- **A least distance, however small, stops the flight.** -/
theorem floor_stops_it (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} {r : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → r ≤ ‖q t i - q t j‖) : ¬ FliesOff m T x₀ v₀ q v := fun hf => by
  obtain ⟨C, hC⟩ := slow_pair (a := 0) hm hT hf.1 two_pos hr (hs.mono fun t ht i j hij => by simpa using ht i j hij)
  exact not_bounded hf.2 hC

/-! ## 5. The closest pair tends to zero -/

/-- **As the bodies fly apart, the closest pair closes to zero.** -/
theorem pair_closes (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∃ i j, i ≠ j ∧ ‖q t i - q t j‖ < ε := by
  by_contra hn
  have hf : ∃ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → ε ≤ ‖q t i - q t j‖ := (not_eventually.1 hn).mono fun t ht i j hij => not_lt.1 fun hl => ht ⟨i, j, hij, hl⟩
  set S := √(2 * invMass m * (|energy m x₀ v₀| + (∑ i, m i) ^ 2 / (2 * (ε / 2))))
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  set δ := ε / (4 * (S + 1))
  have hδ : 0 < δ := by positivity
  have hSδ : 2 * S * δ < ε / 2 := by
    have : 2 * S * δ = ε / 2 * (S / (S + 1)) := by simp only [δ]; field_simp; ring
    rw [this]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  obtain ⟨t, ht, ht0, htT⟩ := (hf.and_eventually (Ioo_mem_nhdsLT (max_lt hT (sub_lt_self T hδ)))).exists
  have ht00 : 0 ≤ t := (le_max_left _ _).trans ht0.le
  have htδ : T - δ < t := (le_max_right _ _).trans_lt ht0
  have hsol := h.1.2.2
  have hI : ∀ {x}, t ≤ x → x < T → x ∈ Ico 0 T := fun h1 h2 => ⟨ht00.trans h1, h2⟩
  have claim : ∀ b ∈ Ico t T, ∀ i j, i ≠ j → ε - 2 * S * (b - t) ≤ ‖q b i - q b j‖ := by
    intro b hb
    have hqc : ContinuousOn q (Icc t b) := fun x hx => ((hsol x (hI hx.1 (hx.2.trans_lt hb.2))).2.1.continuousWithinAt).mono fun y hy => ht00.trans hy.1
    have hqi : ∀ i, ContinuousOn (fun x => q x i) (Icc t b) := fun i => continuousOn_pi.1 hqc i
    have hcl : IsClosed ({x | ∀ i j, i ≠ j → ε - 2 * S * (x - t) ≤ ‖q x i - q x j‖} ∩ Icc t b) := by
      have e : {x | ∀ i j, i ≠ j → ε - 2 * S * (x - t) ≤ ‖q x i - q x j‖} ∩ Icc t b = Icc t b ∩ ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {x ∈ Icc t b | ε - 2 * S * (x - t) ≤ ‖q x i - q x j‖} := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun i j hij => ⟨h2, h1 i j hij⟩⟩, fun ⟨h1, h2⟩ => ⟨fun i j hij => (h2 i j hij).2, h1⟩⟩
      rw [e]
      refine isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
      exact isClosed_Icc.isClosed_le (by fun_prop) (((hqi i).sub (hqi j)).norm)
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin (fun i j hij => by simpa using ht i j hij) (fun x hx => ?_) (right_mem_Icc.2 hb.1)
    obtain ⟨hxs, hxt, hxb⟩ := hx
    have hxT : x < T := hxb.trans hb.2
    have hgt : ∀ i j, i ≠ j → ε / 2 < ‖q x i - q x j‖ := fun i j hij => by
      have h1 : 2 * S * (x - t) ≤ 2 * S * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [hxs i j hij]
    have hcx : ContinuousWithinAt q (Ici x) x := (hsol x (hI hxt hxT)).2.1.continuousWithinAt.mono (Ici_subset_Ici.2 (ht00.trans hxt))
    have hev : ∀ᶠ y in 𝓝[≥] x, ∀ i j, i ≠ j → ε / 2 < ‖q y i - q y j‖ := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun y hy => absurd hij hy
      · have hci := continuousWithinAt_pi.1 hcx
        exact (((hci i).sub (hci j)).norm.eventually (lt_mem_nhds (hgt i j hij))).mono fun y hy _ => hy
    obtain ⟨c, hc, hcs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hxb).1 hev
    have hxc : x < c := hc
    have hmin : x < min c T := lt_min hxc hxT
    refine mem_of_superset (Ioo_mem_nhdsGT hmin) fun y hy i j hij => ?_
    have hyT : y < T := hy.2.trans_le (min_le_right _ _)
    have hyc : y < c := hy.2.trans_le (min_le_left _ _)
    have hmove : ‖q y - q x‖ ≤ S * (y - x) := by
      refine norm_image_sub_le_of_norm_deriv_right_le_segment (f' := v) (fun z hz => ((hsol z (hI (hxt.trans hz.1) (hz.2.trans_lt hyT))).2.1.continuousWithinAt).mono fun w hw => ht00.trans (hxt.trans hw.1))
        (fun z hz => (hsol z (hI (hxt.trans hz.1) (hz.2.trans hyT))).2.1.mono (Ici_subset_Ici.2 (ht00.trans (hxt.trans hz.1)))) (fun z hz => ?_) y (right_mem_Icc.2 hy.1.le)
      exact speed_le hm h.1 (hI (hxt.trans hz.1) (hz.2.trans hyT)) (half_pos hε) fun i j hij => (hcs ⟨hz.1, hz.2.trans hyc⟩ i j hij).le
    have hi : ‖q y i - q x i‖ ≤ S * (y - x) := (norm_le_pi_norm (q y - q x) i).trans hmove
    have hj : ‖q y j - q x j‖ ≤ S * (y - x) := (norm_le_pi_norm (q y - q x) j).trans hmove
    have htri : ‖q x i - q x j‖ ≤ ‖q y i - q y j‖ + ‖q y i - q x i‖ + ‖q y j - q x j‖ := by
      calc ‖q x i - q x j‖ = ‖(q y i - q y j) - (q y i - q x i) + (q y j - q x j)‖ := by congr 1; abel
        _ ≤ ‖(q y i - q y j) - (q y i - q x i)‖ + ‖q y j - q x j‖ := norm_add_le _ _
        _ ≤ _ := by linarith [norm_sub_le (q y i - q y j) (q y i - q x i)]
    have := hxs i j hij
    nlinarith
  refine floor_stops_it hm hT (half_pos hε) ?_ h
  filter_upwards [Ico_mem_nhdsLT htT] with b hb i j hij
  have h1 : 2 * S * (b - t) ≤ 2 * S * δ := mul_le_mul_of_nonneg_left (by linarith [hb.2]) (by positivity)
  linarith [claim b hb i j hij]

/-- **The greatest speed tends to infinity.** -/
theorem speeds_diverge (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) (c : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ i, c < ‖v t i‖ := by
  set W := invMass m
  set K := |energy m x₀ v₀| + (∑ i, m i) * c ^ 2 / 2 + 1
  have hK : 0 < K := by
    have : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
    positivity
  have hW : 0 ≤ W := invMass_nonneg hm
  have hε : 0 < (2 * (W + 1) ^ 2 * K)⁻¹ := by positivity
  filter_upwards [pair_closes hm hT h hε, Ico_mem_nhdsLT hT] with t ⟨i, j, hij, hlt⟩ ht
  by_contra hn
  push Not at hn
  have hm1 : ∀ k, (W + 1)⁻¹ ≤ m k := fun k => inv_le_of_inv_le₀ (hm k) ((inv_le_invMass hm k).trans (by linarith))
  have hpos : 0 < ‖q t i - q t j‖ := norm_pos_iff.2 (sub_ne_zero.2 ((h.1.2.2 t ht).1 i j hij))
  have h1 : 2 * (W + 1) ^ 2 * K < ‖q t i - q t j‖⁻¹ := (lt_inv_comm₀ (by positivity) hpos).2 hlt
  have h2 : 2 * K < m j * m i * ‖q t i - q t j‖⁻¹ := by
    have h3 : (W + 1)⁻¹ * (W + 1)⁻¹ ≤ m j * m i := mul_le_mul (hm1 j) (hm1 i) (by positivity) (hm j).le
    calc 2 * K = (W + 1)⁻¹ * (W + 1)⁻¹ * (2 * (W + 1) ^ 2 * K) := by field_simp
      _ < (W + 1)⁻¹ * (W + 1)⁻¹ * ‖q t i - q t j‖⁻¹ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h4 : K < pull m (q t) := by
    have hnn : ∀ k l, 0 ≤ (if l = k then 0 else m k * m l * ‖q t l - q t k‖⁻¹) := fun k l => by
      have := mul_pos (hm k) (hm l)
      split_ifs <;> positivity
    have h5 := Finset.single_le_sum (f := fun k => ∑ l, if l = k then 0 else m k * m l * ‖q t l - q t k‖⁻¹) (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ j)
    have h6 := Finset.single_le_sum (f := fun l => if l = j then 0 else m j * m l * ‖q t l - q t j‖⁻¹) (fun l _ => hnn j l) (Finset.mem_univ i)
    simp only [hij, if_false] at h6
    unfold pull
    linarith
  have h7 : kin m (v t) ≤ (∑ i, m i) * c ^ 2 / 2 := by
    unfold kin
    rw [Finset.sum_mul]
    have : ∑ i, m i * ‖v t i‖ ^ 2 ≤ ∑ i, m i * c ^ 2 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn k) 2) (hm k).le
    linarith
  have h8 := energy_conserved h.1 ht
  have h9 := neg_abs_le (energy m x₀ v₀)
  unfold energy at h8 h9
  simp only [K, energy] at h4
  linarith

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.energy_conserved
#print axioms RH.ShrinkingPair.virial
#print axioms RH.ShrinkingPair.any_lifetime
#print axioms RH.ShrinkingPair.slow_pair
#print axioms RH.ShrinkingPair.pair_closes_fast
#print axioms RH.ShrinkingPair.floor_stops_it
#print axioms RH.ShrinkingPair.pair_closes
#print axioms RH.ShrinkingPair.speeds_diverge
