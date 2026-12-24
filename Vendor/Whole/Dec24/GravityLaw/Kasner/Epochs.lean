import Vendor.Whole.Dec24.GravityLaw.Kasner.Bianchi
import Vendor.Whole.Dec22.HartnollAdelic.CMEpochs

/-!
# The Kasner epochs are vacuum solutions of Einstein's equations

`kasnerMetric p` is `diag(−1, t^(2 p₀), t^(2 p₁), t^(2 p₂))`, `t = x₀ > 0`.

* `ricci_kasner_zero`, `ricci_kasner_succ`, `ricci_kasner_of_ne`: its Ricci tensor.
* `kasner_isVacuum_iff`: it is a vacuum solution exactly when `p = 0` or `∑ p = ∑ p² = 1`.
* `kasner_epoch_isVacuum`: the exponents `RH.BilliardBound.kasner u` of the record's BKL epochs are vacuum solutions.
* `ordered_vacuum`: a vacuum triple `p₀ ≤ p₁ ≤ p₂`, not zero, is `(0, 0, 1)` or `kasner u` for exactly one `u ≥ 1`;
  `kasner_ne_end`, `tendsto_kasner_atTop`: `(0, 0, 1)` is no `kasner u`, it is their limit as `u → ∞`.
* `bkl_mem`: BKL's map `RH.BilliardBound.bkl` sends `u > 1` to the range `u ≥ 1`; `bkl_vacuum`: so each epoch and the next
  are ordered vacuum solutions.

On the proof path: it derives the record's Kasner exponents, and the range of the parameter on which its epoch map acts, from
the field equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Kasner

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.BilliardBound (kasner kasner_sum kasner_sum_sq kasner_den_pos bkl bkl_of_two_le bkl_of_lt_two)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The metric and its Ricci tensor -/

/-- The Kasner metric `diag(−1, t^(2 p₀), t^(2 p₁), t^(2 p₂))`, `t = x₀`. -/
def kasnerMetric (p : Fin 3 → ℝ) : MetricField 4 := fun x =>
  Matrix.diagonal (Fin.cons (-1) fun i => x 0 ^ (2 * p i) : Fin 4 → ℝ)

/-- The half space `t > 0`. -/
def future : Set (Coord 4) := {x | 0 < x 0}

theorem isOpen_future : IsOpen future := isOpen_lt continuous_const (continuous_apply 0)

theorem future_nonempty : future.Nonempty := ⟨fun _ => 1, show (0 : ℝ) < 1 from one_pos⟩

/-- On `t > 0` the Kasner metric is the Bianchi I metric with `N = 1` and `bᵢ = pᵢ log t`. -/
theorem kasnerMetric_eq (p : Fin 3 → ℝ) {x : Coord 4} (hx : x ∈ future) :
    kasnerMetric p x = bianchiOne (fun _ => 1) (fun i t => p i * Real.log t) x := by
  have hx' : 0 < x 0 := hx
  unfold kasnerMetric bianchiOne
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp only [Fin.cons_succ]
    rw [Real.rpow_def_of_pos hx']
    congr 1
    ring

theorem kasnerMetric_isLorentzianAt (p : Fin 3 → ℝ) {x : Coord 4} (hx : x ∈ future) :
    IsLorentzianAt (kasnerMetric p) x :=
  isLorentzianAt_of_eq (kasnerMetric_eq p hx) (bianchiOne_isLorentzianAt one_ne_zero)

section Ricci

variable (p : Fin 3 → ℝ) {x : Coord 4}

theorem ricci_kasner_eq (hx : x ∈ future) (k j : Fin 4) :
    ricci (kasnerMetric p) k j x = ricci (bianchiOne (fun _ => 1) (fun i t => p i * Real.log t)) k j x :=
  ricci_congr (eventually_of_mem (isOpen_future.mem_nhds hx) fun _ hq => kasnerMetric_eq p hq) k j

theorem contDiffAt_mul_log (a : ℝ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 (fun t => a * Real.log t) t :=
  contDiffAt_const.mul (Real.contDiffAt_log.2 ht.ne')

theorem deriv_mul_log (a t : ℝ) : deriv (fun t => a * Real.log t) t = a / t := by
  rw [deriv_const_mul_field, Real.deriv_log, div_eq_mul_inv]

theorem deriv_deriv_mul_log (a t : ℝ) : deriv (deriv fun t => a * Real.log t) t = -a / t ^ 2 := by
  have h : (deriv fun t => a * Real.log t) = fun t => a * t⁻¹ := by
    funext s
    rw [deriv_mul_log, div_eq_mul_inv]
  rw [h, deriv_const_mul_field, deriv_inv]
  ring

/-- `R₀₀ = (∑ p − ∑ p²)/t²`. -/
theorem ricci_kasner_zero (hx : x ∈ future) :
    ricci (kasnerMetric p) 0 0 x = (∑ i, p i - ∑ i, p i ^ 2) / x 0 ^ 2 := by
  have hx' : 0 < x 0 := hx
  rw [ricci_kasner_eq p hx, ricci_bianchiOne_zero contDiffAt_const one_ne_zero fun i => contDiffAt_mul_log (p i) hx']
  simp only [deriv_mul_log, deriv_deriv_mul_log, deriv_const, Fin.sum_univ_three]
  field_simp
  ring

/-- `Rⱼⱼ = pⱼ (∑ p − 1) t^(2 pⱼ − 2)` for a space direction `j`. -/
theorem ricci_kasner_succ (hx : x ∈ future) (j : Fin 3) :
    ricci (kasnerMetric p) j.succ j.succ x = p j * (∑ i, p i - 1) * x 0 ^ (2 * p j - 2) := by
  have hx' : 0 < x 0 := hx
  rw [ricci_kasner_eq p hx,
    ricci_bianchiOne_succ contDiffAt_const one_ne_zero fun i => contDiffAt_mul_log (p i) hx']
  have e : Real.exp (2 * (p j * Real.log (x 0))) = x 0 ^ (2 * p j) := by
    rw [Real.rpow_def_of_pos hx']
    congr 1
    ring
  have e2 : x 0 ^ (2 * p j - 2) = x 0 ^ (2 * p j) / x 0 ^ 2 := by
    rw [Real.rpow_sub hx']
    norm_num
  simp only [deriv_mul_log, deriv_deriv_mul_log, deriv_const, e, e2, Fin.sum_univ_three]
  field_simp
  ring

/-- The Ricci tensor of a Kasner metric is diagonal. -/
theorem ricci_kasner_of_ne (hx : x ∈ future) {k j : Fin 4} (hkj : k ≠ j) : ricci (kasnerMetric p) k j x = 0 := by
  have hx' : 0 < x 0 := hx
  rw [ricci_kasner_eq p hx,
    ricci_bianchiOne_of_ne contDiffAt_const one_ne_zero (fun i => contDiffAt_mul_log (p i) hx') hkj]

end Ricci

/-! ## 2. The Kasner conditions -/

/-- **The Kasner conditions are Einstein's equations**: `diag(−1, t^(2 pᵢ))` is a vacuum solution on `t > 0` exactly when
`p = 0` or `∑ p = 1` and `∑ p² = 1`. -/
theorem kasner_isVacuum_iff (p : Fin 3 → ℝ) :
    IsVacuum (kasnerMetric p) future ↔ p = 0 ∨ (∑ i, p i = 1 ∧ ∑ i, p i ^ 2 = 1) := by
  constructor
  · intro h
    have h1 : (fun _ => 1 : Coord 4) ∈ future := show (0 : ℝ) < 1 from one_pos
    have h0 := h _ h1 0 0
    rw [ricci_kasner_zero p h1] at h0
    have h0' : ∑ i, p i = ∑ i, p i ^ 2 := by simpa [sub_eq_zero] using h0
    by_cases hS : ∑ i, p i = 1
    · exact Or.inr ⟨hS, h0' ▸ hS⟩
    · left
      funext j
      have hj := h _ h1 j.succ j.succ
      rw [ricci_kasner_succ p h1, Real.one_rpow, mul_one] at hj
      exact (mul_eq_zero.1 hj).resolve_right (sub_ne_zero.2 hS)
  · intro h x hx k j
    by_cases hkj : k = j
    · subst hkj
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [ricci_kasner_zero p hx]
        rcases h with rfl | ⟨h1, h2⟩
        · simp
        · rw [h1, h2]; simp
      · rw [ricci_kasner_succ p hx]
        rcases h with rfl | ⟨h1, h2⟩
        · simp
        · rw [h1]; simp
    · exact ricci_kasner_of_ne p hx hkj

/-! ## 3. The record's epochs -/

/-- **The record's Kasner epochs solve Einstein's vacuum equations**, for every value of BKL's parameter `u`. -/
theorem kasner_epoch_isVacuum (u : ℝ) : IsVacuum (kasnerMetric (kasner u)) future :=
  (kasner_isVacuum_iff _).2 (Or.inr ⟨kasner_sum u, kasner_sum_sq u⟩)

theorem kasner_apply_zero (u : ℝ) : kasner u 0 = -u / (1 + u + u ^ 2) := rfl

theorem kasner_apply_one (u : ℝ) : kasner u 1 = (1 + u) / (1 + u + u ^ 2) := rfl

theorem kasner_apply_two (u : ℝ) : kasner u 2 = u * (1 + u) / (1 + u + u ^ 2) := rfl

theorem kasner_ne_zero (u : ℝ) : kasner u ≠ 0 := by
  intro h
  have := kasner_sum u
  simp [h] at this

/-- The exponents `kasner u` are in increasing order exactly when `u ≥ 1`. -/
theorem kasner_ordered_iff (u : ℝ) : (kasner u 0 ≤ kasner u 1 ∧ kasner u 1 ≤ kasner u 2) ↔ 1 ≤ u := by
  have hD := kasner_den_pos u
  rw [kasner_apply_zero, kasner_apply_one, kasner_apply_two, div_le_div_iff_of_pos_right hD,
    div_le_div_iff_of_pos_right hD]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    push Not at h
    nlinarith
  · intro h
    constructor <;> nlinarith

/-- `u` is the ratio of the two larger exponents, so `kasner` is injective on `u ≥ 1`. -/
theorem kasner_injOn : Set.InjOn kasner (Set.Ici 1) := by
  have h : ∀ u ∈ Set.Ici (1 : ℝ), kasner u 2 / kasner u 1 = u := by
    intro u hu
    have hu' : (1 : ℝ) ≤ u := hu
    have hD := (kasner_den_pos u).ne'
    have h1 : 1 + u ≠ 0 := by linarith
    rw [kasner_apply_one, kasner_apply_two]
    field_simp
  intro u hu v hv e
  rw [← h u hu, ← h v hv, e]

/-- **The end of the range**: `(0, 0, 1)` is not `kasner u` for any real `u`. -/
theorem kasner_ne_end (u : ℝ) : kasner u ≠ ![0, 0, 1] := by
  intro h
  have hD := (kasner_den_pos u).ne'
  have h0 : kasner u 0 = 0 := by rw [h]; rfl
  have h1 : kasner u 1 = 0 := by rw [h]; rfl
  rw [kasner_apply_zero, div_eq_zero_iff, or_iff_left hD] at h0
  rw [kasner_apply_one, div_eq_zero_iff, or_iff_left hD] at h1
  linarith

/-- `(0, 0, 1)` is the limit of the epochs as `u → ∞`. -/
theorem tendsto_kasner_atTop : Tendsto kasner atTop (𝓝 ![0, 0, 1]) := by
  have hi : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hD : Tendsto (fun u : ℝ => u⁻¹ ^ 2 + u⁻¹ + 1) atTop (𝓝 1) := by
    simpa using ((hi.pow 2).add hi).add_const 1
  have hev : ∀ᶠ u : ℝ in atTop, 0 < u := eventually_gt_atTop 0
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have h : Tendsto (fun u : ℝ => -u⁻¹ / (u⁻¹ ^ 2 + u⁻¹ + 1)) atTop (𝓝 (-0 / 1)) :=
      hi.neg.div hD one_ne_zero
    rw [neg_zero, zero_div] at h
    refine h.congr' (hev.mono fun u hu => ?_)
    have := (kasner_den_pos u).ne'
    show _ = -u / (1 + u + u ^ 2)
    field_simp
  · have h : Tendsto (fun u : ℝ => (u⁻¹ ^ 2 + u⁻¹) / (u⁻¹ ^ 2 + u⁻¹ + 1)) atTop (𝓝 ((0 ^ 2 + 0) / 1)) :=
      ((hi.pow 2).add hi).div hD one_ne_zero
    rw [show ((0 : ℝ) ^ 2 + 0) / 1 = 0 by norm_num] at h
    refine h.congr' (hev.mono fun u hu => ?_)
    have := (kasner_den_pos u).ne'
    show _ = (1 + u) / (1 + u + u ^ 2)
    field_simp
  · have h : Tendsto (fun u : ℝ => (u⁻¹ + 1) / (u⁻¹ ^ 2 + u⁻¹ + 1)) atTop (𝓝 ((0 + 1) / 1)) :=
      (hi.add_const 1).div hD one_ne_zero
    rw [show ((0 : ℝ) + 1) / 1 = 1 by norm_num] at h
    refine h.congr' (hev.mono fun u hu => ?_)
    have := (kasner_den_pos u).ne'
    show _ = u * (1 + u) / (1 + u + u ^ 2)
    field_simp

/-- An ordered triple with `∑ p = ∑ p² = 1` and `p₁ ≠ 0` is `kasner (p₂/p₁)`, and `p₂/p₁ ≥ 1`. -/
theorem kasner_of_ratio {p : Fin 3 → ℝ} (h01 : p 0 ≤ p 1) (h12 : p 1 ≤ p 2) (hS : ∑ i, p i = 1)
    (hQ : ∑ i, p i ^ 2 = 1) (h1 : p 1 ≠ 0) : 1 ≤ p 2 / p 1 ∧ p = kasner (p 2 / p 1) := by
  rw [Fin.sum_univ_three] at hS hQ
  have hpos : 0 < p 1 := by
    refine lt_of_le_of_ne ?_ h1.symm
    by_contra h
    push Not at h
    nlinarith
  have hs : 0 < p 1 + p 2 := by linarith
  have hD : 1 + p 2 / p 1 + (p 2 / p 1) ^ 2 = (p 1 + p 2) / p 1 ^ 2 := by
    field_simp
    linear_combination (1 / 2 : ℝ) * hQ - (1 / 2 : ℝ) * (p 0 - p 1 - p 2 + 1) * hS
  refine ⟨(one_le_div hpos).2 h12, ?_⟩
  funext i
  fin_cases i
  · show p 0 = -(p 2 / p 1) / (1 + p 2 / p 1 + (p 2 / p 1) ^ 2)
    rw [hD]
    field_simp
    linear_combination (1 / 2 : ℝ) * (p 0 + p 1 + p 2 + 1) * hS - (1 / 2 : ℝ) * hQ
  · show p 1 = (1 + p 2 / p 1) / (1 + p 2 / p 1 + (p 2 / p 1) ^ 2)
    rw [hD]
    field_simp
  · show p 2 = p 2 / p 1 * (1 + p 2 / p 1) / (1 + p 2 / p 1 + (p 2 / p 1) ^ 2)
    rw [hD]
    field_simp

/-- **Every ordered vacuum Kasner metric is an epoch of the record or its end**: if `diag(−1, t^(2 pᵢ))` is a vacuum
solution with `p₀ ≤ p₁ ≤ p₂`, not all zero, then `p` is `(0, 0, 1)` or it is `kasner u` for exactly one `u ≥ 1`. -/
theorem ordered_vacuum {p : Fin 3 → ℝ} (hp : p ≠ 0) (h01 : p 0 ≤ p 1) (h12 : p 1 ≤ p 2)
    (hV : IsVacuum (kasnerMetric p) future) : p = ![0, 0, 1] ∨ ∃! u : ℝ, 1 ≤ u ∧ p = kasner u := by
  obtain ⟨hS, hQ⟩ := ((kasner_isVacuum_iff p).1 hV).resolve_left hp
  by_cases h1 : p 1 = 0
  · left
    rw [Fin.sum_univ_three, h1] at hS hQ
    rw [h1] at h01 h12
    have h0 : p 0 = 0 := by nlinarith
    have h2 : p 2 = 1 := by linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · right
    obtain ⟨hu, e⟩ := kasner_of_ratio h01 h12 hS hQ h1
    exact ⟨p 2 / p 1, ⟨hu, e⟩, fun v hv => kasner_injOn hv.1 hu (hv.2.symm.trans e)⟩

/-- **The ordered vacuum triples**: `0`, `(0, 0, 1)` and the epochs `kasner u`, `u ≥ 1`, and no others. -/
theorem ordered_vacuum_iff (p : Fin 3 → ℝ) :
    (p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ IsVacuum (kasnerMetric p) future) ↔
      p = 0 ∨ p = ![0, 0, 1] ∨ ∃ u : ℝ, 1 ≤ u ∧ p = kasner u := by
  constructor
  · rintro ⟨h01, h12, hV⟩
    by_cases hp : p = 0
    · exact Or.inl hp
    · exact Or.inr ((ordered_vacuum hp h01 h12 hV).imp_right ExistsUnique.exists)
  · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
    · exact ⟨le_rfl, le_rfl, (kasner_isVacuum_iff _).2 (Or.inl rfl)⟩
    · refine ⟨by simp, by simp, (kasner_isVacuum_iff _).2 (Or.inr ⟨?_, ?_⟩)⟩ <;> simp [Fin.sum_univ_three]
    · have h := (kasner_ordered_iff u).2 hu
      exact ⟨h.1, h.2, kasner_epoch_isVacuum u⟩

/-- **The end is needed**: `(0, 0, 1)` is an ordered vacuum triple, not zero, that is `kasner u` for no real `u`. -/
theorem end_not_epoch : ∃ p : Fin 3 → ℝ, p ≠ 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ IsVacuum (kasnerMetric p) future ∧
    ∀ u : ℝ, p ≠ kasner u := by
  have h := (ordered_vacuum_iff ![0, 0, 1]).2 (Or.inr (Or.inl rfl))
  exact ⟨![0, 0, 1], fun e => one_ne_zero (congrFun e 2), h.1, h.2.1, h.2.2, fun u e => kasner_ne_end u e.symm⟩

/-! ## 4. The range and BKL's map -/

/-- BKL's map sends `u > 1` into the range `u ≥ 1` of the ordered epochs. -/
theorem bkl_mem {u : ℝ} (hu : 1 < u) : 1 ≤ bkl u := by
  rcases le_or_gt 2 u with h | h
  · rw [bkl_of_two_le h]; linarith
  · rw [bkl_of_lt_two h]
    exact (one_le_inv₀ (by linarith)).2 (by linarith)

/-- At `u = 1` the map leaves the range: `bkl 1 = 0`, whose exponents `(0, 1, 0)` are not in order. -/
theorem bkl_one : bkl 1 = 0 ∧ kasner (bkl 1) = ![0, 1, 0] := by
  have h : bkl 1 = 0 := by rw [bkl_of_lt_two (by norm_num)]; simp
  refine ⟨h, ?_⟩
  rw [h]
  funext i
  fin_cases i <;> simp [kasner]

/-- **Each epoch and the next are ordered vacuum solutions**: for `u > 1` both `kasner u` and `kasner (bkl u)` are in
increasing order and solve Einstein's equations. -/
theorem bkl_vacuum {u : ℝ} (hu : 1 < u) :
    (kasner u 0 ≤ kasner u 1 ∧ kasner u 1 ≤ kasner u 2 ∧ IsVacuum (kasnerMetric (kasner u)) future) ∧
      kasner (bkl u) 0 ≤ kasner (bkl u) 1 ∧ kasner (bkl u) 1 ≤ kasner (bkl u) 2 ∧
        IsVacuum (kasnerMetric (kasner (bkl u))) future :=
  ⟨(ordered_vacuum_iff _).2 (Or.inr (Or.inr ⟨u, hu.le, rfl⟩)),
    (ordered_vacuum_iff _).2 (Or.inr (Or.inr ⟨bkl u, bkl_mem hu, rfl⟩))⟩

end RH.GravityLaw.Kasner
