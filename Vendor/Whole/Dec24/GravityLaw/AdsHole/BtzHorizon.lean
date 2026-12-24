import Vendor.Whole.Dec24.GravityLaw.AdsHole.Btz

/-!
# The two horizons of the rotating hole in three dimensions

The horizons, null Killing fields and surface gravities of `btz ℓ M J`, and the tree's `RH.KerrComplexTime.btz_two_horizons` as
a statement about this metric; at `J = 0` the metric is the `n = 0` member of the static family (`btz_zero`).

On the proof path: the three-dimensional hole of the record is a solution of Einstein's equations, and the law `κ₊ r₊ = κ₋ r₋` is a
law of its surface gravities.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix
open RH.GravityLaw.Calculus

variable {ℓ M J : ℝ}

/-- The Killing field `∂_t + Ω ∂_φ`. -/
def corot (Ω : ℝ) : Coord 3 := ![1, 0, Ω]

theorem btz_update {i : Fin 3} (hi : i ≠ 1) (q : Coord 3) (s : ℝ) : btz ℓ M J (Function.update q i s) = btz ℓ M J q := by
  have h : (Function.update q i s) 1 = q 1 := Function.update_of_ne hi.symm _ _
  simp only [btz, h]

/-- **`∂_t + Ω ∂_φ` is a Killing field** for every `Ω`. -/
theorem isKilling_corot (Ω : ℝ) (U : Set (Coord 3)) : IsKilling (btz ℓ M J) (fun _ => corot Ω) U := by
  intro p _ i j
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [coordPartial_const, mul_zero, add_zero]
  by_cases ha : a = 1
  · subst ha; simp [corot]
  · rw [coordPartial_eq_zero_of_update (fun q s => by rw [btz_update ha]), mul_zero]

/-- The lapse with its two zeros, as in the tree's `btz_two_horizons`. -/
theorem btzN_eq {a b r : ℝ} (hℓ : 0 < ℓ) (hr : r ≠ 0) (hM : a ^ 2 + b ^ 2 = M * ℓ ^ 2) (hJ : a * b = J * ℓ / 2) :
    btzN ℓ M J r = (r ^ 2 - a ^ 2) * (r ^ 2 - b ^ 2) / (ℓ ^ 2 * r ^ 2) := by
  have hJ' : J = 2 * a * b / ℓ := by field_simp; linarith
  have hM' : M = (a ^ 2 + b ^ 2) / ℓ ^ 2 := by field_simp; linarith
  rw [btzN, hJ', hM']; field_simp; ring

/-- **The horizons of the metric are `r₊` and `r₋`.** -/
theorem btzN_eq_zero_iff {rp rm r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (hM : rp ^ 2 + rm ^ 2 = M * ℓ ^ 2)
    (hJ : rp * rm = J * ℓ / 2) (hp : 0 < rp) (hm : 0 ≤ rm) : btzN ℓ M J r = 0 ↔ r = rp ∨ r = rm := by
  rw [btzN_eq hℓ hr.ne' hM hJ, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    pow_left_inj₀ hr.le hp.le two_ne_zero, pow_left_inj₀ hr.le hm two_ne_zero]
  have : ℓ ^ 2 * r ^ 2 ≠ 0 := by positivity
  simp [this]

/-- The norm of `∂_t + Ω ∂_φ` for `Ω = b/(ℓa)`: `−(a² − b²)(r² − a²)/(ℓ²a²)`. -/
theorem quad_corot {a b : ℝ} (hℓ : 0 < ℓ) (ha : a ≠ 0) (hM : a ^ 2 + b ^ 2 = M * ℓ ^ 2) (hJ : a * b = J * ℓ / 2)
    {q : Coord 3} (hr : q 1 ≠ 0) :
    -quad (btz ℓ M J) q (corot (b / (ℓ * a))) = (a ^ 2 - b ^ 2) / (ℓ ^ 2 * a ^ 2) * (q 1 ^ 2 - a ^ 2) := by
  have hJ' : J = 2 * a * b / ℓ := by field_simp; linarith
  have hM' : M = (a ^ 2 + b ^ 2) / ℓ ^ 2 := by field_simp; linarith
  have c0 : corot (b / (ℓ * a)) 0 = 1 := rfl
  have c1 : corot (b / (ℓ * a)) 1 = 0 := rfl
  have c2 : corot (b / (ℓ * a)) 2 = b / (ℓ * a) := rfl
  rw [quad_btz, c0, c1, c2, zero_pow two_ne_zero, zero_div]
  simp only [btzN, hJ', hM']
  field_simp
  ring

/-- **The field `∂_t + Ω ∂_φ` is null at the horizon `a`.** -/
theorem quad_corot_horizon {a b : ℝ} (hℓ : 0 < ℓ) (ha : a ≠ 0) (hM : a ^ 2 + b ^ 2 = M * ℓ ^ 2)
    (hJ : a * b = J * ℓ / 2) {q : Coord 3} (hq : q 1 = a) : quad (btz ℓ M J) q (corot (b / (ℓ * a))) = 0 := by
  have h := quad_corot hℓ ha hM hJ (q := q) (by rw [hq]; exact ha)
  rw [hq, sub_self, mul_zero, neg_eq_zero] at h
  exact h

theorem kappaSq_btz {a b : ℝ} (hℓ : 0 < ℓ) (ha : a ≠ 0) (hab : a ^ 2 ≠ b ^ 2) (hM : a ^ 2 + b ^ 2 = M * ℓ ^ 2)
    (hJ : a * b = J * ℓ / 2) {p : Coord 3} (hr : p 1 ≠ 0) (hpa : p 1 ^ 2 ≠ a ^ 2) (hN : btzN ℓ M J (p 1) ≠ 0) :
    kappaSq (btz ℓ M J) (corot (b / (ℓ * a))) p = (p 1 ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) / (ℓ ^ 4 * a ^ 2) := by
  have hU : ∀ᶠ q : Coord 3 in 𝓝 p, q 1 ≠ 0 := (continuous_apply 1).continuousAt.eventually_ne hr
  have hd : ∀ i, coordPartial i (fun q => -quad (btz ℓ M J) q (corot (b / (ℓ * a)))) p =
      if i = 1 then (a ^ 2 - b ^ 2) / (ℓ ^ 2 * a ^ 2) * (2 * p 1) else 0 := by
    intro i
    rw [coordPartial_congr (hU.mono fun q hq => quad_corot hℓ ha hM hJ hq) i,
      coordPartial_coord_fun (fun r => (a ^ 2 - b ^ 2) / (ℓ ^ 2 * a ^ 2) * (r ^ 2 - a ^ 2)) i 1 p,
      (((hasDerivAt_pow 2 (p 1)).sub_const (a ^ 2)).const_mul ((a ^ 2 - b ^ 2) / (ℓ ^ 2 * a ^ 2))).deriv]
    norm_num
  have h1 : p 1 ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.2 hpa
  have h2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.2 hab
  have hi : inverseMetric (btz ℓ M J) p 1 1 = btzN ℓ M J (p 1) := by rw [inverseMetric_btz hr hN]; simp
  rw [kappaSq, quad_corot hℓ ha hM hJ hr]
  simp only [hd, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hi]
  rw [btzN_eq hℓ hr hM hJ]
  field_simp
  ring

/-- **The surface gravity of the horizon `a`**, the other horizon being `b`: the limit of `|∇N|²/(4N)` for the field null there is the
square of `(a² − b²)/(ℓ²a)`. With `(a, b) = (r₊, r₋)` it is the outer horizon, with `(r₋, r₊)` the inner one. -/
theorem tendsto_kappaSq_btz {a b : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hM : a ^ 2 + b ^ 2 = M * ℓ ^ 2) (hJ : a * b = J * ℓ / 2) (t φ : ℝ) :
    Tendsto (fun r => kappaSq (btz ℓ M J) (corot (b / (ℓ * a))) ![t, r, φ]) (𝓝[≠] a)
      (𝓝 (((a ^ 2 - b ^ 2) / (ℓ ^ 2 * a)) ^ 2)) := by
  have hab2 : a ^ 2 ≠ b ^ 2 := fun h => hab ((pow_left_inj₀ ha.le hb two_ne_zero).1 h)
  have hc : ContinuousAt (fun r : ℝ => (r ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) / (ℓ ^ 4 * a ^ 2)) a := by fun_prop
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  rw [show (a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) / (ℓ ^ 4 * a ^ 2) = ((a ^ 2 - b ^ 2) / (ℓ ^ 2 * a)) ^ 2 by
    field_simp] at hl
  refine hl.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ha), nhdsWithin_le_nhds (isOpen_ne.mem_nhds hab),
    self_mem_nhdsWithin] with r h1 h2 h3
  have h3' : r ≠ a := h3
  exact (kappaSq_btz (p := ![t, r, φ]) hℓ ha.ne' hab2 hM hJ (show r ≠ 0 from h1.ne')
    (show r ^ 2 ≠ a ^ 2 from fun h => h3' ((pow_left_inj₀ h1.le ha.le two_ne_zero).1 h))
    (show btzN ℓ M J r ≠ 0 from fun h => ((btzN_eq_zero_iff hℓ h1 hM hJ ha hb).1 h).elim h3' h2)).symm

/-- **The tree's `btz_two_horizons` is a theorem about this metric.** For `0 < r₋ < r₊` with `r₊² + r₋² = Mℓ²`, `r₊r₋ = Jℓ/2`: the metric
is Einstein with constant `−2/ℓ²`; `N` has the tree's factorisation; and nonnegative numbers `κ₊`, `κ₋` whose squares are the
limits of `|∇N|²/(4N)` at the two horizons, for the Killing fields null there, are the tree's two numbers and satisfy
`κ₊ r₊ = κ₋ r₋`. -/
theorem btz_law {rp rm : ℝ} (hℓ : 0 < ℓ) (hm : 0 < rm) (hlt : rm < rp) (hM : rp ^ 2 + rm ^ 2 = M * ℓ ^ 2)
    (hJ : rp * rm = J * ℓ / 2) :
    IsEinstein (btz ℓ M J) (-2 / ℓ ^ 2) (btzDomain ℓ M J) ∧
    (∀ r : ℝ, r ≠ 0 → btzN ℓ M J r = (r ^ 2 - rp ^ 2) * (r ^ 2 - rm ^ 2) / (ℓ ^ 2 * r ^ 2)) ∧
    ∀ (t φ κp κm : ℝ), 0 ≤ κp → 0 ≤ κm →
      Tendsto (fun r => kappaSq (btz ℓ M J) (corot (rm / (ℓ * rp))) ![t, r, φ]) (𝓝[≠] rp) (𝓝 (κp ^ 2)) →
      Tendsto (fun r => kappaSq (btz ℓ M J) (corot (rp / (ℓ * rm))) ![t, r, φ]) (𝓝[≠] rm) (𝓝 (κm ^ 2)) →
      κp = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rp) ∧ κm = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rm) ∧ κp * rp = κm * rm := by
  have hp : 0 < rp := hm.trans hlt
  refine ⟨isEinstein_btz M J hℓ.ne', fun r hr => (RH.KerrComplexTime.btz_two_horizons hℓ hr hM hJ hp hm).1,
    fun t φ κp κm h1 h2 h3 h4 => ?_⟩
  have h5 : 0 < rp ^ 2 - rm ^ 2 := by nlinarith
  have e1 := tendsto_nhds_unique h3 (tendsto_kappaSq_btz hℓ hp hm.le hlt.ne' hM hJ t φ)
  have e2 := tendsto_nhds_unique h4
    (tendsto_kappaSq_btz hℓ hm hp.le hlt.ne (by rw [add_comm]; exact hM) (by rw [mul_comm]; exact hJ) t φ)
  rw [show (rm ^ 2 - rp ^ 2) / (ℓ ^ 2 * rm) = -((rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rm)) by ring, neg_sq] at e2
  have k1 : κp = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rp) := (pow_left_inj₀ h1 (by positivity) two_ne_zero).1 e1
  have k2 : κm = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rm) := (pow_left_inj₀ h2 (by positivity) two_ne_zero).1 e2
  refine ⟨k1, k2, ?_⟩
  rw [k1, k2]
  exact (RH.KerrComplexTime.btz_two_horizons hℓ hp.ne' hM hJ hp hm).2

/-- The domain of the chart is nonempty when the hole has two horizons: it contains every `r > r₊`. -/
theorem btzDomain_nonempty {rp rm : ℝ} (hℓ : 0 < ℓ) (hm : 0 ≤ rm) (hlt : rm < rp) (hM : rp ^ 2 + rm ^ 2 = M * ℓ ^ 2)
    (hJ : rp * rm = J * ℓ / 2) : (btzDomain ℓ M J).Nonempty := by
  have hp : 0 < rp := lt_of_le_of_lt hm hlt
  refine ⟨![0, rp + 1, 0], show 0 < rp + 1 by linarith, ?_⟩
  show btzN ℓ M J (rp + 1) ≠ 0
  intro h
  rcases (btzN_eq_zero_iff hℓ (by linarith) hM hJ hp hm).1 h with h | h <;> linarith

/-- Without rotation the metric is the `n = 0` member of the static family, with the planar chart of the one-dimensional horizon. -/
theorem btz_zero (ℓ M : ℝ) : (btz ℓ M 0 : MetricField 3) = hole 0 0 M ℓ := by
  funext q
  have hc : conf (n := 0) 0 q = 1 := by simp [conf]
  have hl : lapse 0 0 M ℓ (q 1) = btzN ℓ M 0 (q 1) := by simp [lapse, btzN]; ring
  have e : hole 0 0 M ℓ q = Matrix.diagonal (statDiag (-1) 0 (lapse 0 0 M ℓ) q) := rfl
  have e0 : statDiag (n := 0) (-1) 0 (lapse 0 0 M ℓ) q 0 = -btzN ℓ M 0 (q 1) := by rw [statDiag_zero, hl]; ring
  have e1 : statDiag (n := 0) (-1) 0 (lapse 0 0 M ℓ) q 1 = (btzN ℓ M 0 (q 1))⁻¹ := by rw [statDiag_one, hl]
  have e2 : statDiag (n := 0) (-1) 0 (lapse 0 0 M ℓ) q 2 = q 1 ^ 2 := by
    show (q 1 / conf (n := 0) 0 q) ^ 2 = _
    rw [hc, div_one]
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [btz, Matrix.diagonal_apply]
  · exact hl.symm
  · exact hl.symm
  · exact e2.symm

end RH.GravityLaw.AdsHole
