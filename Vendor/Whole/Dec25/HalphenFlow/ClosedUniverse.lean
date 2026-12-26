import Vendor.Whole.Dec25.VortexJoins.RicciHomothety
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Vacuum

/-!
# One force, two laws: the closed universe under the Ricci flow and under Einstein's equations

Tom, 2026-12-25: "there should be ricci flow here", "and then chase this there is a lot here".

The closed homogeneous universe has three sides, `e^{b₀}, e^{b₁}, e^{b₂}` (`RH.GravityLaw.BianchiNine.bianchiNine`). The tree proves that in
the gauge `N = e^{Σb}` Einstein's vacuum equations are `bᵢ'' = wallForce b i` with a constraint (`bianchiNine_gauge_isVacuum_iff`), the
chaotic billiard.

* `ricci_still`: the Ricci tensor of the universe at rest is `−e^{−2Σb} wallForce b i` along the side `i` (`ricSide`).
* **`isRicciFlow_still_iff`**: the family of universes at rest solves the Ricci flow `∂_s g = −2 Ric` of `RH.VortexJoins.IsRicciFlow` exactly
  when `bᵢ' = e^{−2Σb} wallForce b i`. `still_speed_iff`: at the speed `e^{2Σb}`, exactly when `bᵢ' = wallForce b i`. **The force that is the
  acceleration in Einstein's equations is the velocity in the Ricci flow.**
* **`aniso_antitone`**: along the flow the unevenness `Σ (bᵢ − bⱼ)²` never increases; `aniso_rate_neg`: it strictly decreases unless the
  three sides are equal.
* `scal_rate`: `R' = 2|Ric|²` for this universe, derived from the flow. `UniverseLife.lean` beside this file
  concludes **`universe_life`**: if `R(0) > 0` the flow lasts less than `3/(2R(0))`.

**Triviality check.** The two laws share a force because both are the Ricci tensor of space: in Einstein's equations space's curvature
drives the second derivative, in the flow the first. That is known; what is new here is the statement on the tree's metric. The bouncing
under Einstein's law is not proved here (computed: from sides `1, 1.35, 1.73` the flow is round and gone at `1.83`, bound `2.26`, while
under Einstein's law the sides keep changing direction).

What is not here: that the flow starts from every shape and that the sides become equal in the limit (only that the unevenness does not
grow); the chart leaves out `sin θ = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.VortexJoins
open Real (exp log)

/-! ## 1. The universe at rest -/

/-- The closed universe with the sides `e^{cᵢ}`, at rest. -/
def still (c : Fin 3 → ℝ) : MetricField 4 := bianchiNine (fun _ => 1) fun i _ => c i

/-- The Ricci curvature along the side `i`. -/
def ricSide (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := -(wallForce c i / exp (2 * ∑ k, c k))

theorem still_apply (c : Fin 3 → ℝ) (x : Coord 4) (k j : Fin 4) :
    still c x k j = -(coframe x 0 k * coframe x 0 j) + ∑ i : Fin 3, coframe x i.succ k * coframe x i.succ j * exp (2 * c i) := by
  simp only [still, bianchiNine, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.transpose_apply]
  have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [h1, h2, h3]
  simp [frameMetric]
  ring

theorem ricci_still {c : Fin 3 → ℝ} {x : Coord 4} (hs : Real.sin (x 1) ≠ 0) (k j : Fin 4) :
    ricci (still c) k j x = ∑ i : Fin 3, coframe x i.succ k * coframe x i.succ j * (exp (2 * c i) * ricSide c i) := by
  rw [still, ricci_bianchiNine contDiffAt_const one_ne_zero hs fun i => contDiffAt_const, Fin.sum_univ_succ]
  simp only [ricFrame, Fin.cons_zero, Fin.cons_succ, ricSpace, deriv_const', ricSide]
  simp
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]

/-- The point where the three forms are the three coordinate directions. -/
def eastPt : Coord 4 := ![0, Real.pi / 2, 0, 0]

theorem coframe_eastPt (i j : Fin 3) : coframe eastPt i.succ j.succ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coframe, eastPt]

theorem coframe_eastPt_zero (j : Fin 3) : coframe eastPt 0 j.succ = 0 := by
  fin_cases j <;> simp [coframe]

/-- **The flow at the speed `v`, on the sides**: `∂_s g = −2v Ric` for the universe at rest is `cᵢ' = −v Ricᵢ`. -/
theorem still_speed_iff {c : ℝ → Fin 3 → ℝ} {s v : ℝ} :
    (∀ x : Coord 4, Real.sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (c s) x k j) (-2 * (v * ricci (still (c s)) k j x)) s) ↔
      ∀ i, HasDerivAt (fun s => c s i) (-(v * ricSide (c s) i)) s := by
  constructor
  · intro h i
    have hs : Real.sin (eastPt 1) ≠ 0 := by simp [eastPt]
    have h1 := h eastPt hs i.succ i.succ
    simp only [ricci_still hs, still_apply, coframe_eastPt, coframe_eastPt_zero] at h1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_zero,
      zero_add] at h1
    have h2 := (h1.log (Real.exp_ne_zero _)).div_const 2
    simp only [Real.log_exp] at h2
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only; ring
    · have := Real.exp_ne_zero (2 * c s i)
      field_simp
  · intro h x hs k j
    simp only [ricci_still hs, still_apply]
    have h1 : ∀ i : Fin 3, HasDerivAt (fun s => coframe x i.succ k * coframe x i.succ j * exp (2 * c s i))
        (coframe x i.succ k * coframe x i.succ j * (exp (2 * c s i) * (2 * -(v * ricSide (c s) i)))) s := fun i =>
      (((h i).const_mul 2).exp).const_mul _
    refine ((HasDerivAt.fun_sum fun i _ => h1 i).const_add _).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Ricci flow of the closed universe**: `bᵢ' = e^{−2Σb} wallForce b i`. -/
theorem isRicciFlow_still_iff {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsRicciFlow (fun s => still (c s)) I {x | Real.sin (x 1) ≠ 0} ↔
      ∀ s ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i / exp (2 * ∑ k, c s k)) s := by
  refine forall₂_congr fun s _ => ?_
  have h := still_speed_iff (c := c) (s := s) (v := 1)
  simp only [one_mul, ricSide, neg_neg] at h
  exact h

/-- **At the speed `e^{2Σb}` the velocity is the force of Einstein's equations**: `bᵢ' = wallForce b i`. -/
theorem still_gauge_iff {c : ℝ → Fin 3 → ℝ} {s : ℝ} :
    (∀ x : Coord 4, Real.sin (x 1) ≠ 0 → ∀ k j,
      HasDerivAt (fun s => still (c s) x k j) (-2 * (exp (2 * ∑ k, c s k) * ricci (still (c s)) k j x)) s) ↔
      ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i) s := by
  rw [still_speed_iff]
  refine forall_congr' fun i => ?_
  have h : -(exp (2 * ∑ k, c s k) * ricSide (c s) i) = wallForce (c s) i := by
    have := Real.exp_ne_zero (2 * ∑ k, c s k)
    unfold ricSide
    field_simp
  rw [h]

/-- **One force, two laws.** In the gauge of the billiard the same `wallForce` is the acceleration of the sides in Einstein's vacuum
equations and their velocity in the Ricci flow of space. -/
theorem one_force_two_laws {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    (IsVacuum (mixmasterMetric b) (eulerSlab I) → ∀ t ∈ I, ∀ i, deriv (deriv (b i)) t = wallForce (fun k => b k t) i) ∧
      ((∀ t ∈ I, ∀ x : Coord 4, Real.sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (fun i => b i s) x k j)
        (-2 * (exp (2 * ∑ k, b k t) * ricci (still fun i => b i t) k j x)) t) ↔
          ∀ t ∈ I, ∀ i, HasDerivAt (b i) (wallForce (fun k => b k t) i) t) :=
  ⟨fun h t ht i => ((bianchiNine_gauge_isVacuum_iff hI hb).1 h t ht).2 i,
    forall₂_congr fun _ _ => still_gauge_iff (c := fun s i => b i s)⟩

/-! ## 2. The unevenness -/

/-- `Σ (cᵢ − cⱼ)²`. -/
def aniso (c : Fin 3 → ℝ) : ℝ := (c 0 - c 1) ^ 2 + (c 1 - c 2) ^ 2 + (c 2 - c 0) ^ 2

/-- Its rate along the force. -/
def anisoRate (c : Fin 3 → ℝ) : ℝ :=
  2 * ((c 0 - c 1) * (wallForce c 0 - wallForce c 1) + (c 1 - c 2) * (wallForce c 1 - wallForce c 2) +
    (c 2 - c 0) * (wallForce c 2 - wallForce c 0))

theorem ordered_rate {a b c x y z : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z) (hx : 0 < x) :
    (a - b) * ((y - x) * (x + y - z)) + (b - c) * ((z - y) * (y + z - x)) + (c - a) * ((x - z) * (z + x - y)) ≤
      -(x * ((c - a) * (z - x))) := by
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = a + u + v := ⟨c - (a + u), by ring⟩
  obtain ⟨g, rfl⟩ : ∃ g, y = x + g := ⟨y - x, by ring⟩
  obtain ⟨h, rfl⟩ : ∃ h, z = x + g + h := ⟨z - (x + g), by ring⟩
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hg : 0 ≤ g := by linarith
  have hh : 0 ≤ h := by linarith
  have key : 0 ≤ u * g * x + u * h * h + v * g * h + v * h * (x + 2 * g + h) + v * h * h := by positivity
  nlinarith [key]

/-- **The unevenness never grows**: its rate is at most minus the smallest square side times `(c_max − c_min)(e^{2c_max} − e^{2c_min})`. -/
theorem anisoRate_le (c : Fin 3 → ℝ) : anisoRate c ≤ 0 ∧ (anisoRate c = 0 → c 0 = c 1 ∧ c 1 = c 2) := by
  have hm : ∀ {a b : ℝ}, a ≤ b → exp (2 * a) ≤ exp (2 * b) := fun h => Real.exp_le_exp.2 (by linarith)
  have h0 := Real.exp_pos (2 * c 0)
  have h1 := Real.exp_pos (2 * c 1)
  have h2 := Real.exp_pos (2 * c 2)
  have main : ∀ a b d : ℝ, a ≤ b → b ≤ d → anisoRate c = 2 * ((a - b) * ((exp (2 * b) - exp (2 * a)) *
      (exp (2 * a) + exp (2 * b) - exp (2 * d))) + (b - d) * ((exp (2 * d) - exp (2 * b)) *
      (exp (2 * b) + exp (2 * d) - exp (2 * a))) + (d - a) * ((exp (2 * a) - exp (2 * d)) *
      (exp (2 * d) + exp (2 * a) - exp (2 * b)))) → anisoRate c ≤ 0 ∧ (anisoRate c = 0 → a = b ∧ b = d) := by
    intro a b d hab hbd he
    have hr := ordered_rate hab hbd (hm hab) (hm hbd) (Real.exp_pos (2 * a))
    have hn : 0 ≤ exp (2 * a) * ((d - a) * (exp (2 * d) - exp (2 * a))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (sub_nonneg.2 (hm (hab.trans hbd))))
    rw [he]
    refine ⟨by linarith, fun h => ?_⟩
    have h3 : exp (2 * a) * ((d - a) * (exp (2 * d) - exp (2 * a))) = 0 := by linarith
    have h4 : d = a := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact absurd h5 (Real.exp_ne_zero _)
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · have := Real.exp_injective (sub_eq_zero.1 h6); linarith
    exact ⟨by linarith, by linarith⟩
  have hu : anisoRate c = 2 * ((c 0 - c 1) * (wallForce c 0 - wallForce c 1) + (c 1 - c 2) * (wallForce c 1 - wallForce c 2) +
    (c 2 - c 0) * (wallForce c 2 - wallForce c 0)) := rfl
  rw [wallForce_zero, wallForce_one, wallForce_two] at hu
  rcases le_total (c 0) (c 1) with h01 | h01 <;> rcases le_total (c 1) (c 2) with h12 | h12 <;>
    rcases le_total (c 0) (c 2) with h02 | h02
  · obtain ⟨m1, m2⟩ := main _ _ _ h01 h12 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨(m2 h).1, (m2 h).2⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h01 h12 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨(m2 h).1, (m2 h).2⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h02 h12 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨by linarith [(m2 h).1, (m2 h).2], by linarith [(m2 h).2]⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h02 h01 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨(m2 h).2, by linarith [(m2 h).1, (m2 h).2]⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h01 h02 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨by linarith [(m2 h).1], by linarith [(m2 h).1, (m2 h).2]⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h12 h02 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨by linarith [(m2 h).1, (m2 h).2], (m2 h).1⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h12 h01 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨by linarith [(m2 h).1, (m2 h).2], by linarith [(m2 h).1]⟩⟩
  · obtain ⟨m1, m2⟩ := main _ _ _ h12 h01 (by rw [hu]; ring)
    exact ⟨m1, fun h => ⟨by linarith [(m2 h).1, (m2 h).2], by linarith [(m2 h).1]⟩⟩

theorem aniso_hasDerivAt {c : ℝ → Fin 3 → ℝ} {s w : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (w * wallForce (c s) i) s) :
    HasDerivAt (fun s => aniso (c s)) (w * anisoRate (c s)) s := by
  refine (((((h 0).fun_sub (h 1)).fun_pow 2).fun_add (((h 1).fun_sub (h 2)).fun_pow 2)).fun_add (((h 2).fun_sub (h 0)).fun_pow 2)).congr_deriv ?_
  unfold anisoRate
  push_cast
  ring

/-- **Along the Ricci flow the closed universe never gets less round.** -/
theorem aniso_antitone {c : ℝ → Fin 3 → ℝ} {L : ℝ}
    (h : IsRicciFlow (fun s => still (c s)) (Set.Icc 0 L) {x | Real.sin (x 1) ≠ 0}) :
    AntitoneOn (fun s => aniso (c s)) (Set.Icc 0 L) := by
  rw [isRicciFlow_still_iff] at h
  have hd : ∀ s ∈ Set.Icc 0 L, HasDerivAt (fun s => aniso (c s)) ((exp (2 * ∑ k, c s k))⁻¹ * anisoRate (c s)) s := fun s hs =>
    aniso_hasDerivAt fun i => (h s hs i).congr_deriv (by rw [div_eq_inv_mul])
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hd s (interior_subset hs)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Real.exp_pos _).le) (anisoRate_le _).1

/-- It strictly falls unless the three sides are equal. -/
theorem aniso_rate_neg {c : Fin 3 → ℝ} (h : ¬(c 0 = c 1 ∧ c 1 = c 2)) : anisoRate c < 0 :=
  lt_of_le_of_ne (anisoRate_le c).1 fun h0 => h ((anisoRate_le c).2 h0)

/-! ## 3. The life of the universe -/

/-- The scalar curvature of the universe at rest. -/
def scal (c : Fin 3 → ℝ) : ℝ := ∑ i, ricSide c i

/-- **`R' = 2|Ric|²`, derived**: along `cᵢ' = −Ricᵢ` the scalar curvature moves at twice the square of the Ricci tensor. -/
theorem scal_rate {c : ℝ → Fin 3 → ℝ} {s : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (-ricSide (c s) i) s) :
    HasDerivAt (fun s => scal (c s)) (2 * ∑ i, ricSide (c s) i ^ 2) s := by
  have hA : ∀ i, HasDerivAt (fun s => exp (2 * c s i)) (exp (2 * c s i) * (2 * -ricSide (c s) i)) s := fun i =>
    ((h i).const_mul 2).exp
  have e : ∀ s, scal (c s) = (exp (2 * c s 0) * exp (2 * c s 1) + exp (2 * c s 1) * exp (2 * c s 2) +
      exp (2 * c s 2) * exp (2 * c s 0) - (exp (2 * c s 0) ^ 2 + exp (2 * c s 1) ^ 2 + exp (2 * c s 2) ^ 2) / 2) /
        (exp (2 * c s 0) * exp (2 * c s 1) * exp (2 * c s 2)) := fun s => by
    simp only [scal, ricSide, exp_two_sum]
    simp only [Fin.sum_univ_three, wallForce_zero, wallForce_one, wallForce_two]
    ring
  have h0 := Real.exp_ne_zero (2 * c s 0)
  have h1 := Real.exp_ne_zero (2 * c s 1)
  have h2 := Real.exp_ne_zero (2 * c s 2)
  have hN := (((((hA 0).fun_mul (hA 1)).fun_add ((hA 1).fun_mul (hA 2))).fun_add ((hA 2).fun_mul (hA 0))).fun_sub
    (((((hA 0).fun_pow 2).fun_add ((hA 1).fun_pow 2)).fun_add ((hA 2).fun_pow 2)).div_const 2)).fun_div
      (((hA 0).fun_mul (hA 1)).fun_mul (hA 2)) (mul_ne_zero (mul_ne_zero h0 h1) h2)
  refine (hN.congr_of_eventuallyEq (Filter.Eventually.of_forall e)).congr_deriv ?_
  simp only [ricSide, exp_two_sum]
  simp only [Fin.sum_univ_three, wallForce_zero, wallForce_one, wallForce_two]
  generalize exp (2 * c s 0) = x at *
  generalize exp (2 * c s 1) = y at *
  generalize exp (2 * c s 2) = z at *
  field_simp
  ring

end RH.HalphenFlow

#print axioms RH.HalphenFlow.ricci_still
#print axioms RH.HalphenFlow.isRicciFlow_still_iff
#print axioms RH.HalphenFlow.one_force_two_laws
#print axioms RH.HalphenFlow.aniso_antitone
#print axioms RH.HalphenFlow.aniso_rate_neg
#print axioms RH.HalphenFlow.scal_rate
