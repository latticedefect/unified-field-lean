import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi
import Mathlib.Tactic.FinCases

/-!
# Low dimensions, Einstein metrics and Schur's lemma

In dimension 3 the Riemann tensor is an explicit expression in the metric and the Ricci tensor; in dimension 2 it is one
in the metric and the scalar curvature. In dimension at least 3 a `C³` metric on a connected open set with `Ric = c g` for
a function `c` has `c` constant, and Einstein's equations without source and with cosmological constant `Λ` say exactly
`Ric = (2Λ/(n − 2)) g`.

On the proof path: this is what fixes the constant in `IsEinstein` from the equations, and what says that a vacuum in
dimension 3 has no curvature.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Identities

open scoped BigOperators Matrix Topology ContDiff
open RH.GravityLaw.Covariance

/-! ## Arrays with two antisymmetric pairs -/

/-- In dimension 3 an array `b^{lk}_{ij}` antisymmetric in each pair is determined by its contraction
`P^k_j = ∑_l b^{lk}_{lj}`. -/
theorem array_three (b : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (h1 : ∀ l k i j, b l k i j = -b k l i j)
    (h2 : ∀ l k i j, b l k i j = -b l k j i) (l k i j : Fin 3) :
    b l k i j = (if l = i then ∑ a, b a k a j else 0) - (if l = j then ∑ a, b a k a i else 0) -
      (if k = i then ∑ a, b a l a j else 0) + (if k = j then ∑ a, b a l a i else 0) -
      (1 / 2 : ℝ) * (∑ c, ∑ a, b a c a c) *
        ((if l = i then 1 else 0) * (if k = j then 1 else 0) - (if l = j then 1 else 0) * (if k = i then 1 else 0)) := by
  have d1 : ∀ a i j, b a a i j = 0 := fun a i j => by linarith [h1 a a i j]
  have d2 : ∀ l k a, b l k a a = 0 := fun l k a => by linarith [h2 l k a a]
  have e10 : ∀ i j, b 1 0 i j = -b 0 1 i j := fun i j => h1 1 0 i j
  have e20 : ∀ i j, b 2 0 i j = -b 0 2 i j := fun i j => h1 2 0 i j
  have e21 : ∀ i j, b 2 1 i j = -b 1 2 i j := fun i j => h1 2 1 i j
  have f10 : ∀ l k, b l k 1 0 = -b l k 0 1 := fun l k => h2 l k 1 0
  have f20 : ∀ l k, b l k 2 0 = -b l k 0 2 := fun l k => h2 l k 2 0
  have f21 : ∀ l k, b l k 2 1 = -b l k 1 2 := fun l k => h2 l k 2 1
  fin_cases l <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, d1, d2, e10, e20, e21, f10, f20, f21] <;> ring

/-- In dimension 2 an array antisymmetric in each pair is determined by its double contraction. -/
theorem array_two (b : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (h1 : ∀ l k i j, b l k i j = -b k l i j)
    (h2 : ∀ l k i j, b l k i j = -b l k j i) (l k i j : Fin 2) :
    b l k i j = (1 / 2 : ℝ) * (∑ c, ∑ a, b a c a c) *
      ((if l = i then 1 else 0) * (if k = j then 1 else 0) - (if l = j then 1 else 0) * (if k = i then 1 else 0)) := by
  have d1 : ∀ a i j, b a a i j = 0 := fun a i j => by linarith [h1 a a i j]
  have d2 : ∀ l k a, b l k a a = 0 := fun l k a => by linarith [h2 l k a a]
  have e10 : ∀ i j, b 1 0 i j = -b 0 1 i j := fun i j => h1 1 0 i j
  have f10 : ∀ l k, b l k 1 0 = -b l k 0 1 := fun l k => h2 l k 1 0
  fin_cases l <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, d1, d2, e10, f10] <;> ring

/-! ## The Riemann tensor from the Ricci tensor -/

section General

variable {n : ℕ} {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

/-- `R^l_{kij} = ∑_s R^{ls}_{ij} g_{sk}`. -/
theorem riemann_eq_riemUp (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemann g l k i j p = ∑ s, riemUp g i j p l s * g p s k := by
  have h : riemM g i j p = riemUp g i j p * g p := by
    rw [riemUp, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp))]
  exact (congrFun (congrFun h l) k).trans (Matrix.mul_apply ..)

/-- `∑_s R^s_j g_{sk} = R_{kj}`. -/
theorem lower_ricciMixed (hg : IsMetricOn g V) (hp : p ∈ V) (k j : Fin n) :
    ∑ s, ricciMixed g p s j * g p s k = ricci g k j p := by
  have h : g p * ricciMixed g p = ricM g p := by
    rw [ricciMixed, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp))]
  have := congrFun (congrFun h k) j
  rw [Matrix.mul_apply] at this
  rw [show ricci g k j p = ricM g p k j from rfl, ← this]
  exact Finset.sum_congr rfl fun s _ => by rw [(hg.symm p hp).apply k s, mul_comm]

end General

/-- **In dimension 3 the Riemann tensor is determined by the Ricci tensor**:
`R^l_{kij} = δ^l_i R_{kj} − δ^l_j R_{ki} − g_{ki} R^l_j + g_{kj} R^l_i − ½ R (δ^l_i g_{kj} − δ^l_j g_{ki})`. -/
theorem riemann_three {g : MetricField 3} {V : Set (Coord 3)} {p : Coord 3} (hV : IsOpen V) (hg : IsMetricOn g V)
    (hp : p ∈ V) (l k i j : Fin 3) :
    riemann g l k i j p = (if l = i then ricci g k j p else 0) - (if l = j then ricci g k i p else 0) -
      g p k i * ricciMixed g p l j + g p k j * ricciMixed g p l i -
      (1 / 2 : ℝ) * scalarCurvature g p * ((if l = i then g p k j else 0) - (if l = j then g p k i else 0)) := by
  have hs : ∀ a b, g p a b = g p b a := fun a b => (hg.symm p hp).apply b a
  have key := array_three (fun l k i j => riemUp g i j p l k) (fun l k i j => riemUp_antisymm hV hg hp i j l k)
    (fun l k i j => riemUp_antisymm_right g i j l k p) l
  simp only [← ricciMixed_apply hg hp, ← scalarCurvature_eq_trace hg hp] at key
  rw [riemann_eq_riemUp hg hp]
  simp only [key, ← lower_ricciMixed hg hp, hs k i, hs k j]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring

/-- Two 3-dimensional metrics with the same components and the same Ricci tensor at `p` have the same Riemann tensor
at `p`. -/
theorem riemann_three_determined {g h : MetricField 3} {U V : Set (Coord 3)} {p : Coord 3} (hU : IsOpen U)
    (hV : IsOpen V) (hg : IsMetricOn g U) (hh : IsMetricOn h V) (hpU : p ∈ U) (hpV : p ∈ V) (e : g p = h p)
    (hR : ∀ k j, ricci g k j p = ricci h k j p) (l k i j : Fin 3) :
    riemann g l k i j p = riemann h l k i j p := by
  have hM : ricciMixed g p = ricciMixed h p := by
    simp only [ricciMixed, e]
    congr 1
    ext k j; exact hR k j
  have hS : scalarCurvature g p = scalarCurvature h p := by
    simp only [scalarCurvature, inverseMetric, e, hR]
  rw [riemann_three hU hg hpU, riemann_three hV hh hpV, hM, hS, e]
  simp only [hR]

/-- **A 3-dimensional vacuum is flat**: the Riemann tensor vanishes wherever the vacuum equations hold. -/
theorem flat_of_isVacuum_three {g : MetricField 3} {V : Set (Coord 3)} (hV : IsOpen V) (hg : IsMetricOn g V)
    (h : IsVacuum g V) {p : Coord 3} (hp : p ∈ V) (l k i j : Fin 3) : riemann g l k i j p = 0 := by
  have hM : ∀ a b, ricciMixed g p a b = 0 := fun a b => by
    simp only [ricciMixed, Matrix.mul_apply, ricM, Matrix.of_apply, h p hp, mul_zero, Finset.sum_const_zero]
  rw [riemann_three hV hg hp, scalarCurvature_eq_trace hg hp]
  simp [hM, h p hp]

/-- **In dimension 2 the Riemann tensor is determined by the scalar curvature**:
`R^l_{kij} = ½ R (δ^l_i g_{kj} − δ^l_j g_{ki})`. -/
theorem riemann_two_dim {g : MetricField 2} {V : Set (Coord 2)} {p : Coord 2} (hV : IsOpen V) (hg : IsMetricOn g V)
    (hp : p ∈ V) (l k i j : Fin 2) :
    riemann g l k i j p = (1 / 2 : ℝ) * scalarCurvature g p *
      ((if l = i then g p k j else 0) - (if l = j then g p k i else 0)) := by
  have hs : ∀ a b, g p a b = g p b a := fun a b => (hg.symm p hp).apply b a
  have key := array_two (fun l k i j => riemUp g i j p l k) (fun l k i j => riemUp_antisymm hV hg hp i j l k)
    (fun l k i j => riemUp_antisymm_right g i j l k p) l
  simp only [← ricciMixed_apply hg hp, ← scalarCurvature_eq_trace hg hp] at key
  rw [riemann_eq_riemUp hg hp]
  simp only [key, hs k i, hs k j]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp

/-- In dimension 2, `R_{kj} = ½ R g_{kj}`. -/
theorem ricci_two_dim {g : MetricField 2} {V : Set (Coord 2)} {p : Coord 2} (hV : IsOpen V) (hg : IsMetricOn g V)
    (hp : p ∈ V) (k j : Fin 2) : ricci g k j p = (1 / 2 : ℝ) * scalarCurvature g p * g p k j := by
  simp only [ricci, riemann_two_dim hV hg hp]
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The Einstein tensor of a 2-dimensional metric vanishes. -/
theorem einsteinTensor_two_dim {g : MetricField 2} {V : Set (Coord 2)} {p : Coord 2} (hV : IsOpen V)
    (hg : IsMetricOn g V) (hp : p ∈ V) (k j : Fin 2) : einsteinTensor g k j p = 0 := by
  rw [einsteinTensor, ricci_two_dim hV hg hp, sub_self]

/-! ## Einstein metrics -/

section Einstein

variable {n : ℕ} {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

/-- `Ric = c g` at `p` gives `R^k_j = c δ^k_j`. -/
theorem ricciMixed_of_einstein (hg : IsMetricOn g V) (hp : p ∈ V) {c : ℝ} (h : ∀ k j, ricci g k j p = c * g p k j) :
    ricciMixed g p = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have e : ricM g p = c • g p := by ext k j; exact h k j
  rw [ricciMixed, e, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp))]

/-- `Ric = c g` at `p` gives `R = n c`. -/
theorem scalarCurvature_of_einstein (hg : IsMetricOn g V) (hp : p ∈ V) {c : ℝ}
    (h : ∀ k j, ricci g k j p = c * g p k j) : scalarCurvature g p = n * c := by
  rw [scalarCurvature_eq_trace hg hp, ricciMixed_of_einstein hg hp h]
  simp

/-- **Schur's lemma**: in dimension at least 3, a `C³` metric on a connected open set with `Ric = c g` for a function `c`
has `c` constant, and is an Einstein metric. -/
theorem schur (hn : 3 ≤ n) (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V)
    (h3 : ∀ q ∈ V, SmoothM 3 g q) {c : Coord n → ℝ} (h : ∀ q ∈ V, ∀ k j, ricci g k j q = c q * g q k j) :
    ∃ c₀ : ℝ, (∀ q ∈ V, c q = c₀) ∧ IsEinstein g c₀ V := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have eS : ∀ q ∈ V, c q = (n : ℝ)⁻¹ * scalarCurvature g q := fun q hq => by
    rw [scalarCurvature_of_einstein hg hq (h q hq), inv_mul_cancel_left₀ hn0]
  have hD : ∀ q ∈ V, DifferentiableAt ℝ c q := fun q hq =>
    ((differentiableAt_scalarCurvature hV hg hq (h3 q hq)).const_mul (n : ℝ)⁻¹).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds hq) eS)
  have hz : ∀ q ∈ V, ∀ m, coordPartial m c q = 0 := fun q hq m => by
    have e1 : coordPartial m (scalarCurvature g) q = n * coordPartial m c q := by
      rw [← Calculus.coordPartial_const_mul]
      exact Calculus.coordPartial_congr (Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr =>
        scalarCurvature_of_einstein hg hr (h r hr)) m
    have e2 := contracted_bianchi hV hg hq (h3 q hq) m
    rw [e1, mixedDiv_congr (Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr =>
      ricciMixed_of_einstein hg hr (h r hr)), mixedDiv_smul_one g q c] at e2
    have : ((n : ℝ) - 2) * coordPartial m c q = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  obtain ⟨c₀, hc₀⟩ := hV.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc
    (fun q hq => (hD q hq).differentiableWithinAt) (fun q hq => by
      ext v
      rw [fderiv_vec c q v]
      simp [hz q hq])
  exact ⟨c₀, hc₀, fun q hq k j => by rw [h q hq, hc₀ q hq]⟩

/-- **Einstein's equations without source**: in dimension at least 3, `G + Λ g = 0` holds on `V` exactly when
`Ric = (2Λ/(n − 2)) g` there. -/
theorem einsteinEquation_zero_iff (hn : 3 ≤ n) (hg : IsMetricOn g V) (Λ κ : ℝ) :
    EinsteinEquation g Λ κ (fun _ => 0) V ↔ IsEinstein g (2 * Λ / (n - 2)) V := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  constructor
  · intro h q hq k j
    have h1 : ∀ k j, ricci g k j q = ((1 / 2 : ℝ) * scalarCurvature g q - Λ) * g q k j := fun k j => by
      have := h q hq k j
      simp only [einsteinTensor, Matrix.zero_apply, mul_zero] at this
      linarith
    have hS := scalarCurvature_of_einstein hg hq h1
    rw [h1 k j]
    congr 1
    rw [eq_div_iff h2]
    linarith
  · intro h q hq k j
    have hS := scalarCurvature_of_einstein hg hq (h q hq)
    simp only [einsteinTensor, Matrix.zero_apply, mul_zero, h q hq k j, hS]
    field_simp
    ring

/-- With `Λ = 0`: Einstein's equations without source and cosmological constant are the vacuum equations. -/
theorem einsteinEquation_zero_iff_isVacuum (hn : 3 ≤ n) (hg : IsMetricOn g V) (κ : ℝ) :
    EinsteinEquation g 0 κ (fun _ => 0) V ↔ IsVacuum g V := by
  rw [einsteinEquation_zero_iff hn hg]
  simp [IsEinstein, IsVacuum]

/-- Minkowski space is a metric on all of `ℝⁿ` in the sense of these theorems, and it is `C³`. -/
theorem minkowski_isMetricOn (n : ℕ) [NeZero n] :
    IsMetricOn (Calculus.minkowski n) Set.univ ∧ ∀ q, SmoothM 3 (Calculus.minkowski n) q := by
  refine ⟨⟨fun _ _ _ _ => contDiffAt_const, fun p _ => Matrix.isSymm_diagonal _, fun p _ => ?_⟩,
    fun _ _ _ => contDiffAt_const⟩
  rw [Calculus.minkowski, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num

end Einstein

end RH.GravityLaw.Identities
