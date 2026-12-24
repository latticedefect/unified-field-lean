import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Geometry
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vacuum Bianchi I from Einstein's equations

`bianchiOne N b` is the metric `diag(−N(t)², e^(2 b₀(t)), e^(2 b₁(t)), e^(2 b₂(t)))` on `ℝ⁴`, `t = x₀`.

* `ricci_bianchiOne_zero`, `ricci_bianchiOne_succ`, `ricci_bianchiOne_of_ne`: its Ricci tensor, from the definition.
* `bianchiOne_isVacuum_iff`: the vacuum equations are the constraint `b₀'b₁' + b₁'b₂' + b₂'b₀' = 0` and the evolution
  equations `bⱼ'' + bⱼ'(∑ b' − N'/N) = 0`.
* `bianchiOne_gauge_isVacuum_iff`, `bianchiOne_gauge_free_iff`, `bianchiOne_gauge_geodesic_iff`: in the gauge
  `N = e^(∑ b)` they are `b'' = 0` on the null cone of the DeWitt form: free motion, a null geodesic of the DeWitt metric.
* `scalarCurvature_bianchiOne`, `einsteinHilbert_bianchiOne`: `√|det g| · R` is the total derivative of
  `2 e^(∑ b) (∑ b')/N` plus `(e^(∑ b)/N) dewitt(b')`.

On the proof path: it derives from the field equations the particle on the scale factors, with the DeWitt form as its kinetic
term and its constraint, that the billiard and the Wheeler–DeWitt operator of the record start from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Kasner

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.DeWittWave (dewitt dewittMetric)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The metric -/

/-- The Bianchi I metric `diag(−N(t)², e^(2 b₀(t)), e^(2 b₁(t)), e^(2 b₂(t)))`, `t = x₀`. -/
def bianchiOne (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : MetricField 4 := fun x =>
  Matrix.diagonal (Fin.cons (-(N (x 0)) ^ 2) fun i => Real.exp (2 * b i (x 0)) : Fin 4 → ℝ)

/-- The signs `(−1, 1, 1, 1)`. -/
def sgn (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- The logarithms `(log |N|, b₀, b₁, b₂)` of the metric's entries. -/
def logs (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : Fin 4 → ℝ → ℝ := Fin.cons (fun t => Real.log (N t)) b

theorem sgn_or (i : Fin 4) : sgn i = 1 ∨ sgn i = -1 := by
  unfold sgn; split_ifs <;> simp

@[simp] theorem sgn_zero : sgn 0 = -1 := if_pos rfl

@[simp] theorem sgn_succ (i : Fin 3) : sgn i.succ = 1 := if_neg (Fin.succ_ne_zero i)

@[simp] theorem logs_zero (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : logs N b 0 = fun t => Real.log (N t) := rfl

@[simp] theorem logs_succ (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (i : Fin 3) : logs N b i.succ = b i := rfl

theorem exp_two_log {a : ℝ} (ha : a ≠ 0) : Real.exp (2 * Real.log a) = a ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log_eq_abs ha, abs_mul_abs_self, sq]

theorem bianchiOne_eq {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4} (hN : N (x 0) ≠ 0) :
    bianchiOne N b x = diagTime sgn (logs N b) x := by
  unfold bianchiOne diagTime diagExp
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [exp_two_log hN]
  · simp

theorem isLorentzianAt_of_eq {n : ℕ} {g h : MetricField n} {x : Coord n} (e : g x = h x) (H : IsLorentzianAt h x) :
    IsLorentzianAt g x := by
  unfold IsLorentzianAt at *
  rw [e]
  exact H

/-- The metric is Lorentzian wherever the lapse `N` is not zero. -/
theorem bianchiOne_isLorentzianAt {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4} (hN : N (x 0) ≠ 0) :
    IsLorentzianAt (bianchiOne N b) x :=
  isLorentzianAt_of_eq (bianchiOne_eq hN) (isLorentzianAt_diagExp 0 (fun _ => rfl) x)

/-- The determinant of the metric is `−N² e^(2 ∑ b)`. -/
theorem det_bianchiOne (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x : Coord 4) :
    (bianchiOne N b x).det = -(N (x 0) * Real.exp (∑ i, b i (x 0))) ^ 2 := by
  rw [bianchiOne, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Real.exp_sum, ← Finset.mul_sum, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring

/-! ## 2. The Ricci tensor -/

theorem sum_erase_zero (F : Fin 4 → ℝ) : ∑ l ∈ Finset.univ.erase (0 : Fin 4), F l = ∑ i : Fin 3, F i.succ := by
  have h := Finset.add_sum_erase Finset.univ F (Finset.mem_univ 0)
  rw [Fin.sum_univ_succ] at h
  exact add_left_cancel h

section Ricci

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4}

theorem bianchiOne_eventuallyEq (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) :
    bianchiOne N b =ᶠ[𝓝 x] diagTime sgn (logs N b) := by
  have h : ContinuousAt (fun q : Coord 4 => N (q 0)) x :=
    ContinuousAt.comp (f := fun q : Coord 4 => q 0) hNc.continuousAt (continuous_apply 0).continuousAt
  exact (h.eventually_ne hN).mono fun q hq => bianchiOne_eq hq

theorem contDiffAt_logs (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0))
    (i : Fin 4) : ContDiffAt ℝ 2 (logs N b i) (x 0) :=
  Fin.cases (motive := fun i => ContDiffAt ℝ 2 (logs N b i) (x 0)) (hNc.log hN) (fun i => hb i) i

theorem deriv_log_lapse (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0) :
    deriv (fun t => Real.log (N t)) (x 0) = deriv N (x 0) / N (x 0) :=
  deriv.log (hNc.differentiableAt (by norm_num)) hN

/-- `R₀₀ = ∑ ((N'/N) bᵢ' − bᵢ'² − bᵢ'')`. -/
theorem ricci_bianchiOne_zero (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    ricci (bianchiOne N b) 0 0 x = ∑ i, (deriv N (x 0) / N (x 0) * deriv (b i) (x 0) - deriv (b i) (x 0) ^ 2 -
      deriv (deriv (b i)) (x 0)) := by
  rw [ricci_congr (bianchiOne_eventuallyEq hNc hN), ricci_diagTime_zero sgn_or (contDiffAt_logs hNc hN hb),
    sum_erase_zero]
  simp only [logs_zero, logs_succ, deriv_log_lapse hNc hN]

/-- `Rⱼⱼ = (e^(2 bⱼ)/N²) (bⱼ'' + bⱼ'(∑ b' − N'/N))` for a space direction `j`. -/
theorem ricci_bianchiOne_succ (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) (j : Fin 3) :
    ricci (bianchiOne N b) j.succ j.succ x = Real.exp (2 * b j (x 0)) / N (x 0) ^ 2 *
      (deriv (deriv (b j)) (x 0) +
        deriv (b j) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0))) := by
  rw [ricci_congr (bianchiOne_eventuallyEq hNc hN),
    ricci_diagTime_self sgn_or (contDiffAt_logs hNc hN hb) (Fin.succ_ne_zero j), Fin.sum_univ_succ]
  simp only [logs_zero, logs_succ, deriv_log_lapse hNc hN, sgn_zero, sgn_succ]
  rw [Real.exp_sub, exp_two_log hN]
  ring

/-- The Ricci tensor is diagonal. -/
theorem ricci_bianchiOne_of_ne (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) {k j : Fin 4} (hkj : k ≠ j) : ricci (bianchiOne N b) k j x = 0 := by
  rw [ricci_congr (bianchiOne_eventuallyEq hNc hN), ricci_diagTime_of_ne sgn_or (contDiffAt_logs hNc hN hb) hkj]

/-- **The vacuum equations at a point**: the constraint `b₀'b₁' + b₁'b₂' + b₂'b₀' = 0` and the evolution equations. -/
theorem ricci_bianchiOne_eq_zero_iff (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    (∀ k j, ricci (bianchiOne N b) k j x = 0) ↔
      deriv (b 0) (x 0) * deriv (b 1) (x 0) + deriv (b 1) (x 0) * deriv (b 2) (x 0) +
          deriv (b 2) (x 0) * deriv (b 0) (x 0) = 0 ∧
        ∀ j, deriv (deriv (b j)) (x 0) +
          deriv (b j) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0)) = 0 := by
  have key : (∀ j, deriv (deriv (b j)) (x 0) +
      deriv (b j) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0)) = 0) →
      ricci (bianchiOne N b) 0 0 x = 2 * (deriv (b 0) (x 0) * deriv (b 1) (x 0) +
        deriv (b 1) (x 0) * deriv (b 2) (x 0) + deriv (b 2) (x 0) * deriv (b 0) (x 0)) := by
    intro h
    rw [ricci_bianchiOne_zero hNc hN hb]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination -h0 - h1 - h2
  constructor
  · intro h
    have hj : ∀ j, deriv (deriv (b j)) (x 0) +
        deriv (b j) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0)) = 0 := by
      intro j
      have h1 := h j.succ j.succ
      rw [ricci_bianchiOne_succ hNc hN hb] at h1
      exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hN))
    refine ⟨?_, hj⟩
    have h0 := key hj
    rw [h 0 0] at h0
    linarith
  · rintro ⟨h0, hj⟩ k j
    by_cases hkj : k = j
    · subst hkj
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [key hj, h0, mul_zero]
      · rw [ricci_bianchiOne_succ hNc hN hb, hj i, mul_zero]
    · exact ricci_bianchiOne_of_ne hNc hN hb hkj

end Ricci

/-! ## 3. The vacuum equations on a time interval -/

/-- The points of `ℝ⁴` whose time is in `I`. -/
def slab (I : Set ℝ) : Set (Coord 4) := {x | x 0 ∈ I}

theorem forall_slab {I : Set ℝ} {P : ℝ → Prop} : (∀ x ∈ slab I, P (x 0)) ↔ ∀ t ∈ I, P t :=
  ⟨fun h t ht => h (fun _ => t) ht, fun h _ hx => h _ hx⟩

/-- **Vacuum Bianchi I.** For `N`, `bᵢ` of class `C²` on an open set of times with `N ≠ 0`, Einstein's vacuum equations are
the constraint `b₀'b₁' + b₁'b₂' + b₂'b₀' = 0` with the evolution equations `bⱼ'' + bⱼ'(∑ b' − N'/N) = 0`. -/
theorem bianchiOne_isVacuum_iff {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hNc : ContDiffOn ℝ 2 N I) (hN : ∀ t ∈ I, N t ≠ 0) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiOne N b) (slab I) ↔ ∀ t ∈ I,
      deriv (b 0) t * deriv (b 1) t + deriv (b 1) t * deriv (b 2) t + deriv (b 2) t * deriv (b 0) t = 0 ∧
        ∀ j, deriv (deriv (b j)) t + deriv (b j) t * (∑ i, deriv (b i) t - deriv N t / N t) = 0 := by
  rw [← forall_slab]
  refine forall₂_congr fun _ hx => ?_
  have hn := hI.mem_nhds hx
  exact ricci_bianchiOne_eq_zero_iff (hNc.contDiffAt hn) (hN _ hx) fun i => (hb i).contDiffAt hn

/-- The constraint is the vanishing of the DeWitt form. -/
theorem dewitt_eq_zero_iff (v : Fin 3 → ℝ) : dewitt v = 0 ↔ v 0 * v 1 + v 1 * v 2 + v 2 * v 0 = 0 := by
  rw [RH.GravityLaw.DeWittWave.dewitt_eq]
  constructor <;> intro h <;> linarith

/-- **In the gauge `N = e^(∑ b)` the evolution equations are `b'' = 0`**, and the constraint says that `b'` is on the null
cone of the DeWitt form. -/
theorem bianchiOne_gauge_isVacuum_iff {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiOne (fun t => Real.exp (∑ i, b i t)) b) (slab I) ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) = 0 ∧ ∀ j, deriv (deriv (b j)) t = 0 := by
  have hS : ContDiffOn ℝ 2 (fun t => ∑ i, b i t) I := ContDiffOn.sum fun i _ => hb i
  rw [bianchiOne_isVacuum_iff hI hS.exp (fun _ _ => Real.exp_ne_zero _) hb]
  refine forall₂_congr fun t ht => ?_
  have hd : ∀ i, DifferentiableAt ℝ (b i) t := fun i =>
    ((hb i).contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
  have h1 : deriv (fun t => Real.exp (∑ i, b i t)) t / Real.exp (∑ i, b i t) = ∑ i, deriv (b i) t := by
    have h2 : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) t) t :=
      HasDerivAt.fun_sum fun i _ => (hd i).hasDerivAt
    rw [h2.exp.deriv]
    field_simp
  rw [h1, dewitt_eq_zero_iff]
  simp

/-- **Vacuum Bianchi I is free motion on the null cone.** On an interval of times, in the gauge `N = e^(∑ b)`, the vacuum
solutions are exactly the straight lines `b(t) = c + t v` with `dewitt v = 0`. -/
theorem bianchiOne_gauge_free_iff {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (bianchiOne (fun t => Real.exp (∑ i, b i t)) b) (slab I) ↔
      ∃ c v : Fin 3 → ℝ, dewitt v = 0 ∧ ∀ t ∈ I, ∀ i, b i t = c i + t * v i := by
  rw [bianchiOne_gauge_isVacuum_iff hI hb]
  constructor
  · intro h
    have hd : ∀ i, DifferentiableOn ℝ (b i) I := fun i => (hb i).differentiableOn (by norm_num)
    have hdd : ∀ i, DifferentiableOn ℝ (deriv (b i)) I := fun i =>
      ((hb i).deriv_of_isOpen (m := 1) hI (by norm_num)).differentiableOn (by norm_num)
    have h1 : ∀ i, ∃ v, ∀ t ∈ I, deriv (b i) t = v := fun i =>
      hI.exists_is_const_of_deriv_eq_zero hI' (hdd i) fun t ht => (h t ht).2 i
    choose v hv using h1
    have h2 : ∀ i, ∃ c, ∀ t ∈ I, b i t - t * v i = c := fun i =>
      hI.exists_is_const_of_deriv_eq_zero hI' ((hd i).sub (differentiableOn_id.mul_const _)) fun t ht => by
        have e : HasDerivAt (fun s => b i s - s * v i) (deriv (b i) t - 1 * v i) t :=
          ((hd i).differentiableAt (hI.mem_nhds ht)).hasDerivAt.sub ((hasDerivAt_id t).mul_const _)
        have e' := e.deriv
        rw [hv i t ht, one_mul, sub_self] at e'
        exact e'
    choose c hc using h2
    rcases I.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨0, 0, by simp [dewitt], by simp⟩
    · refine ⟨c, v, ?_, fun s hs i => by linarith [hc i s hs]⟩
      have := (h t ht).1
      simpa only [hv _ t ht] using this
  · rintro ⟨c, v, h0, hbt⟩ t ht
    have h1 : ∀ i, ∀ s ∈ I, deriv (b i) s = v i := by
      intro i s hs
      have e : b i =ᶠ[𝓝 s] fun r => c i + r * v i := eventually_of_mem (hI.mem_nhds hs) fun r hr => hbt r hr i
      rw [e.deriv_eq]
      simp
    refine ⟨by simpa only [h1 _ t ht] using h0, fun j => ?_⟩
    have e : deriv (b j) =ᶠ[𝓝 t] fun _ => v j := eventually_of_mem (hI.mem_nhds ht) (h1 j)
    rw [e.deriv_eq, deriv_const]

/-- **For all times, the vacuum solutions in this gauge are the null geodesics of the DeWitt metric.** -/
theorem bianchiOne_gauge_geodesic_iff {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) :
    IsVacuum (bianchiOne (fun t => Real.exp (∑ i, b i t)) b) Set.univ ↔
      IsGeodesic dewittMetric (fun t i => b i t) ∧
        ∀ t, quad dewittMetric (fun i => b i t) (fun i => deriv (b i) t) = 0 := by
  have hu : slab Set.univ = Set.univ := by ext; simp [slab]
  have hc : ∀ k i j p, christoffel dewittMetric k i j p = 0 := fun k i j p => christoffel_const _ k i j p
  rw [← hu, bianchiOne_gauge_isVacuum_iff isOpen_univ fun i => (hb i).contDiffOn]
  simp only [IsGeodesic, hc, zero_mul, Finset.sum_const_zero, add_zero, RH.GravityLaw.DeWittWave.quad_dewitt,
    Set.mem_univ, true_implies, forall_and]
  exact and_comm

/-! ## 4. The Einstein–Hilbert density -/

theorem differentiableAt_deriv {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) t := hf.fderiv_right (by norm_num)
  have h1 := (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
  exact h1

section Density

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4}

/-- The scalar curvature: `R = N⁻² (2 ∑ b'' − 2 (N'/N) ∑ b' + ∑ b'² + (∑ b')²)`. -/
theorem scalarCurvature_bianchiOne (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    scalarCurvature (bianchiOne N b) x = (2 * ∑ i, deriv (deriv (b i)) (x 0) -
      2 * (deriv N (x 0) / N (x 0)) * ∑ i, deriv (b i) (x 0) + ∑ i, deriv (b i) (x 0) ^ 2 +
        (∑ i, deriv (b i) (x 0)) ^ 2) / N (x 0) ^ 2 := by
  have hi : ∀ i j, inverseMetric (bianchiOne N b) x i j =
      if i = j then sgn i * Real.exp (-(2 * logs N b i (x 0))) else 0 := by
    intro i j
    have h := inverseMetric_diagExp (e := sgn) (f := fun i q => logs N b i (q 0)) (p := x) sgn_or i j
    rw [← h, inverseMetric, inverseMetric, bianchiOne_eq hN, diagTime]
  simp only [scalarCurvature, hi, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fin.sum_univ_succ, ricci_bianchiOne_zero hNc hN hb]
  simp only [ricci_bianchiOne_succ hNc hN hb, logs_zero, logs_succ, sgn_zero, sgn_succ]
  rw [Real.exp_neg, exp_two_log hN]
  have he : ∀ i, 1 * Real.exp (-(2 * b i (x 0))) * (Real.exp (2 * b i (x 0)) / N (x 0) ^ 2 *
      (deriv (deriv (b i)) (x 0) + deriv (b i) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0)))) =
      (deriv (deriv (b i)) (x 0) + deriv (b i) (x 0) * (∑ i, deriv (b i) (x 0) - deriv N (x 0) / N (x 0))) /
        N (x 0) ^ 2 := by
    intro i
    rw [Real.exp_neg]
    field_simp
  simp only [he]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- `√|det g| = |N| e^(∑ b)`. -/
theorem sqrt_det_bianchiOne (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (x : Coord 4) :
    √|(bianchiOne N b x).det| = |N (x 0)| * Real.exp (∑ i, b i (x 0)) := by
  rw [det_bianchiOne, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, Real.abs_exp]

/-- **The Einstein–Hilbert density of Bianchi I**, for a lapse of either sign: `√|det g| R` is the derivative of
`2 e^(∑ b) (∑ b')/|N|` plus `(e^(∑ b)/|N|) dewitt(b')`. -/
theorem einsteinHilbert_bianchiOne_abs (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : N (x 0) ≠ 0)
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    √|(bianchiOne N b x).det| * scalarCurvature (bianchiOne N b) x =
      deriv (fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / |N t|) (x 0) +
        Real.exp (∑ i, b i (x 0)) / |N (x 0)| * dewitt fun i => deriv (b i) (x 0) := by
  have hS : HasDerivAt (fun t => ∑ i, b i t) (∑ i, deriv (b i) (x 0)) (x 0) :=
    HasDerivAt.fun_sum fun i _ => ((hb i).differentiableAt (by norm_num)).hasDerivAt
  have hS' : HasDerivAt (fun t => ∑ i, deriv (b i) t) (∑ i, deriv (deriv (b i)) (x 0)) (x 0) :=
    HasDerivAt.fun_sum fun i _ => (differentiableAt_deriv (hb i)).hasDerivAt
  have hL : HasDerivAt (fun t => Real.log (N t)) (deriv N (x 0) / N (x 0)) (x 0) :=
    (hNc.differentiableAt (by norm_num)).hasDerivAt.log hN
  have hev : (fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / |N t|) =ᶠ[𝓝 (x 0)]
      fun t => 2 * Real.exp (∑ i, b i t - Real.log (N t)) * ∑ i, deriv (b i) t :=
    (hNc.continuousAt.eventually_ne hN).mono fun t ht => by
      beta_reduce
      rw [Real.exp_sub, Real.exp_log_eq_abs ht]
      ring
  rw [hev.deriv_eq, (((hS.fun_sub hL).exp.const_mul 2).fun_mul hS').deriv, sqrt_det_bianchiOne,
    scalarCurvature_bianchiOne hNc hN hb]
  rw [Real.exp_sub, Real.exp_log_eq_abs hN, ← sq_abs (N (x 0)), dewitt]
  have ha : |N (x 0)| ≠ 0 := abs_ne_zero.2 hN
  generalize |N (x 0)| = a at ha ⊢
  generalize deriv N (x 0) / N (x 0) = n
  field_simp
  ring

/-- **The Einstein–Hilbert density of Bianchi I**, for `N > 0`: `√|det g| R` is the total derivative
`d/dt (2 e^(∑ b) (∑ b')/N)` plus `1 · (e^(∑ b)/N) dewitt(b')`. The DeWitt form is the kinetic term of gravity on the scale
factors. -/
theorem einsteinHilbert_bianchiOne (hNc : ContDiffAt ℝ 2 N (x 0)) (hN : 0 < N (x 0))
    (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    √|(bianchiOne N b x).det| * scalarCurvature (bianchiOne N b) x =
      deriv (fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / N t) (x 0) +
        Real.exp (∑ i, b i (x 0)) / N (x 0) * dewitt fun i => deriv (b i) (x 0) := by
  have hev : (fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / N t) =ᶠ[𝓝 (x 0)]
      fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / |N t| :=
    (hNc.continuousAt.eventually (lt_mem_nhds hN)).mono fun t ht => by
      beta_reduce
      rw [abs_of_pos ht]
  rw [einsteinHilbert_bianchiOne_abs hNc hN.ne' hb, hev.deriv_eq, abs_of_pos hN]

end Density

end RH.GravityLaw.Kasner
