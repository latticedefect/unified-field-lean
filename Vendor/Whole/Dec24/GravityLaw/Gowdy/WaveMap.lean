import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci
import Vendor.Whole.Dec24.GravityLaw.TwoDim.HalfPlane

/-!
# The Gowdy field equations are the wave-map equation into the half-plane

* `tension h g u`: the wave operator of a map `u` from the metric `h` to the metric `g`,
  `h^{ij}(∂_i∂_j u^a − Γ^k_{ij} ∂_k u^a + Γ^a_{bc}(u) ∂_i u^b ∂_j u^c)`; `IsWaveMap` is its vanishing.
* `isWaveMap_gowdyTarget_iff`: the two field equations say that `(τ, θ, χ) ↦ (P, Q)(τ, θ)` is a wave map from
  `−e^(−2τ) dτ² + dθ² + e^(−2τ) dχ²` to `dP² + e^(2P) dQ²`.
* `isWaveMap_halfPlane_iff`: equivalently `(Q, e^(−P))` is a wave map into `(dx² + dy²)/y²` on `{y > 0}`.

On the proof path: every point of the circle carries a point of the half-plane of the billiard table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.TwoDim (gowdyTarget gowdyMap halfPlane upperHalf)
open scoped BigOperators Topology Matrix
open Filter

/-- The tension of a map `u` between the metrics `h` and `g`:
`h^{ij}(∂_i∂_j u^a − Γ^k_{ij} ∂_k u^a + Γ^a_{bc}(u) ∂_i u^b ∂_j u^c)`. -/
def tension {m n : ℕ} (h : MetricField m) (g : MetricField n) (u : Coord m → Coord n) (a : Fin n) (p : Coord m) : ℝ :=
  waveOp h (fun q => u q a) p + ∑ i, ∑ j, inverseMetric h p i j *
    ∑ b, ∑ c, christoffel g a b c (u p) * coordPartial i (fun q => u q b) p * coordPartial j (fun q => u q c) p

/-- `u` is a wave map from `h` to `g` on `U`. -/
def IsWaveMap {m n : ℕ} (h : MetricField m) (g : MetricField n) (u : Coord m → Coord n) (U : Set (Coord m)) : Prop :=
  ∀ p ∈ U, ∀ a, tension h g u a p = 0

/-! ## 1. The source metric -/

/-- The metric `−e^(−2τ) dτ² + dθ² + e^(−2τ) dχ²` on `(τ, θ, χ)`. -/
def source : MetricField 3 :=
  fun p => Matrix.diagonal ![-Real.exp (-2 * p 0), 1, Real.exp (-2 * p 0)]

theorem inverse_source (p : Coord 3) (i j : Fin 3) :
    inverseMetric source p i j = if i = j then (![-Real.exp (2 * p 0), 1, Real.exp (2 * p 0)] : Fin 3 → ℝ) i else 0 := by
  have hne : ∀ i : Fin 3, (![-Real.exp (-2 * p 0), 1, Real.exp (-2 * p 0)] : Fin 3 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [Real.exp_ne_zero]
  have h := inverseMetric_diagonal_apply (d := fun q : Coord 3 => ![-Real.exp (-2 * q 0), 1, Real.exp (-2 * q 0)])
    (p := p) hne i j
  refine h.trans ?_
  fin_cases i <;> fin_cases j <;> simp [← Real.exp_neg, inv_neg]

theorem coordPartial_source (l i j : Fin 3) (p : Coord 3) :
    coordPartial l (fun q => source q i j) p =
      if i = j ∧ l = 0 then (![2 * Real.exp (-2 * p 0), 0, -2 * Real.exp (-2 * p 0)] : Fin 3 → ℝ) i else 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * p 0)) (p 0) := by
    simpa [mul_comm] using ((hasDerivAt_id' (p 0)).const_mul (-2)).exp
  have k1 := coordPartial_coord_fun (fun t : ℝ => Real.exp (-2 * t)) l 0 p
  have k2 := coordPartial_coord_fun (fun t : ℝ => -Real.exp (-2 * t)) l 0 p
  rw [he.deriv] at k1
  rw [he.fun_neg.deriv] at k2
  simp only [neg_mul, neg_neg] at k1 k2
  have k0 : ∀ c : ℝ, coordPartial l (fun _ : Coord 3 => c) p = 0 := fun c => coordPartial_const l c p
  fin_cases i <;> fin_cases j <;> simp [source, k0] <;> first
    | rw [k2]
    | rw [k1]

/-- The trace `h^{ij} Γ^k_{ij}` of the source metric vanishes. -/
theorem source_trace (k : Fin 3) (p : Coord 3) :
    ∑ i, ∑ j, inverseMetric source p i j * christoffel source k i j p = 0 := by
  simp only [christoffel, inverse_source, coordPartial_source]
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- The projection `(τ, θ, χ) ↦ (τ, θ)`. -/
def base3 (p : Coord 3) : Coord 2 := ![p 0, p 1]

theorem coordPartial_base3 {F : Coord 2 → ℝ} {p : Coord 3} (hF : DifferentiableAt ℝ F (base3 p)) (l : Fin 3) :
    coordPartial l (fun q => F (base3 q)) p =
      (![coordPartial 0 F (base3 p), coordPartial 1 F (base3 p), 0] : Fin 3 → ℝ) l := by
  let L : Coord 3 →L[ℝ] Coord 2 :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1]
  have hL : (base3 : Coord 3 → Coord 2) = L := by
    funext q; ext i; fin_cases i <;> rfl
  have hb : HasFDerivAt base3 L p := by rw [hL]; exact L.hasFDerivAt
  have h := hF.hasFDerivAt.comp p hb
  have e : coordPartial l (fun q => F (base3 q)) p = fderiv ℝ F (base3 p) (L (Pi.single l 1)) :=
    congrArg (fun M : Coord 3 →L[ℝ] ℝ => M (Pi.single l 1)) h.fderiv
  rw [e]
  have k0 : L (Pi.single 0 1) = Pi.single 0 1 := by ext i; fin_cases i <;> simp [L]
  have k1 : L (Pi.single 1 1) = Pi.single 1 1 := by ext i; fin_cases i <;> simp [L]
  have k2 : L (Pi.single 2 1) = 0 := by ext i; fin_cases i <;> simp [L]
  fin_cases l
  · exact congrArg _ k0
  · exact congrArg _ k1
  · exact (congrArg _ k2).trans (map_zero _)

theorem continuous_base3 : Continuous base3 :=
  continuous_pi fun i => by fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1]

theorem coordPartial_base3_two {F : Coord 2 → ℝ} {p : Coord 3} (hF : ContDiffAt ℝ 2 F (base3 p)) (l : Fin 3) :
    coordPartial l (coordPartial l fun q => F (base3 q)) p =
      (![coordPartial 0 (coordPartial 0 F) (base3 p), coordPartial 1 (coordPartial 1 F) (base3 p), 0] : Fin 3 → ℝ) l := by
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F (base3 q) :=
    continuous_base3.continuousAt.eventually (eventually_differentiableAt hF)
  rw [coordPartial_congr (hev.mono fun q hq => coordPartial_base3 hq l) l]
  fin_cases l
  · exact coordPartial_base3 (F := coordPartial 0 F) (differentiableAt_coordPartial hF 0) 0
  · exact coordPartial_base3 (F := coordPartial 1 F) (differentiableAt_coordPartial hF 1) 1
  · exact coordPartial_const _ _ _

/-- **The wave operator of the source metric on functions of `(τ, θ)`** is `−e^(2τ)(∂_τ² − e^(−2τ) ∂_θ²)`. -/
theorem waveOp_source {F : Coord 2 → ℝ} {p : Coord 3} (hF : ContDiffAt ℝ 2 F (base3 p)) :
    waveOp source (fun q => F (base3 q)) p =
      -Real.exp (2 * p 0) * coordPartial 0 (coordPartial 0 F) (base3 p) + coordPartial 1 (coordPartial 1 F) (base3 p) := by
  have h1 : waveOp source (fun q => F (base3 q)) p =
      ∑ i, ∑ j, inverseMetric source p i j * coordPartial i (coordPartial j fun q => F (base3 q)) p -
        ∑ k, (∑ i, ∑ j, inverseMetric source p i j * christoffel source k i j p) *
          coordPartial k (fun q => F (base3 q)) p := by
    simp only [waveOp, Fin.sum_univ_three]; ring
  rw [h1]
  simp only [source_trace, zero_mul, Finset.sum_const_zero, sub_zero]
  simp only [inverse_source, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    coordPartial_base3_two hF, Fin.sum_univ_three]
  simp

/-! ## 2. The target -/

theorem coordPartial_gowdyTarget (l i j : Fin 2) (p : Coord 2) :
    coordPartial l (fun q => gowdyTarget q i j) p =
      if i = 1 ∧ j = 1 ∧ l = 0 then 2 * Real.exp (2 * p 0) else 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * p 0)) (p 0) := by
    simpa [mul_comm] using ((hasDerivAt_id' (p 0)).const_mul 2).exp
  have k1 := coordPartial_coord_fun (fun t : ℝ => Real.exp (2 * t)) l 0 p
  rw [he.deriv] at k1
  have k0 : ∀ c : ℝ, coordPartial l (fun _ : Coord 2 => c) p = 0 := fun c => coordPartial_const l c p
  fin_cases i <;> fin_cases j <;> simp [gowdyTarget, k0]
  rw [k1]

/-- **The Christoffel symbols of `dP² + e^(2P) dQ²`**: `Γ^P_{QQ} = −e^(2P)`, `Γ^Q_{PQ} = Γ^Q_{QP} = 1`, the others zero. -/
theorem christoffel_gowdyTarget (a b c : Fin 2) (p : Coord 2) :
    christoffel gowdyTarget a b c p =
      if a = 0 then (if b = 1 ∧ c = 1 then -Real.exp (2 * p 0) else 0) else (if b = c then 0 else 1) := by
  have hne : ∀ i : Fin 2, (![1, Real.exp (2 * p 0)] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [Real.exp_ne_zero]
  have hinv : ∀ i j, inverseMetric gowdyTarget p i j = if i = j then ((![1, Real.exp (2 * p 0)] : Fin 2 → ℝ) i)⁻¹ else 0 :=
    fun i j => inverseMetric_diagonal_apply (d := fun q : Coord 2 => ![1, Real.exp (2 * q 0)]) (p := p) hne i j
  have hE := Real.exp_ne_zero (2 * p 0)
  simp only [christoffel, hinv, coordPartial_gowdyTarget]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> field_simp

/-! ## 3. The two forms of the equation -/

section Maps

variable {P Q : Coord 2 → ℝ}

/-- `(τ, θ, χ) ↦ (P, Q)(τ, θ)`. -/
def pqMap (P Q : Coord 2 → ℝ) (p : Coord 3) : Coord 2 := ![P (base3 p), Q (base3 p)]

theorem exp_cancel (x : ℝ) : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by rw [← Real.exp_add]; simp

/-- The tension of `(P, Q)` is `−e^(2τ)` times the left sides of the field equations. -/
theorem tension_pqMap {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) :
    tension source gowdyTarget (pqMap P Q) 0 p = -Real.exp (2 * p 0) * waveP P Q (base3 p) ∧
      tension source gowdyTarget (pqMap P Q) 1 p = -Real.exp (2 * p 0) * waveQ P Q (base3 p) := by
  have e := exp_cancel (p 0)
  have c0 : ∀ l, coordPartial l (fun q => pqMap P Q q 0) p =
      (![coordPartial 0 P (base3 p), coordPartial 1 P (base3 p), 0] : Fin 3 → ℝ) l :=
    fun l => coordPartial_base3 (hP.differentiableAt (by norm_num)) l
  have c1 : ∀ l, coordPartial l (fun q => pqMap P Q q 1) p =
      (![coordPartial 0 Q (base3 p), coordPartial 1 Q (base3 p), 0] : Fin 3 → ℝ) l :=
    fun l => coordPartial_base3 (hQ.differentiableAt (by norm_num)) l
  have w0 : waveOp source (fun q => pqMap P Q q 0) p = _ := waveOp_source hP
  have w1 : waveOp source (fun q => pqMap P Q q 1) p = _ := waveOp_source hQ
  have hb : base3 p 0 = p 0 := rfl
  have hv : pqMap P Q p 0 = P (base3 p) := rfl
  constructor
  · unfold tension
    rw [w0]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, c0, c1, christoffel_gowdyTarget, inverse_source, waveP, hb, hv]
    simp
    linear_combination (-coordPartial 1 (coordPartial 1 P) (base3 p) +
      Real.exp (2 * P (base3 p)) * coordPartial 1 Q (base3 p) ^ 2) * e
  · unfold tension
    rw [w1]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, c0, c1, christoffel_gowdyTarget, inverse_source, waveQ, hb]
    simp
    linear_combination (-coordPartial 1 (coordPartial 1 Q) (base3 p) -
      2 * (coordPartial 1 P (base3 p) * coordPartial 1 Q (base3 p))) * e

/-- **The two field equations are the wave-map equation into `dP² + e^(2P) dQ²`.** -/
theorem isWaveMap_gowdyTarget_iff {V : Set (Coord 2)} (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) :
    IsWaveMap source gowdyTarget (pqMap P Q) (base3 ⁻¹' V) ↔ FieldEquations P Q V := by
  constructor
  · intro h r hr
    have hb : base3 ![r 0, r 1, 0] = r := by ext i; fin_cases i <;> rfl
    have ht := tension_pqMap (P := P) (Q := Q) (p := ![r 0, r 1, 0]) (by rw [hb]; exact hP r hr) (by rw [hb]; exact hQ r hr)
    have hm : (![r 0, r 1, 0] : Coord 3) ∈ base3 ⁻¹' V := by show base3 _ ∈ V; rw [hb]; exact hr
    rw [h _ hm, h _ hm, hb] at ht
    have hE := Real.exp_ne_zero (2 * (![r 0, r 1, 0] : Coord 3) 0)
    exact ⟨(mul_eq_zero.1 ht.1.symm).resolve_left (neg_ne_zero.2 hE),
      (mul_eq_zero.1 ht.2.symm).resolve_left (neg_ne_zero.2 hE)⟩
  · intro h p hp
    have ht := tension_pqMap (hP _ hp) (hQ _ hp)
    rw [(h _ hp).1, (h _ hp).2, mul_zero] at ht
    exact Fin.forall_fin_two.2 ht

/-- The map into the half-plane: `(τ, θ, χ) ↦ (Q, e^(−P))`. -/
def hpMap (P Q : Coord 2 → ℝ) (p : Coord 3) : Coord 2 := gowdyMap (pqMap P Q p)

theorem hpMap_mem (P Q : Coord 2 → ℝ) (p : Coord 3) : hpMap P Q p ∈ upperHalf := Real.exp_pos _

/-- The first two derivatives of `e^(−P)`. -/
theorem partials_height {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (i : Fin 2) :
    coordPartial i (fun r => Real.exp (-P r)) r = -(Real.exp (-P r) * coordPartial i P r) ∧
      coordPartial i (coordPartial i fun r => Real.exp (-P r)) r =
        Real.exp (-P r) * (coordPartial i P r ^ 2 - coordPartial i (coordPartial i P) r) := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have dY : ∀ᶠ q in 𝓝 r, coordPartial i (fun r => Real.exp (-P r)) q = Real.exp (-P q) * -coordPartial i P q :=
    (eventually_differentiableAt hP).mono fun q hq => by rw [coordPartial_exp hq.fun_neg, coordPartial_neg]
  refine ⟨by rw [dY.self_of_nhds]; ring, ?_⟩
  rw [coordPartial_congr dY i, coordPartial_mul dP.fun_neg.exp (differentiableAt_coordPartial hP i).fun_neg,
    coordPartial_exp dP.fun_neg, coordPartial_neg, coordPartial_neg]
  ring

theorem partial_hpMap {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) (l : Fin 3) :
    coordPartial l (fun q => hpMap P Q q 0) p =
        (![coordPartial 0 Q (base3 p), coordPartial 1 Q (base3 p), 0] : Fin 3 → ℝ) l ∧
      coordPartial l (fun q => hpMap P Q q 1) p =
        (![-(Real.exp (-P (base3 p)) * coordPartial 0 P (base3 p)),
          -(Real.exp (-P (base3 p)) * coordPartial 1 P (base3 p)), 0] : Fin 3 → ℝ) l := by
  have hY : ContDiffAt ℝ 2 (fun r => Real.exp (-P r)) (base3 p) := hP.neg.exp
  refine ⟨coordPartial_base3 (hQ.differentiableAt (by norm_num)) l, ?_⟩
  have h : coordPartial l (fun q => Real.exp (-P (base3 q))) p = _ :=
    coordPartial_base3 (F := fun r => Real.exp (-P r)) (hY.differentiableAt (by norm_num)) l
  rw [(partials_height hP 0).1, (partials_height hP 1).1] at h
  exact h

theorem waveOp_hpMap {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) :
    waveOp source (fun q => hpMap P Q q 0) p = -Real.exp (2 * p 0) * coordPartial 0 (coordPartial 0 Q) (base3 p) +
        coordPartial 1 (coordPartial 1 Q) (base3 p) ∧
      waveOp source (fun q => hpMap P Q q 1) p =
        -Real.exp (2 * p 0) * (Real.exp (-P (base3 p)) *
          (coordPartial 0 P (base3 p) ^ 2 - coordPartial 0 (coordPartial 0 P) (base3 p))) +
        Real.exp (-P (base3 p)) * (coordPartial 1 P (base3 p) ^ 2 - coordPartial 1 (coordPartial 1 P) (base3 p)) := by
  have hY : ContDiffAt ℝ 2 (fun r => Real.exp (-P r)) (base3 p) := hP.neg.exp
  refine ⟨waveOp_source hQ, ?_⟩
  have h : waveOp source (fun q => Real.exp (-P (base3 q))) p = _ :=
    waveOp_source (F := fun r => Real.exp (-P r)) hY
  rw [(partials_height hP 0).2, (partials_height hP 1).2] at h
  exact h

/-- The Christoffel symbols of the half-plane at the image point, `y = e^(−P)`. -/
theorem christoffel_at_hpMap (p : Coord 3) (k i j : Fin 2) :
    christoffel (halfPlane 1) k i j (hpMap P Q p) = -(Real.exp (-P (base3 p)))⁻¹ *
      ((if j = k ∧ i = 1 then 1 else 0) + (if i = k ∧ j = 1 then 1 else 0) - (if i = j ∧ k = 1 then 1 else 0)) :=
  TwoDim.christoffel_halfPlane one_ne_zero (hpMap_mem P Q p).ne' k i j

/-- The contraction of the source's inverse metric with a tensor that vanishes in the `χ` direction. -/
theorem sum_source (p : Coord 3) (f : Fin 3 → Fin 3 → ℝ) (h2 : f 2 2 = 0) :
    ∑ i, ∑ j, inverseMetric source p i j * f i j = -Real.exp (2 * p 0) * f 0 0 + f 1 1 := by
  simp only [inverse_source, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_three]
  simp [h2]

theorem tension_hpMap_zero {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) :
    tension source (halfPlane 1) (hpMap P Q) 0 p = -Real.exp (2 * p 0) * waveQ P Q (base3 p) := by
  have e := exp_cancel (p 0)
  have hb : base3 p 0 = p 0 := rfl
  have hy0 := Real.exp_ne_zero (-P (base3 p))
  have c0 := fun l => (partial_hpMap hP hQ l).1
  have c1 := fun l => (partial_hpMap hP hQ l).2
  rw [tension, (waveOp_hpMap hP hQ).1, sum_source _ _ (by simp [Fin.sum_univ_two, c0, c1])]
  simp only [Fin.sum_univ_two, c0, c1, christoffel_at_hpMap, waveQ, hb, neg_mul (2 : ℝ)]
  generalize Real.exp (-P (base3 p)) = y at hy0 ⊢
  generalize Real.exp (2 * p 0) = X at e ⊢
  generalize Real.exp (-(2 * p 0)) = X' at e ⊢
  simp
  field_simp
  linear_combination (-coordPartial 1 (coordPartial 1 Q) (base3 p) -
    2 * (coordPartial 1 P (base3 p) * coordPartial 1 Q (base3 p))) * e

theorem tension_hpMap_one {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) :
    tension source (halfPlane 1) (hpMap P Q) 1 p =
      Real.exp (2 * p 0) * Real.exp (-P (base3 p)) * waveP P Q (base3 p) := by
  have e := exp_cancel (p 0)
  have hb : base3 p 0 = p 0 := rfl
  have hy0 := Real.exp_ne_zero (-P (base3 p))
  have hy : Real.exp (2 * P (base3 p)) = (Real.exp (-P (base3 p)) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have c0 := fun l => (partial_hpMap hP hQ l).1
  have c1 := fun l => (partial_hpMap hP hQ l).2
  rw [tension, (waveOp_hpMap hP hQ).2, sum_source _ _ (by simp [Fin.sum_univ_two, c0, c1])]
  simp only [Fin.sum_univ_two, c0, c1, christoffel_at_hpMap, waveP, hb, neg_mul (2 : ℝ), hy]
  generalize Real.exp (-P (base3 p)) = y at hy0 ⊢
  generalize Real.exp (2 * p 0) = X at e ⊢
  generalize Real.exp (-(2 * p 0)) = X' at e ⊢
  simp
  field_simp
  linear_combination (y ^ 2 * coordPartial 1 (coordPartial 1 P) (base3 p) - coordPartial 1 Q (base3 p) ^ 2) * e

/-- The tension of `(Q, e^(−P))` in the half-plane. -/
theorem tension_hpMap {p : Coord 3} (hP : ContDiffAt ℝ 2 P (base3 p)) (hQ : ContDiffAt ℝ 2 Q (base3 p)) :
    tension source (halfPlane 1) (hpMap P Q) 0 p = -Real.exp (2 * p 0) * waveQ P Q (base3 p) ∧
      tension source (halfPlane 1) (hpMap P Q) 1 p =
        Real.exp (2 * p 0) * Real.exp (-P (base3 p)) * waveP P Q (base3 p) :=
  ⟨tension_hpMap_zero hP hQ, tension_hpMap_one hP hQ⟩

/-- **The two field equations are the wave-map equation into the half-plane** `(dx² + dy²)/y²`, for the map
`(Q, e^(−P))`: each point `θ` of the circle carries a point of the half-plane. -/
theorem isWaveMap_halfPlane_iff {V : Set (Coord 2)} (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) :
    IsWaveMap source (halfPlane 1) (hpMap P Q) (base3 ⁻¹' V) ↔ FieldEquations P Q V := by
  constructor
  · intro h r hr
    have hb : base3 ![r 0, r 1, 0] = r := by ext i; fin_cases i <;> rfl
    have ht := tension_hpMap (P := P) (Q := Q) (p := ![r 0, r 1, 0]) (by rw [hb]; exact hP r hr) (by rw [hb]; exact hQ r hr)
    have hm : (![r 0, r 1, 0] : Coord 3) ∈ base3 ⁻¹' V := by show base3 _ ∈ V; rw [hb]; exact hr
    rw [h _ hm, h _ hm, hb] at ht
    have hE := Real.exp_ne_zero (2 * (![r 0, r 1, 0] : Coord 3) 0)
    exact ⟨(mul_eq_zero.1 ht.2.symm).resolve_left (mul_ne_zero hE (Real.exp_ne_zero _)),
      (mul_eq_zero.1 ht.1.symm).resolve_left (neg_ne_zero.2 hE)⟩
  · intro h p hp
    have ht := tension_hpMap (hP _ hp) (hQ _ hp)
    rw [(h _ hp).1, (h _ hp).2, mul_zero, mul_zero] at ht
    exact Fin.forall_fin_two.2 ht

end Maps

end RH.GravityLaw.Gowdy
