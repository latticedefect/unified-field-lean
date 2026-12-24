import Vendor.Whole.Dec24.GravityLaw.OpenaiTwo
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# In dimension 2 the Ricci tensor is the Gauss curvature times the metric

For a metric on `ℝ²` whose components are `C²` at `p`, symmetric near `p` and nondegenerate at `p`:

* `christoffel_lower`: `g_{ml} Γ^l_{ij} = ½(∂_i g_{jm} + ∂_j g_{im} − ∂_m g_{ij})`;
* `metric_compat`: `∂_i g_{mk} = g_{ml} Γ^l_{ik} + g_{kl} Γ^l_{im}`;
* `riemann_lower_antisymm`: `R_{mk01} = −R_{km01}`;
* `ricci_eq_gaussianCurvature_mul`: `R_{kj} = K g_{kj}`, `K` OpenAI's `gaussianCurvature`;
* `scalarCurvature_eq_two_mul`: `R = 2K`.

On the proof path: every theorem of the tree on the Gauss curvature of a surface becomes one on `RH.GravityLaw.ricci`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology
open OAI.SmoothLocal.Geometry (gaussianCurvature)
open scoped Matrix

/-! ## 1. Partial derivatives -/

theorem coordPartial_congr {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : Coord n → V} {p : Coord n} (e : f =ᶠ[𝓝 p] h) (i : Fin n) :
    coordPartial i f p = coordPartial i h p := by
  unfold coordPartial; rw [e.fderiv_eq]

theorem coordPartial_add {n : ℕ} {f h : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q + h q) p = coordPartial i f p + coordPartial i h p := by
  simp [coordPartial, fderiv_fun_add hf hh]

theorem coordPartial_mul {n : ℕ} {f h : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q * h q) p = coordPartial i f p * h p + f p * coordPartial i h p := by
  simp [coordPartial, fderiv_fun_mul hf hh, add_comm, mul_comm]

theorem contDiffAt_coordPartial {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord n → V} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) (i : Fin n) :
    ContDiffAt ℝ 1 (coordPartial i f) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The second partial derivatives of a `C²` function commute. -/
theorem coordPartial_comm {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord n → V} {p : Coord n} (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    coordPartial i (coordPartial j f) p = coordPartial j (coordPartial i f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : Fin n, coordPartial a (coordPartial b f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    change fderiv ℝ (fun q => fderiv ℝ f q (Pi.single b 1)) p (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

/-! ## 2. The metric and its Christoffel symbols -/

/-- The components of the metric are `C²` at `p`, the metric is symmetric near `p` and nondegenerate at `p`. -/
structure RegularAt (g : MetricField 2) (p : Coord 2) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p
  symm : ∀ᶠ q in 𝓝 p, (g q).IsSymm
  det : (g p).det ≠ 0

/-- A `C²` metric that is positive definite near `p` is regular at `p`. -/
theorem RegularAt.of_posDef {g : MetricField 2} {p : Coord 2}
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) (hsym : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hpos : ∀ᶠ q in 𝓝 p, (g q).PosDef) : RegularAt g p :=
  ⟨hs, hsym, (Matrix.PosDef.det_pos hpos.self_of_nhds).ne'⟩

theorem contDiffAt_det {g : MetricField 2} {p : Coord 2}
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) : ContDiffAt ℝ 2 (fun q => (g q).det) p := by
  simp only [Matrix.det_fin_two]
  exact ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))

theorem RegularAt.eventually {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) :
    ∀ᶠ q in 𝓝 p, RegularAt g q := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) q := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (h.smooth i j).eventually (by simp)
  have h2 := (contDiffAt_det h.smooth).continuousAt.eventually_ne h.det
  filter_upwards [h1, h.symm.eventually_nhds, h2] with q a b c
  exact ⟨a, b, c⟩

theorem inverseMetric_eq (g : MetricField 2) (q : Coord 2) (k l : Fin 2) :
    inverseMetric g q k l = ((g q).det)⁻¹ * !![g q 1 1, -g q 0 1; -g q 1 0, g q 0 0] k l := by
  unfold inverseMetric
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  rfl

theorem contDiffAt_inverseMetric {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (k l : Fin 2) :
    ContDiffAt ℝ 2 (fun q => inverseMetric g q k l) p := by
  have hd := (contDiffAt_det h.smooth).inv h.det
  simp only [inverseMetric_eq]
  refine hd.mul ?_
  fin_cases k <;> fin_cases l
  · exact h.smooth 1 1
  · exact (h.smooth 0 1).neg
  · exact (h.smooth 1 0).neg
  · exact h.smooth 0 0

theorem differentiableAt_christoffel {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (k i j : Fin 2) :
    DifferentiableAt ℝ (christoffel g k i j) p := by
  have hi := fun k l => (contDiffAt_inverseMetric h k l).differentiableAt (by norm_num)
  have hg := fun a b c => (contDiffAt_coordPartial (h.smooth b c) a).differentiableAt (by norm_num)
  unfold christoffel
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l _ => ?_) _
  exact (hi k l).mul (((hg i j l).add (hg j i l)).sub (hg l i j))

/-- The Christoffel symbols with the upper index lowered. -/
theorem christoffel_lower {g : MetricField 2} {q : Coord 2} (hdet : (g q).det ≠ 0) (m i j : Fin 2) :
    ∑ l, g q m l * christoffel g l i j q = (1 / 2 : ℝ) *
      (coordPartial i (fun q => g q j m) q + coordPartial j (fun q => g q i m) q -
        coordPartial m (fun q => g q i j) q) := by
  have H : ∀ m s, g q m 0 * inverseMetric g q 0 s + g q m 1 * inverseMetric g q 1 s =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) m s := by
    intro m s
    rw [← Matrix.mul_nonsing_inv (g q) (isUnit_iff_ne_zero.2 hdet), Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  have h0 := H m 0
  have h1 := H m 1
  simp only [christoffel, Fin.sum_univ_two]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  · simp only [Fin.isValue, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne] at h0 h1 ⊢
    linear_combination (1 / 2 : ℝ) * (coordPartial i (fun q => g q j 0) q + coordPartial j (fun q => g q i 0) q -
        coordPartial 0 (fun q => g q i j) q) * h0 + (1 / 2 : ℝ) * (coordPartial i (fun q => g q j 1) q +
        coordPartial j (fun q => g q i 1) q - coordPartial 1 (fun q => g q i j) q) * h1
  · simp only [Fin.isValue, Matrix.one_apply_eq, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne] at h0 h1 ⊢
    linear_combination (1 / 2 : ℝ) * (coordPartial i (fun q => g q j 0) q + coordPartial j (fun q => g q i 0) q -
        coordPartial 0 (fun q => g q i j) q) * h0 + (1 / 2 : ℝ) * (coordPartial i (fun q => g q j 1) q +
        coordPartial j (fun q => g q i 1) q - coordPartial 1 (fun q => g q i j) q) * h1

theorem coordPartial_symm {g : MetricField 2} {q : Coord 2} (h : RegularAt g q) (i m k : Fin 2) :
    coordPartial i (fun q => g q m k) q = coordPartial i (fun q => g q k m) q :=
  coordPartial_congr (h.symm.mono fun _ hr => hr.apply k m) i

/-- The Christoffel connection is compatible with the metric. -/
theorem metric_compat {g : MetricField 2} {q : Coord 2} (h : RegularAt g q) (i m k : Fin 2) :
    coordPartial i (fun q => g q m k) q =
      ∑ l, (g q m l * christoffel g l i k q + g q k l * christoffel g l i m q) := by
  rw [Finset.sum_add_distrib, christoffel_lower h.det, christoffel_lower h.det]
  linear_combination (1 / 2 : ℝ) * coordPartial_symm h i m k + (1 / 2 : ℝ) * coordPartial_symm h m k i -
    (1 / 2 : ℝ) * coordPartial_symm h m k i

/-! ## 3. The Riemann tensor -/

theorem second_partial_metric {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (a i m k : Fin 2) :
    coordPartial a (coordPartial i (fun q => g q m k)) p =
      ∑ l, (coordPartial a (fun q => g q m l) p * christoffel g l i k p +
          g p m l * coordPartial a (christoffel g l i k) p +
        (coordPartial a (fun q => g q k l) p * christoffel g l i m p +
          g p k l * coordPartial a (christoffel g l i m) p)) := by
  have e : coordPartial i (fun q => g q m k) =ᶠ[𝓝 p]
      fun q => ((g q m 0 * christoffel g 0 i k q + g q k 0 * christoffel g 0 i m q) +
        (g q m 1 * christoffel g 1 i k q + g q k 1 * christoffel g 1 i m q)) :=
    h.eventually.mono fun q hq => by rw [metric_compat hq, Fin.sum_univ_two]
  have dg := fun a b => (h.smooth a b).differentiableAt (by norm_num)
  have dc := differentiableAt_christoffel h
  have hm : ∀ x y b c d, DifferentiableAt ℝ (fun q => g q x y * christoffel g b c d q) p :=
    fun x y b c d => (dg x y).mul (dc b c d)
  rw [coordPartial_congr e, coordPartial_add ((hm m 0 0 i k).fun_add (hm k 0 0 i m)) ((hm m 1 1 i k).fun_add (hm k 1 1 i m)),
    coordPartial_add (hm m 0 0 i k) (hm k 0 0 i m), coordPartial_add (hm m 1 1 i k) (hm k 1 1 i m),
    coordPartial_mul (dg _ _) (dc _ _ _), coordPartial_mul (dg _ _) (dc _ _ _),
    coordPartial_mul (dg _ _) (dc _ _ _), coordPartial_mul (dg _ _) (dc _ _ _), Fin.sum_univ_two]

/-- The Riemann tensor with its upper index lowered is antisymmetric in its first two indices. -/
theorem riemann_lower_antisymm {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (m k : Fin 2) :
    ∑ l, g p m l * riemann g l k 0 1 p + ∑ l, g p k l * riemann g l m 0 1 p = 0 := by
  have h01 := second_partial_metric h 0 1 m k
  have h10 := second_partial_metric h 1 0 m k
  have hc := coordPartial_comm (h.smooth m k) 0 1
  have hs : g p 1 0 = g p 0 1 := h.symm.self_of_nhds.apply 0 1
  rw [h01, h10] at hc
  have C := metric_compat h
  simp only [Fin.sum_univ_two, C] at hc
  simp only [riemann, Fin.sum_univ_two]
  fin_cases m <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hs] at hc ⊢ <;>
    linear_combination hc

theorem riemann_swap (g : MetricField 2) (l k i j : Fin 2) (p : Coord 2) :
    riemann g l k i j p = -riemann g l k j i p := by
  simp only [riemann, Fin.sum_univ_two]; ring

/-- **In dimension 2 the Ricci tensor is the Gauss curvature times the metric.** -/
theorem ricci_eq_of_regular {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (k j : Fin 2) :
    ricci g k j p = gaussianCurvature g p * g p k j := by
  have hs : g p 1 0 = g p 0 1 := h.symm.self_of_nhds.apply 0 1
  have a00 := riemann_lower_antisymm h 0 0
  have a01 := riemann_lower_antisymm h 0 1
  have a11 := riemann_lower_antisymm h 1 1
  have z : ∀ l k i, riemann g l k i i p = 0 := fun l k i => by
    have := riemann_swap g l k i i p; linarith
  have w : ∀ l k, riemann g l k 1 0 p = -riemann g l k 0 1 p := fun l k => riemann_swap g l k 1 0 p
  have hd := h.det
  have hK : gaussianCurvature g p * (g p).det = g p 0 0 * riemann g 0 1 0 1 p + g p 0 1 * riemann g 1 1 0 1 p := by
    unfold gaussianCurvature
    rw [div_mul_cancel₀ _ hd, Fin.sum_univ_two]
    rfl
  apply mul_right_cancel₀ hd
  rw [mul_right_comm, hK]
  simp only [Matrix.det_fin_two, ricci, Fin.sum_univ_two, hs] at a00 a01 a11 ⊢
  fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, z, w, hs]
  · linear_combination (g p 0 1 / 2) * a00 - g p 0 0 * a01
  · linear_combination (g p 1 1 / 2) * a00 - g p 0 1 * a01
  · linear_combination (-(g p 0 0) / 2) * a11
  · linear_combination (-(g p 0 1) / 2) * a11

/-- **`R_{kj} = K g_{kj}`** for a `C²` metric on `ℝ²` that is symmetric and positive definite near `p`. -/
theorem ricci_eq_gaussianCurvature_mul {g : MetricField 2} {p : Coord 2}
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) (hsym : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hpos : ∀ᶠ q in 𝓝 p, (g q).PosDef) (k j : Fin 2) :
    ricci g k j p = gaussianCurvature g p * g p k j :=
  ricci_eq_of_regular (.of_posDef hs hsym hpos) k j

theorem scalarCurvature_eq_of_regular {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) :
    scalarCurvature g p = 2 * gaussianCurvature g p := by
  have hs : g p 1 0 = g p 0 1 := h.symm.self_of_nhds.apply 0 1
  have hd := h.det
  simp only [scalarCurvature, Fin.sum_univ_two, ricci_eq_of_regular h, inverseMetric_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  rw [Matrix.det_fin_two, hs]
  ring

/-- **`R = 2K`** for a `C²` metric on `ℝ²` that is symmetric and positive definite near `p`. -/
theorem scalarCurvature_eq_two_mul {g : MetricField 2} {p : Coord 2}
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) (hsym : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hpos : ∀ᶠ q in 𝓝 p, (g q).PosDef) :
    scalarCurvature g p = 2 * gaussianCurvature g p :=
  scalarCurvature_eq_of_regular (.of_posDef hs hsym hpos)

/-- The Einstein tensor of a surface vanishes. -/
theorem einsteinTensor_eq_zero {g : MetricField 2} {p : Coord 2} (h : RegularAt g p) (k j : Fin 2) :
    einsteinTensor g k j p = 0 := by
  rw [einsteinTensor, ricci_eq_of_regular h, scalarCurvature_eq_of_regular h]; ring

end RH.GravityLaw.TwoDim
