import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.Covariance.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Instances.Matrix

/-!
# The first variation of the Ricci tensor about a constant metric

For a constant symmetric invertible matrix `E` and a symmetric field `h`, the metric `E + ε h` has Christoffel symbols
`ε C_ε` and Ricci tensor `ε F(ε)`, exactly in `ε`; the derivative at `ε = 0` is the second-order linear operator
`linRicci E h`. At the Minkowski metric it is
`½ (∂_a ∂_k h^a_j + ∂_a ∂_j h^a_k − □ h_{kj} − ∂_k ∂_j tr h)`.

On the proof path: this turns the vacuum equations into the wave equation of the weak field, whose plane waves carry the
two polarisations, and into Poisson's equation for a static potential.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Filter Calculus

variable {n : ℕ}

/-- The metric `E + ε h` with `E` constant. -/
def perturb (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (ε : ℝ) : MetricField n :=
  fun q => E + ε • h q

/-- `∂_i h_{jl} + ∂_j h_{il} − ∂_l h_{ij}`. -/
def lowered (h : MetricField n) (l i j : Fin n) (q : Coord n) : ℝ :=
  coordPartial i (fun q => h q j l) q + coordPartial j (fun q => h q i l) q - coordPartial l (fun q => h q i j) q

/-- The first-order Christoffel symbol `½ E^{kl}(∂_i h_{jl} + ∂_j h_{il} − ∂_l h_{ij})`. -/
def linChristoffel (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (k i j : Fin n) (q : Coord n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, E⁻¹ k l * lowered h l i j q

/-- The first-order Ricci tensor
`½ E^{ab}(∂_a ∂_k h_{bj} + ∂_a ∂_j h_{bk} − ∂_a ∂_b h_{kj} − ∂_k ∂_j h_{ab})`. -/
def linRicci (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (k j : Fin n) (p : Coord n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, E⁻¹ a b *
    (coordPartial a (coordPartial k fun q => h q b j) p + coordPartial a (coordPartial j fun q => h q b k) p -
      coordPartial a (coordPartial b fun q => h q k j) p - coordPartial k (coordPartial j fun q => h q a b) p)

theorem coordPartial_perturb (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (ε : ℝ) (i a b : Fin n)
    (p : Coord n) :
    coordPartial i (fun q => perturb E h ε q a b) p = ε * coordPartial i (fun q => h q a b) p := by
  rw [← coordPartial_const_mul]
  simp only [perturb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coordPartial, fderiv_const_add]

/-- The Christoffel symbols of `E + ε h` divided by `ε`. -/
def symC (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (ε : ℝ) (k i j : Fin n) (q : Coord n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (perturb E h ε q)⁻¹ k l * lowered h l i j q

theorem christoffel_perturb (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (ε : ℝ) (k i j : Fin n)
    (q : Coord n) : christoffel (perturb E h ε) k i j q = ε * symC E h ε k i j q := by
  simp only [christoffel, inverseMetric, coordPartial_perturb, symC, lowered, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ricci_perturb (E : Matrix (Fin n) (Fin n) ℝ) (h : MetricField n) (ε : ℝ) (k j : Fin n) (p : Coord n) :
    ricci (perturb E h ε) k j p =
      ε * (∑ l, (coordPartial l (symC E h ε l j k) p - coordPartial j (symC E h ε l l k) p) +
        ε * ∑ l, ∑ m, (symC E h ε m j k p * symC E h ε l l m p - symC E h ε m l k p * symC E h ε l j m p)) := by
  rw [ricci_of_eventuallyEq (G := fun l i j q => ε * symC E h ε l i j q)
    (fun l i j => Eventually.of_forall fun q => christoffel_perturb E h ε l i j q)]
  simp only [coordPartial_const_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_sub]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-! ## The inverse of `E + ε h` -/

section Inverse

variable {E : Matrix (Fin n) (Fin n) ℝ}

theorem continuousAt_inv_perturb (hE : E.det ≠ 0) (h : MetricField n) (p : Coord n) :
    ContinuousAt (fun ε => (perturb E h ε p)⁻¹) 0 := by
  have hc : Continuous fun ε => perturb E h ε p := by unfold perturb; fun_prop
  have hd : (perturb E h 0 p).det ≠ 0 := by simpa [perturb] using hE
  have he : (fun ε => (perturb E h ε p)⁻¹) =
      fun ε => ((perturb E h ε p).det)⁻¹ • (perturb E h ε p).adjugate := by
    funext ε; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [he]
  exact (hc.matrix_det.continuousAt.inv₀ hd).smul hc.matrix_adjugate.continuousAt

theorem eventually_det_ne (hE : E.det ≠ 0) (h : MetricField n) (p : Coord n) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (perturb E h ε p).det ≠ 0 := by
  have hc : Continuous fun ε => (perturb E h ε p).det :=
    Continuous.matrix_det (by unfold perturb; fun_prop)
  exact hc.continuousAt.eventually_ne (by simpa [perturb] using hE)

theorem inv_perturb_zero (h : MetricField n) (p : Coord n) : (perturb E h 0 p)⁻¹ = E⁻¹ := by
  simp [perturb]

theorem continuousAt_inv_apply (hE : E.det ≠ 0) (h : MetricField n) (p : Coord n) (a b : Fin n) :
    ContinuousAt (fun ε => (perturb E h ε p)⁻¹ a b) 0 :=
  (continuous_id.matrix_elem a b).continuousAt.comp (continuousAt_inv_perturb hE h p)

variable {h : MetricField n} {p : Coord n}

theorem smooth_perturb (hh : Covariance.SmoothM 2 h p) (ε : ℝ) : Covariance.SmoothM 2 (perturb E h ε) p := by
  intro a b
  simp only [perturb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiffAt_const.add (contDiffAt_const.mul (hh a b))

/-- `∂_a (g⁻¹) = −g⁻¹ (∂_a g) g⁻¹` for `g = E + ε h`. -/
theorem dM_inv_perturb (hh : Covariance.SmoothM 2 h p) {ε : ℝ} (hd : (perturb E h ε p).det ≠ 0) (a : Fin n) :
    Covariance.dM a (fun q => (perturb E h ε q)⁻¹) p =
      -((perturb E h ε p)⁻¹ * (ε • Covariance.dM a h p) * (perturb E h ε p)⁻¹) := by
  have hg := smooth_perturb (E := E) hh ε
  have hi := hg.inv hd
  have hu : IsUnit (perturb E h ε p).det := isUnit_iff_ne_zero.2 hd
  have hev : (fun q => (perturb E h ε q)⁻¹ * perturb E h ε q) =ᶠ[𝓝 p] fun _ => 1 := by
    have := (Covariance.smooth_det hg).continuousAt.eventually_ne hd
    exact this.mono fun q hq => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hq)
  have h1 := Covariance.dM_congr a hev
  rw [Covariance.dM_mul a (hi.diffM (by norm_num)) (hg.diffM (by norm_num))] at h1
  have h2 : Covariance.dM a (fun _ : Coord n => (1 : Matrix (Fin n) (Fin n) ℝ)) p = 0 := by
    ext i j; simp [Covariance.dM]
  have h3 : Covariance.dM a (perturb E h ε) p = ε • Covariance.dM a h p := by
    ext i j; simp [Covariance.dM, coordPartial_perturb]
  rw [h2, h3] at h1
  have h4 := eq_neg_of_add_eq_zero_left h1
  calc _ = Covariance.dM a (fun q => (perturb E h ε q)⁻¹) p * (perturb E h ε p * (perturb E h ε p)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h4, Matrix.neg_mul]

theorem differentiableAt_lowered (hh : Covariance.SmoothM 2 h p) (l i j : Fin n) :
    DifferentiableAt ℝ (lowered h l i j) p :=
  ((differentiableAt_coordPartial (hh j l) i).fun_add (differentiableAt_coordPartial (hh i l) j)).fun_sub
    (differentiableAt_coordPartial (hh i j) l)

theorem coordPartial_lowered (hh : Covariance.SmoothM 2 h p) (a l i j : Fin n) :
    coordPartial a (lowered h l i j) p =
      coordPartial a (coordPartial i fun q => h q j l) p + coordPartial a (coordPartial j fun q => h q i l) p -
        coordPartial a (coordPartial l fun q => h q i j) p := by
  have h1 := differentiableAt_coordPartial (hh j l) i
  have h2 := differentiableAt_coordPartial (hh i l) j
  have h3 := differentiableAt_coordPartial (hh i j) l
  change coordPartial a (fun q => coordPartial i (fun q => h q j l) q + coordPartial j (fun q => h q i l) q -
    coordPartial l (fun q => h q i j) q) p = _
  rw [coordPartial_sub (h1.fun_add h2) h3, coordPartial_add h1 h2]

theorem coordPartial_symC (hh : Covariance.SmoothM 2 h p) {ε : ℝ} (hd : (perturb E h ε p).det ≠ 0)
    (a k i j : Fin n) :
    coordPartial a (symC E h ε k i j) p = (1 / 2 : ℝ) * ∑ l,
      ((-((perturb E h ε p)⁻¹ * (ε • Covariance.dM a h p) * (perturb E h ε p)⁻¹)) k l * lowered h l i j p +
        (perturb E h ε p)⁻¹ k l * coordPartial a (lowered h l i j) p) := by
  have hi := ((smooth_perturb (E := E) hh ε).inv hd).diffM (by norm_num)
  change coordPartial a (fun q => (1 / 2 : ℝ) * ∑ l, (perturb E h ε q)⁻¹ k l * lowered h l i j q) p = _
  rw [coordPartial_const_mul, coordPartial_sum (F := fun l q => (perturb E h ε q)⁻¹ k l * lowered h l i j q)
    Finset.univ fun l _ => (hi k l).fun_mul (differentiableAt_lowered hh l i j)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coordPartial_mul (hi k l) (differentiableAt_lowered hh l i j), ← dM_inv_perturb hh hd a]
  rfl

end Inverse

/-! ## The derivative at `ε = 0` -/

/-- `ε f(ε)` has derivative `f(0)` at `0` when `f` is continuous there. -/
theorem hasDerivAt_id_mul {f : ℝ → ℝ} (hf : ContinuousAt f 0) : HasDerivAt (fun ε => ε * f ε) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [ht']

/-- The product of a function continuous at `0` and one that vanishes at `0` with derivative `r'`. -/
theorem hasDerivAt_mul_of_zero {f r : ℝ → ℝ} {r' : ℝ} (hf : ContinuousAt f 0) (hr : HasDerivAt r r' 0)
    (h0 : r 0 = 0) : HasDerivAt (fun ε => f ε * r ε) (f 0 * r') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hr ⊢
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).mul hr).congr fun t => ?_
  simp [h0]; ring

section Main

variable {E : Matrix (Fin n) (Fin n) ℝ} {h : MetricField n} {p : Coord n}

theorem continuousAt_symC (hE : E.det ≠ 0) (k i j : Fin n) (q : Coord n) :
    ContinuousAt (fun ε => symC E h ε k i j q) 0 := by
  unfold symC
  exact continuousAt_const.mul (tendsto_finsetSum _ fun l _ =>
    (continuousAt_inv_apply hE h q k l).mul continuousAt_const)

/-- **The first-order Christoffel symbols**: the derivative at `ε = 0` of those of `E + ε h`. -/
theorem hasDerivAt_christoffel (hE : E.det ≠ 0) (k i j : Fin n) (q : Coord n) :
    HasDerivAt (fun ε => christoffel (perturb E h ε) k i j q) (linChristoffel E h k i j q) 0 := by
  have := hasDerivAt_id_mul (continuousAt_symC (h := h) hE k i j q)
  simp only [christoffel_perturb]
  convert this using 1
  simp [linChristoffel, symC, inv_perturb_zero]

theorem ricci_perturb_zero (k j : Fin n) : ricci (perturb E h 0) k j p = 0 := by
  rw [ricci_perturb, zero_mul]

/-- **The first-order Ricci tensor**: for `E` constant, symmetric and invertible and `h` symmetric and `C²` at `p`, the
derivative at `ε = 0` of the Ricci tensor of `E + ε h` at `p` is `linRicci E h`. -/
theorem hasDerivAt_ricci (hE : E.det ≠ 0) (hEs : E.IsSymm) (hs : ∀ q, (h q).IsSymm)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p) (k j : Fin n) :
    HasDerivAt (fun ε => ricci (perturb E h ε) k j p) (linRicci E h k j p) 0 := by
  have hh' : Covariance.SmoothM 2 h p := hh
  -- the partial derivatives of the symbols, as a function of `ε` continuous at `0`
  let D : Fin n → Fin n → Fin n → Fin n → ℝ → ℝ := fun a k i j ε => (1 / 2 : ℝ) * ∑ l,
      ((-((perturb E h ε p)⁻¹ * (ε • Covariance.dM a h p) * (perturb E h ε p)⁻¹)) k l * lowered h l i j p +
        (perturb E h ε p)⁻¹ k l * coordPartial a (lowered h l i j) p)
  have hDc : ∀ a k i j, ContinuousAt (D a k i j) 0 := by
    intro a k i j
    have hG := continuousAt_inv_perturb hE h p
    have hM : ContinuousAt (fun ε : ℝ =>
        -((perturb E h ε p)⁻¹ * (ε • Covariance.dM a h p) * (perturb E h ε p)⁻¹)) 0 :=
      ((hG.mul (continuousAt_id.smul continuousAt_const)).mul hG).neg
    refine continuousAt_const.mul (tendsto_finsetSum _ fun l _ => ?_)
    exact (((continuous_id.matrix_elem k l).continuousAt.comp hM).mul continuousAt_const).add
      ((continuousAt_inv_apply hE h p k l).mul continuousAt_const)
  have hDe : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a k i j, coordPartial a (symC E h ε k i j) p = D a k i j ε :=
    (eventually_det_ne hE h p).mono fun ε hd a k i j => coordPartial_symC hh' hd a k i j
  let F : ℝ → ℝ := fun ε => ∑ l, (D l l j k ε - D j l l k ε) +
        ε * ∑ l, ∑ m, (symC E h ε m j k p * symC E h ε l l m p - symC E h ε m l k p * symC E h ε l j m p)
  have hFc : ContinuousAt F 0 := by
    refine ContinuousAt.add (tendsto_finsetSum _ fun l _ => (hDc _ _ _ _).sub (hDc _ _ _ _)) ?_
    refine continuousAt_id.mul (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ => ?_)
    exact ((continuousAt_symC hE _ _ _ _).mul (continuousAt_symC hE _ _ _ _)).sub
      ((continuousAt_symC hE _ _ _ _).mul (continuousAt_symC hE _ _ _ _))
  have hF0 : F 0 = linRicci E h k j p := by
    have hD0 : ∀ a k i j, D a k i j 0 = (1 / 2 : ℝ) * ∑ l, E⁻¹ k l * coordPartial a (lowered h l i j) p := by
      intro a k i j
      simp [D, inv_perturb_zero]
    have hsw : ∀ a b, (fun q => h q a b) = fun q => h q b a := fun a b => funext fun q => (hs q).apply b a
    have hEi : ∀ a b, E⁻¹ a b = E⁻¹ b a := fun a b => (hEs.inv).apply b a
    have key : ∑ l, ∑ m, E⁻¹ l m * coordPartial j (coordPartial m fun q => h q l k) p =
        ∑ l, ∑ m, E⁻¹ l m * coordPartial l (coordPartial j fun q => h q m k) p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hEi m l, coordPartial_comm (hh m k) j l]
    have e1 : F 0 = (1 / 2 : ℝ) * ∑ l, ∑ m, E⁻¹ l m *
        (coordPartial l (coordPartial k fun q => h q m j) p - coordPartial l (coordPartial m fun q => h q k j) p -
          coordPartial k (coordPartial j fun q => h q l m) p) +
        (1 / 2 : ℝ) * ∑ l, ∑ m, E⁻¹ l m * coordPartial j (coordPartial m fun q => h q l k) p := by
      simp only [F, hD0, zero_mul, add_zero, coordPartial_lowered hh', ← mul_sub, ← mul_add, ← Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [coordPartial_comm (hh k m) j l, coordPartial_comm (hh l m) j k, hsw j m, hsw j k]
      ring
    rw [e1, key, ← mul_add, linRicci, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have := hasDerivAt_id_mul hFc
  rw [hF0] at this
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hDe] with ε hε
  rw [ricci_perturb]
  simp only [F, hε]

/-- **The first-order scalar curvature** is the trace of the first-order Ricci tensor. -/
theorem hasDerivAt_scalarCurvature (hE : E.det ≠ 0) (hEs : E.IsSymm) (hs : ∀ q, (h q).IsSymm)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p) :
    HasDerivAt (fun ε => scalarCurvature (perturb E h ε) p) (∑ k, ∑ j, E⁻¹ k j * linRicci E h k j p) 0 := by
  unfold scalarCurvature
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
  have := hasDerivAt_mul_of_zero (continuousAt_inv_apply hE h p k j) (hasDerivAt_ricci hE hEs hs hh k j)
    (ricci_perturb_zero k j)
  rwa [inv_perturb_zero] at this

/-- **The first-order Einstein tensor**. -/
theorem hasDerivAt_einsteinTensor (hE : E.det ≠ 0) (hEs : E.IsSymm) (hs : ∀ q, (h q).IsSymm)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p) (k j : Fin n) :
    HasDerivAt (fun ε => einsteinTensor (perturb E h ε) k j p)
      (linRicci E h k j p - (1 / 2 : ℝ) * (∑ a, ∑ b, E⁻¹ a b * linRicci E h a b p) * E k j) 0 := by
  unfold einsteinTensor
  refine (hasDerivAt_ricci hE hEs hs hh k j).fun_sub ?_
  have hc : ContinuousAt (fun ε => perturb E h ε p k j) 0 := by
    simp only [perturb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have h1 := (hasDerivAt_scalarCurvature hE hEs hs hh).const_mul (1 / 2 : ℝ)
  have h2 := hasDerivAt_mul_of_zero hc h1 (by simp [scalarCurvature, ricci_perturb_zero])
  have e : (fun ε => (1 / 2 : ℝ) * scalarCurvature (perturb E h ε) p * perturb E h ε p k j) =
      fun ε => perturb E h ε p k j * ((1 / 2 : ℝ) * scalarCurvature (perturb E h ε) p) := funext fun ε => mul_comm _ _
  rw [e]
  have e0 : perturb E h 0 p k j = E k j := by simp [perturb]
  rw [e0, mul_comm (E k j)] at h2
  exact h2

end Main

/-! ## The Minkowski background -/

/-- The components of the Minkowski metric. -/
def eta (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1

variable [NeZero n]

theorem minkowski_eq : minkowski n = fun _ => eta n := rfl

theorem eta_mul_eta : eta n * eta n = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

theorem eta_det_ne : (eta n).det ≠ 0 := fun h0 => by
  have := congrArg Matrix.det (eta_mul_eta (n := n))
  rw [Matrix.det_mul, h0] at this; simp at this

theorem eta_isSymm : (eta n).IsSymm := Matrix.isSymm_diagonal _

theorem eta_inv : (eta n)⁻¹ = eta n := Matrix.inv_eq_right_inv eta_mul_eta

/-- The field with one index raised, `h^a_j = η^{ab} h_{bj}`. -/
def raised (h : MetricField n) (a j : Fin n) (q : Coord n) : ℝ := ∑ b, inverseMetric (minkowski n) q a b * h q b j

/-- The trace `tr h = η^{ab} h_{ab}`. -/
def trace (h : MetricField n) (q : Coord n) : ℝ := ∑ a, raised h a a q

/-- On flat space the wave operator is `η^{ab} ∂_a ∂_b`. -/
theorem waveOp_minkowski (Φ : Coord n → ℝ) (p : Coord n) :
    waveOp (minkowski n) Φ p = ∑ a, ∑ b, eta n a b * coordPartial a (coordPartial b Φ) p := by
  simp only [waveOp, minkowski_eq, christoffel_const, zero_mul, Finset.sum_const_zero, sub_zero, inverseMetric,
    eta_inv]

/-- The first-order Ricci tensor about flat space in the form `½ (∂_a∂_k h^a_j + ∂_a∂_j h^a_k − □h_{kj} − ∂_k∂_j tr h)`. -/
theorem linRicci_eta {h : MetricField n} {p : Coord n} (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p)
    (k j : Fin n) :
    linRicci (eta n) h k j p = (1 / 2 : ℝ) *
      (∑ a, coordPartial a (coordPartial k (raised h a j)) p + ∑ a, coordPartial a (coordPartial j (raised h a k)) p -
        waveOp (minkowski n) (fun q => h q k j) p - coordPartial k (coordPartial j (trace h)) p) := by
  have hr : ∀ a j, raised h a j = fun q => (if a = 0 then (-1 : ℝ) else 1) * h q a j := by
    intro a j; funext q
    simp only [raised, inverseMetric, minkowski_eq, eta_inv]
    simp [eta, Matrix.diagonal_apply]
  have hr2 : ∀ a i j k, coordPartial a (coordPartial i (raised h j k)) p =
      (if j = 0 then (-1 : ℝ) else 1) * coordPartial a (coordPartial i fun q => h q j k) p := by
    intro a i j k
    have : coordPartial i (raised h j k) =
        fun q => (if j = 0 then (-1 : ℝ) else 1) * coordPartial i (fun q => h q j k) q := by
      funext q; rw [hr, coordPartial_const_mul]
    rw [this, coordPartial_const_mul]
  have hrc : ∀ a, ContDiffAt ℝ 2 (raised h a a) p := fun a => by
    rw [hr]; exact contDiffAt_const.mul (hh a a)
  have ht : coordPartial k (coordPartial j (trace h)) p =
      ∑ a, coordPartial k (coordPartial j (raised h a a)) p := by
    have e : coordPartial j (trace h) =ᶠ[𝓝 p] fun q => ∑ a, coordPartial j (raised h a a) q := by
      have hd : ∀ᶠ q in 𝓝 p, ∀ a, DifferentiableAt ℝ (raised h a a) q :=
        eventually_all.2 fun a => eventually_differentiableAt (hrc a)
      exact hd.mono fun q hq => coordPartial_sum Finset.univ (fun a _ => hq a) j
    rw [coordPartial_congr e, coordPartial_sum Finset.univ fun a _ => differentiableAt_coordPartial (hrc a) j]
  rw [ht, waveOp_minkowski, linRicci, eta_inv]
  simp only [hr2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- **The linearised Einstein equations.** For a symmetric field `h` on `ℝ⁴`, `C²` at `p`, the derivative at `ε = 0` of
the Ricci tensor of `η + ε h` is `½ (∂_a ∂_k h^a_j + ∂_a ∂_j h^a_k − □ h_{kj} − ∂_k ∂_j tr h)`. -/
theorem hasDerivAt_ricci_minkowski {h : MetricField n} {p : Coord n} (hs : ∀ q, (h q).IsSymm)
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p) (k j : Fin n) :
    HasDerivAt (fun ε : ℝ => ricci (fun q => minkowski n q + ε • h q) k j p)
      ((1 / 2 : ℝ) *
        (∑ a, coordPartial a (coordPartial k (raised h a j)) p +
          ∑ a, coordPartial a (coordPartial j (raised h a k)) p -
          waveOp (minkowski n) (fun q => h q k j) p - coordPartial k (coordPartial j (trace h)) p)) 0 := by
  rw [← linRicci_eta hh]
  exact hasDerivAt_ricci eta_det_ne eta_isSymm hs hh k j

end RH.GravityLaw.Linearised
