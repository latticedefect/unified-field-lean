import Vendor.Whole.Dec31.VacuumCensorship.Statement
import Vendor.Whole.Dec24.GravityLaw.Covariance.Curvature
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Kretschmann

/-!
# OpenAI's curvature is the tree's

Tom, 2026-12-31: "Cosmic censorship". The tensors in OpenAI's statement (`Statement.lean`) and the tree's (`RH.GravityLaw`, `Defs.lean`) were written independently. For a `C²` metric, symmetric and nondegenerate on an open set, they are equal. No hypothesis beyond that.

* `christ_eq`, `riemannUp_eq`, **`ricci_eq`**, `riemann_eq`: Christoffel symbols, Riemann tensor (upper and lowered), Ricci tensor.
* **`k_eq_kretschmann`**: their curvature scalar is `RH.GravityLaw.KerrVacuum.kretschmann`.
* `inChart_flat`, **`flat_ricci`**, **`flat_kretsch`**: the same for a metric on their manifold `ℝ⁴` (`flat 4`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.VacuumCensorship

open Filter Topology Set Matrix
open RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.KerrVacuum
open RH.VacuumCollapse.SmoothBranching

variable {n : ℕ}

local notation "Pt" n:arg => RH.GravityLaw.Coord n

/-! ## 1. One chart -/

theorem pd_T2 {T : Pt n → Fin n → Fin n → ℝ} {p : Pt n} (h : ∀ i j, DifferentiableAt ℝ (fun q => T q i j) p) (l i j : Fin n) :
    pd l T p i j = coordPartial l (fun q => T q i j) p := by
  have h1 : HasFDerivAt T (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => fderiv ℝ (fun q => T q i j) p) p :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).hasFDerivAt
  rw [pd, h1.fderiv]
  simp [coordPartial]

theorem pd_T3 {T : Pt n → T3 n} {p : Pt n} (h : ∀ i j k, DifferentiableAt ℝ (fun q => T q i j k) p) (l i j k : Fin n) :
    pd l T p i j k = coordPartial l (fun q => T q i j k) p := by
  have h1 : HasFDerivAt T (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k => fderiv ℝ (fun q => T q i j k) p) p :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => hasFDerivAt_pi.2 fun k => (h i j k).hasFDerivAt
  rw [pd, h1.fderiv]
  simp [coordPartial]

theorem christ_eq {g : MetricField n} {p : Pt n} (h : DiffM g p) (i j k : Fin n) : Coord.christ g p i j k = christoffel g i j k p := by
  unfold Coord.christ christoffel inverseMetric
  rw [one_div]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (pd_T2 h j k l) (pd_T2 h k j l)) (pd_T2 h l j k)

theorem differentiableAt_christoffel' {g : MetricField n} {p : Pt n} (hs : SmoothM 2 g p) (hd : (g p).det ≠ 0) (k i j : Fin n) : DifferentiableAt ℝ (christoffel g k i j) p := by
  have hi : ∀ a b, DifferentiableAt ℝ (fun q => inverseMetric g q a b) p := (hs.inv hd).diffM (by norm_num)
  have hg : ∀ c a b, DifferentiableAt ℝ (fun q => coordPartial c (fun r => g r a b) q) p := fun c a b => (contDiffAt_coordPartial (m := 1) (hs a b) (by norm_num) c).differentiableAt (by norm_num)
  unfold christoffel
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l _ => ?_) _
  exact (hi k l).mul (((hg i j l).add (hg j i l)).sub (hg l i j))

variable {g : MetricField n} {O : Set (Pt n)} {p : Pt n}

theorem christ_eventually (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) : Coord.christ g =ᶠ[𝓝 p] fun q i j k => christoffel g i j k q := by
  filter_upwards [hV.mem_nhds hp] with q hq
  funext i j k
  exact christ_eq ((hg.smooth q hq).diffM (by norm_num)) i j k

theorem riemannUp_eq (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) (i j k l : Fin n) : Coord.riemannUp g p i j k l = RH.GravityLaw.riemann g i j k l p := by
  have e := christ_eventually hV hg hp
  have hd : ∀ i j k, DifferentiableAt ℝ (fun q => christoffel g i j k q) p := fun i j k => differentiableAt_christoffel' (hg.smooth p hp) (hg.nondeg p hp) i j k
  have h1 : ∀ m a b c, pd m (Coord.christ g) p a b c = coordPartial m (christoffel g a b c) p := fun m a b c => by
    have e2 : pd m (Coord.christ g) p = pd m (fun q i j k => christoffel g i j k q) p := by unfold pd; rw [e.fderiv_eq]
    rw [e2, pd_T3 hd]
  have h0 : ∀ a b c, Coord.christ g p a b c = christoffel g a b c p := fun a b c => congrFun (congrFun (congrFun e.eq_of_nhds a) b) c
  unfold Coord.riemannUp RH.GravityLaw.riemann
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (h1 k i l j) (h1 l i k j)) (Finset.sum_congr rfl fun a _ => ?_)
  rw [h0, h0, h0, h0]; ring

/-- **Their Ricci tensor is the tree's.** -/
theorem ricci_eq (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) (i j : Fin n) : Coord.ricci g p i j = RH.GravityLaw.ricci g i j p := by
  unfold Coord.ricci RH.GravityLaw.ricci
  rw [Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => riemannUp_eq hV hg hp a i a j

theorem riemann_eq (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) (i j k l : Fin n) : Coord.riemann g p i j k l = ∑ m, g p i m * RH.GravityLaw.riemann g m j k l p := by
  unfold Coord.riemann
  exact Finset.sum_congr rfl fun a _ => by rw [riemannUp_eq hV hg hp]

/-- **Their curvature scalar is the tree's Kretschmann scalar.** -/
theorem k_eq_kretschmann {g : MetricField 4} {O : Set (Pt 4)} {p : Pt 4} (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) : Curvature.k (g p) (Coord.riemann g p) = kretschmann g p := by
  have hs : ∀ a b, (g p)⁻¹ a b = (g p)⁻¹ b a := fun a b => by
    have := (hg.symm p hp).inv
    exact (this.apply a b).symm
  have hi : ∀ i m, ∑ a, (g p)⁻¹ i a * g p a m = if i = m then 1 else 0 := fun i m => by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul (g p) (isUnit_iff_ne_zero.2 (hg.nondeg p hp))) i) m
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  -- raising the first index of the lowered tensor gives the tree's tensor back
  have h1 : ∀ i b k l, ∑ a, (g p)⁻¹ i a * Coord.riemann g p a b k l = RH.GravityLaw.riemann g i b k l p := fun i b k l => by
    simp only [riemann_eq hV hg hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hr : ∀ i j k l, Curvature.raise (g p) (Coord.riemann g p) i j k l = ∑ b, (g p)⁻¹ j b * RH.GravityLaw.riemann g i b k l p := fun i j k l => by
    unfold Curvature.raise
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hL : Curvature.k (g p) (Coord.riemann g p) = ∑ i, ∑ j, ∑ k, ∑ l, ∑ b, ∑ c, ∑ d, (g p)⁻¹ j b * (g p)⁻¹ k c * (g p)⁻¹ l d * (RH.GravityLaw.riemann g i b k l p * Coord.riemann g p i j c d) := by
    unfold Curvature.k Curvature.contract
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold Curvature.raise Curvature.swapped
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hR : kretschmann g p = ∑ i, ∑ j, ∑ c, ∑ d, ∑ b, ∑ k, ∑ l, (g p)⁻¹ j b * (g p)⁻¹ k c * (g p)⁻¹ l d * (RH.GravityLaw.riemann g i b k l p * Coord.riemann g p i j c d) := by
    unfold kretschmann inverseMetric
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← riemann_eq hV hg hp]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs c k, hs d l]; ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have sw : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ k, ∑ l, ∑ b, ∑ c, ∑ d, F k l b c d = ∑ c, ∑ d, ∑ b, ∑ k, ∑ l, F k l b c d := fun F => by
    have e1 : ∑ k, ∑ l, ∑ b, ∑ c, ∑ d, F k l b c d = ∑ x : Fin 4 × Fin 4, ∑ y : Fin 4 × Fin 4, ∑ b, F x.1 x.2 b y.1 y.2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    have e2 : ∑ c, ∑ d, ∑ b, ∑ k, ∑ l, F k l b c d = ∑ y : Fin 4 × Fin 4, ∑ x : Fin 4 × Fin 4, ∑ b, F x.1 x.2 b y.1 y.2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [e1, e2, Finset.sum_comm]
  exact sw _

/-! ## 2. Their manifold `ℝⁿ` -/

theorem jac_flat_id (x : V n) : jac (flat n) (flat n) (OpenPartialHomeomorph.refl (V n)).symm x = 1 := by
  have h : fderiv ℝ (inCharts (flat n) (flat n) (OpenPartialHomeomorph.refl (V n)).symm x ((OpenPartialHomeomorph.refl (V n)).symm x)) ((flat n).chart x x) = ContinuousLinearMap.id ℝ (V n) := by
    have : inCharts (flat n) (flat n) (OpenPartialHomeomorph.refl (V n)).symm x ((OpenPartialHomeomorph.refl (V n)).symm x) = id := rfl
    rw [this]; exact fderiv_id
  unfold jac
  rw [h, ContinuousLinearEquiv.symm_apply_eq]
  ext v i
  simp [matCL]

/-- In the one chart of `ℝⁿ` a metric is itself. -/
theorem inChart_flat (g : V n → Mat n n) : (flat n).inChart g (OpenPartialHomeomorph.refl (V n)) = g := by
  funext x
  show pull (g x) (jac (flat n) (flat n) (OpenPartialHomeomorph.refl (V n)).symm x) = g x
  rw [jac_flat_id, pull, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The Ricci tensor of a metric on their `ℝⁿ` is the tree's.** -/
theorem flat_ricci (hV : IsOpen O) (hg : IsMetricOn g O) (hp : p ∈ O) (i j : Fin n) : (flat n).ricci g p i j = RH.GravityLaw.ricci g i j p := by
  show Coord.ricci ((flat n).inChart g (OpenPartialHomeomorph.refl _)) p i j = _
  rw [inChart_flat]; exact ricci_eq hV hg hp i j

/-- **The curvature scalar of a metric on their `ℝ⁴` is the tree's Kretschmann scalar.** -/
theorem flat_kretsch (L : Lor (flat 4)) {O : Set (Pt 4)} {p : Pt 4} (hV : IsOpen O) (hg : IsMetricOn (fun x => L.mat x) O) (hp : p ∈ O) : L.kretsch p = kretschmann (fun x => L.mat x) p := by
  show Curvature.k (L.mat p) (Coord.riemann ((flat 4).inChart (fun x => L.mat x) (OpenPartialHomeomorph.refl _)) p) = _
  rw [inChart_flat]; exact k_eq_kretschmann hV hg hp

end RH.VacuumCensorship

end
