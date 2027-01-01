import Vendor.Whole.Dec24.GravityLaw.Covariance
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# A connection that may have torsion

`A i` is the matrix `A^k_{ij}` in `k, j`: how the `j`-th direction turns when one moves along the `i`-th. For Christoffel's symbols it is `RH.GravityLaw.Covariance.gammaM`, and everything here comes back to the tree's names there.

* `Keeps`: the connection keeps the metric. `tors`: its torsion `A^k_{ij} − A^k_{ji}`. `curvA`, `ricA`, `einA`: its curvature, Ricci's tensor and Einstein's tensor.
* **`conn_unique`**: two connections that keep the metric and have the same torsion are the same. `tors_zero_iff`: without torsion it is `gammaM` (`gammaM_unique`, `christoffel_unique`).
* `einA_gamma`: where the connection is `gammaM`, `einA` is the tree's `einsteinTensor`.
* **`cartan_second`**: Cartan's second equation `T^c_{ab} + δ^c_b T_a − δ^c_a T_b = s^c_{ab}`, `T_a = ∑ T^c_{ca}`, has one solution `T` for every table `s`, in every dimension but two. So the torsion is fixed by the spin at the point and does not travel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.GravityLaw RH.GravityLaw.Covariance
open scoped Topology

variable {n : ℕ}

/-- A connection in coordinates. -/
abbrev Conn (n : ℕ) := Fin n → MetricField n

/-- **The connection keeps the metric** at `p`. -/
def Keeps (g : MetricField n) (A : Conn n) (p : Coord n) : Prop := ∀ i, dM i g p = g p * A i p + (g p * A i p)ᵀ

/-- **The torsion** `T^k_{ij}`. -/
def tors (A : Conn n) (p : Coord n) (k i j : Fin n) : ℝ := A i p k j - A j p k i

/-- The curvature of the connection in the plane `(i, j)`. -/
def curvA (A : Conn n) (i j : Fin n) : MetricField n := fun p => dM i (A j) p - dM j (A i) p + (A i p * A j p - A j p * A i p)

/-- Ricci's tensor of the connection, `R_{kj} = ∑_l R^l_{klj}`. -/
def ricA (A : Conn n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j => ∑ l, curvA A l j p l k

/-- Einstein's tensor of the connection in the metric `g`. -/
def einA (g : MetricField n) (A : Conn n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  ricA A p - ((1 / 2 : ℝ) * ∑ k, ∑ j, inverseMetric g p k j * ricA A p k j) • g p

/-- A table without symmetric part in the first two places and symmetric in the last two is zero. -/
theorem skew_symm_zero {D : Fin n → Fin n → Fin n → ℝ} (h1 : ∀ i l j, D i l j = -D i j l) (h2 : ∀ i l j, D i l j = D j l i) (i l j : Fin n) : D i l j = 0 := by
  linarith [h1 i l j, h2 i j l, h1 l j i, h2 l i j, h1 j i l, h2 j l i]

/-- **The metric and the torsion fix the connection.** -/
theorem conn_unique {g : MetricField n} {p : Coord n} (hd : (g p).det ≠ 0) {A B : Conn n} (hA : Keeps g A p) (hB : Keeps g B p) (h : tors A p = tors B p) (i : Fin n) : A i p = B i p := by
  have z : ∀ i l j, (g p * (A i p - B i p)) l j = 0 := skew_symm_zero (fun i l j => by
      have e := (hA i).symm.trans (hB i)
      have := congrFun (congrFun e l) j
      simp only [Matrix.add_apply, Matrix.transpose_apply] at this
      simp only [Matrix.mul_sub, Matrix.sub_apply]; linarith) fun i l j => by
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      refine sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun (congrFun h k) i) j
      simp only [tors] at this
      rw [show A i p k j - B i p k j = A j p k i - B j p k i by linarith]
  have z' : g p * (A i p - B i p) = 0 := by ext l j; exact z i l j
  have := congrArg ((g p)⁻¹ * ·) z'
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_zero] at this
  exact sub_eq_zero.1 this

/-- Christoffel's symbols keep the metric and have no torsion. -/
theorem gamma_keeps {g : MetricField n} {V : Set (Coord n)} (hg : IsMetricOn g V) (hV : IsOpen V) {p : Coord n} (hp : p ∈ V) : Keeps g (gammaM g) p ∧ tors (gammaM g) p = 0 := by
  have hs := fun i a b => hg.dM_symm hV hp i a b
  exact ⟨fun i => dM_eq_gammaM (hg.nondeg p hp) hs i, funext fun k => funext fun i => funext fun j => sub_eq_zero.2 (gammaM_symm hs i j k)⟩

/-- **Without torsion the connection is Christoffel's.** -/
theorem tors_zero_iff {g : MetricField n} {V : Set (Coord n)} (hg : IsMetricOn g V) (hV : IsOpen V) {p : Coord n} (hp : p ∈ V) {A : Conn n} (hA : Keeps g A p) : tors A p = 0 ↔ ∀ i, A i p = gammaM g i p := by
  obtain ⟨k, t⟩ := gamma_keeps hg hV hp
  constructor
  · intro h; exact conn_unique (hg.nondeg p hp) hA k (h.trans t.symm)
  · intro h; rw [← t]; funext k i j; simp only [tors, h]

/-- The curvature of Christoffel's symbols is the tree's. -/
theorem curvA_gamma {g : MetricField n} {p : Coord n} {A : Conn n} (h : ∀ i, A i =ᶠ[𝓝 p] gammaM g i) (i j : Fin n) : curvA A i j p = riemM g i j p := by
  rw [riemM_eq, curvA, dM_congr i (h j), dM_congr j (h i), (h i).self_of_nhds, (h j).self_of_nhds]

theorem ricA_gamma {g : MetricField n} {p : Coord n} {A : Conn n} (h : ∀ i, A i =ᶠ[𝓝 p] gammaM g i) : ricA A p = ricM g p := by
  ext k j; simp only [ricA, Matrix.of_apply, curvA_gamma h]; rfl

theorem einA_gamma {g : MetricField n} {p : Coord n} {A : Conn n} (h : ∀ i, A i =ᶠ[𝓝 p] gammaM g i) (k j : Fin n) : einA g A p k j = einsteinTensor g k j p := by
  simp only [einA, ricA_gamma h, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; rfl

/-! ## Cartan's second equation -/

/-- The trace `T_a = ∑ T^c_{ca}`. -/
def tr1 (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n) : ℝ := ∑ c, T c c a

/-- The left side of Cartan's second equation: the torsion with its traces. -/
def cartanL (T : Fin n → Fin n → Fin n → ℝ) (c a b : Fin n) : ℝ := T c a b + (if c = b then tr1 T a else 0) - if c = a then tr1 T b else 0

theorem cartanL_trace (T : Fin n → Fin n → Fin n → ℝ) (b : Fin n) : tr1 (cartanL T) b = (2 - n) * tr1 T b := by
  simp only [cartanL, tr1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The spin fixes the torsion at the point**, and every spin is allowed. -/
theorem cartan_second (hn : n ≠ 2) (s : Fin n → Fin n → Fin n → ℝ) : ∃! T, cartanL T = s := by
  have h2 : (2 - n : ℝ) ≠ 0 := fun h => hn (by exact_mod_cast (show (n : ℝ) = 2 by linarith))
  have back : ∀ T, cartanL T = s → T = fun c a b => s c a b - (if c = b then tr1 s a / (2 - n) else 0) + if c = a then tr1 s b / (2 - n) else 0 := fun T h => by
    have t : ∀ a, tr1 T a = tr1 s a / (2 - n) := fun a => by rw [← h, cartanL_trace]; field_simp
    funext c a b
    have := congrFun (congrFun (congrFun h c) a) b
    rw [← t, ← t, ← this]; simp only [cartanL]; ring
  refine ⟨_, ?_, back⟩
  have t : ∀ b, tr1 (fun c a b => s c a b - (if c = b then tr1 s a / (2 - n) else 0) + if c = a then tr1 s b / (2 - n) else 0) b = tr1 s b / (2 - n) := fun b => by
    simp only [tr1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  funext c a b
  simp only [cartanL, t]; ring

/-- **No spin, no torsion.** -/
theorem cartan_zero (hn : n ≠ 2) {T : Fin n → Fin n → Fin n → ℝ} : cartanL T = 0 ↔ T = 0 := by
  have z : cartanL (0 : Fin n → Fin n → Fin n → ℝ) = 0 := by funext c a b; simp [cartanL, tr1]
  exact ⟨fun h => (cartan_second hn 0).unique h z, fun h => by rw [h, z]⟩

/-- A spin that lies across its own current makes no traces: the torsion is the spin. -/
theorem cartanL_of_trace_free {T : Fin n → Fin n → Fin n → ℝ} (h : tr1 T = 0) : cartanL T = T := by
  funext c a b; simp [cartanL, h]

end RH.TorsionForms
