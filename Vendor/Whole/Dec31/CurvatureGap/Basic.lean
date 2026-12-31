import Vendor.Whole.Dec29.YMLight.PatchLocal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Curvature beats the action: definitions

Storyboard III.10: "strain adds up one link at a time"; what is missing for the fine grids is "his inequality with a share that holds in every
box". This folder proves it, and the gap, on the coarse grid: for `SU(N)` as long as the curvature of the group beats the pull of the action,
`β < N²/40`, with no hypothesis. On the fine grids, large `β` at a fixed `N`, both are still missing. The paper proof is `CURVATURE_GAP.md`
beside this file.

* `Mat N`, the `N × N` complex matrices with the Hilbert–Schmidt norm; `su N`, the traceless skew ones.
* `gd u v = ‖u − v‖`, the distance of two links, and its invariances.
* `LipInfl ω τ`: changing one plaquette at a link moves the mean of a function with slope `d` by at most `τ d` times the distance the
  plaquette moved. `OscInfl ω c`: the same for a function of oscillation `M`.
* `Smooth f f' M`: a function on matrices with bounded and Lipschitz directional derivatives `f'` on the ball `Dom N`, which holds the group.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 RH.SpectralWeight RH.HurwitzGauge Matrix
open scoped Matrix.Norms.Frobenius

/-- Complex `N × N` matrices, with the Hilbert–Schmidt norm in this folder. -/
abbrev Mat (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

/-- The traceless skew-Hermitian matrices. -/
def su (N : ℕ) : Submodule ℝ (Mat N) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [conjTranspose_add, h1, h3, neg_add], by rw [trace_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨h1, h2⟩
    exact ⟨by rw [conjTranspose_smul, h1, star_trivial, smul_neg], by rw [trace_smul, h2, smul_zero]⟩

theorem mem_su {N : ℕ} {X : Mat N} : X ∈ su N ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

/-- The real inner product `Re Tr (X Yᴴ)`. -/
def ip {N : ℕ} (X Y : Mat N) : ℝ := (X * Yᴴ).trace.re

theorem ip_self {N : ℕ} (X : Mat N) : ip X X = ‖X‖ ^ 2 := by
  have h : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp
  rw [h, ip, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem ip_comm {N : ℕ} (X Y : Mat N) : ip X Y = ip Y X := by
  unfold ip
  rw [show Y * Xᴴ = (X * Yᴴ)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose], trace_conjTranspose, Complex.star_def,
    Complex.conj_re]

theorem ip_add_left {N : ℕ} (X Y Z : Mat N) : ip (X + Y) Z = ip X Z + ip Y Z := by
  unfold ip; rw [add_mul, trace_add, Complex.add_re]

theorem ip_smul_left {N : ℕ} (c : ℝ) (X Z : Mat N) : ip (c • X) Z = c * ip X Z := by
  unfold ip; rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul]

theorem ip_add_right {N : ℕ} (X Y Z : Mat N) : ip X (Y + Z) = ip X Y + ip X Z := by
  rw [ip_comm, ip_add_left, ip_comm Y, ip_comm Z]

theorem ip_smul_right {N : ℕ} (c : ℝ) (X Z : Mat N) : ip X (c • Z) = c * ip X Z := by
  rw [ip_comm, ip_smul_left, ip_comm]

theorem norm_add_sq {N : ℕ} (X Y : Mat N) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + 2 * ip X Y + ‖Y‖ ^ 2 := by
  rw [← ip_self, ip_add_left, ip_add_right, ip_add_right, ip_self, ip_self, ip_comm Y X]; ring

/-- Cauchy and Schwarz. -/
theorem abs_ip_le {N : ℕ} (X Y : Mat N) : |ip X Y| ≤ ‖X‖ * ‖Y‖ := by
  have h1 := norm_add_le X Y
  have h2 := norm_add_le X (-Y)
  have e1 := norm_add_sq X Y
  have e2 := norm_add_sq X (-Y)
  have e3 : ip X (-Y) = -ip X Y := by rw [← neg_one_smul ℝ Y, ip_smul_right]; ring
  rw [e3, norm_neg] at e2
  rw [norm_neg] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [abs_le]
  constructor <;> nlinarith

/-- **A unitary matrix keeps the norm**, on the left. -/
theorem norm_unitary_mul {N : ℕ} (u : SUN N) (X : Mat N) : ‖(u : Mat N) * X‖ = ‖X‖ := by
  have hu : ((u : Mat N))ᴴ * (u : Mat N) = 1 := mem_unitaryGroup_iff'.1 u.2.1
  have h : ‖(u : Mat N) * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← ip_self, ← ip_self]
    unfold ip
    rw [conjTranspose_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hu, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The same on the right. -/
theorem norm_mul_unitary {N : ℕ} (X : Mat N) (u : SUN N) : ‖X * (u : Mat N)‖ = ‖X‖ := by
  have hu : (u : Mat N) * ((u : Mat N))ᴴ = 1 := mem_unitaryGroup_iff.1 u.2.1
  have h : ‖X * (u : Mat N)‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← ip_self, ← ip_self]
    unfold ip
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (u : Mat N), hu, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_one_eq (N : ℕ) : ‖(1 : Mat N)‖ = Real.sqrt N := by
  have h : ‖(1 : Mat N)‖ ^ 2 = N := by rw [← ip_self]; simp [ip]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_coe {N : ℕ} (u : SUN N) : ‖(u : Mat N)‖ = Real.sqrt N := by
  rw [← mul_one (u : Mat N), norm_unitary_mul, norm_one_eq]

theorem coe_inv {N : ℕ} (u : SUN N) : ((u⁻¹ : SUN N) : Mat N) = (u : Mat N)ᴴ := rfl

/-! ## The distance of two links -/

/-- The distance of two links, `‖u − v‖`. -/
def gd {N : ℕ} (u v : SUN N) : ℝ := ‖(u : Mat N) - v‖

theorem gd_nonneg {N : ℕ} (u v : SUN N) : 0 ≤ gd u v := norm_nonneg _

theorem gd_self {N : ℕ} (u : SUN N) : gd u u = 0 := by simp [gd]

theorem gd_comm {N : ℕ} (u v : SUN N) : gd u v = gd v u := norm_sub_rev _ _

theorem gd_triangle {N : ℕ} (u v w : SUN N) : gd u w ≤ gd u v + gd v w := norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem gd_mul_left {N : ℕ} (g u v : SUN N) : gd (g * u) (g * v) = gd u v := by
  unfold gd
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mul_sub, norm_unitary_mul]

theorem gd_mul_right {N : ℕ} (u v g : SUN N) : gd (u * g) (v * g) = gd u v := by
  unfold gd
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← sub_mul, norm_mul_unitary]

theorem gd_inv {N : ℕ} (u v : SUN N) : gd u⁻¹ v⁻¹ = gd u v := by
  unfold gd
  rw [coe_inv, coe_inv, ← conjTranspose_sub, frobenius_norm_conjTranspose]

theorem gd_le {N : ℕ} (u v : SUN N) : gd u v ≤ 2 * Real.sqrt N := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_coe, norm_coe]; linarith

theorem continuous_gd {N : ℕ} (v : SUN N) : Continuous fun u : SUN N => gd u v :=
  (continuous_subtype_val.sub continuous_const).norm

/-- `|Re Tr (g (a − b))| ≤ √N · gd a b`. -/
theorem abs_re_trace_sub_le {N : ℕ} (g a b : SUN N) :
    |((g : Mat N) * a).trace.re - ((g : Mat N) * b).trace.re| ≤ Real.sqrt N * gd a b := by
  have e : ((g : Mat N) * a).trace.re - ((g : Mat N) * b).trace.re = ip (g : Mat N) (((a : Mat N) - b)ᴴ) := by
    unfold ip
    rw [conjTranspose_conjTranspose, mul_sub, trace_sub, Complex.sub_re]
  rw [e]
  refine (abs_ip_le _ _).trans (le_of_eq ?_)
  rw [norm_coe, frobenius_norm_conjTranspose]; rfl

/-! ## The influence of one plaquette -/

/-- **The influence of one plaquette, for functions with a slope**: at most `τ` times the slope times the distance it moved. -/
def LipInfl {N : ℕ} (ω : PlaqWeight N) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ l : List (SUN N), l.length ≤ 5 → ∀ (a b : SUN N) (φ : SUN N → ℝ) (d : ℝ), 0 ≤ d →
    (∀ g g', |φ g - φ g'| ≤ d * gd g g') →
    |mean (sunHaar N) (fun g => ω.w (g * a) * (l.map fun s => ω.w (g * s)).prod) φ -
      mean (sunHaar N) (fun g => ω.w (g * b) * (l.map fun s => ω.w (g * s)).prod) φ| ≤ τ * d * gd a b

/-- **The influence of one plaquette, for bounded functions**: at most `c` times the oscillation times the distance it moved. -/
def OscInfl {N : ℕ} (ω : PlaqWeight N) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ l : List (SUN N), l.length ≤ 5 → ∀ (a b : SUN N) (φ : SUN N → ℝ) (M : ℝ), Continuous φ →
    (∀ g g', |φ g - φ g'| ≤ M) →
    |mean (sunHaar N) (fun g => ω.w (g * a) * (l.map fun s => ω.w (g * s)).prod) φ -
      mean (sunHaar N) (fun g => ω.w (g * b) * (l.map fun s => ω.w (g * s)).prod) φ| ≤ c * M * gd a b

/-! ## Smooth functions on the ball that holds the group -/

/-- The open ball of radius `√N + 1`: it holds the group and is kept by right multiplication by the group. -/
def Dom (N : ℕ) : Set (Mat N) := Metric.ball 0 (Real.sqrt N + 1)

theorem mem_dom {N : ℕ} {U : Mat N} : U ∈ Dom N ↔ ‖U‖ < Real.sqrt N + 1 := by simp [Dom]

theorem isOpen_dom (N : ℕ) : IsOpen (Dom N) := Metric.isOpen_ball

theorem convex_dom (N : ℕ) : Convex ℝ (Dom N) := convex_ball _ _

theorem coe_mem_dom {N : ℕ} (u : SUN N) : (u : Mat N) ∈ Dom N := by rw [mem_dom, norm_coe]; linarith

theorem mul_mem_dom {N : ℕ} {U : Mat N} (hU : U ∈ Dom N) (g : SUN N) : U * (g : Mat N) ∈ Dom N := by
  rw [mem_dom, norm_mul_unitary]; exact mem_dom.1 hU

/-- **A function with a bounded and Lipschitz derivative on the ball**: `f' U H` is the derivative at `U` in the direction `H`. -/
structure Smooth {N : ℕ} (f : Mat N → ℝ) (f' : Mat N → Mat N → ℝ) (M : ℝ) : Prop where
  add : ∀ U ∈ Dom N, ∀ H K, f' U (H + K) = f' U H + f' U K
  smul : ∀ U ∈ Dom N, ∀ (c : ℝ) (H : Mat N), f' U (c • H) = c * f' U H
  der : ∀ U ∈ Dom N, ∀ H, HasDerivAt (fun t : ℝ => f (U + t • H)) (f' U H) 0
  bd : ∀ U ∈ Dom N, ∀ H, |f' U H| ≤ M * ‖H‖
  lip : ∀ U ∈ Dom N, ∀ V ∈ Dom N, ∀ H, |f' U H - f' V H| ≤ M * ‖U - V‖ * ‖H‖

end RH.CurvatureGap

end
