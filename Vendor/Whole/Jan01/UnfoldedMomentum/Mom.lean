import Vendor.Whole.Dec31.UnfoldedOnly.Snap
import Vendor.Whole.Dec30.EinsteinLimit.VacMom

/-!
# The momentum of a state of the lattice relabelled together, and one square

Tom, 2027-01-01: "go after the momentum constraint across the walls". First file. The momentum of the table, `EinsteinLimit.momQ`, for the lattice whose points carry one common set of labels (`HU`, `QU`).

* `stepU i b`: the component of the step from the point `i` to the next, times the state. `sum_stepU`: its two components have together the norm of the bond.
* **`momU`**: the current along the steps, `∑ Im ⟨step · u, ∇u⟩`. Nothing in it chooses a copy of the table: step and gradient turn together under a common relabelling.
* **`square`**: for numbers `λ, μ` and any vectors `x`, `λ² · kinetic + μ² · bonds + λμ · momentum ≥ λ ħ ∑ Im ⟨x, ∇u⟩ + μ ∑ Re ⟨step u, x⟩ − (a/2) ∑ ‖x‖²`, `a = L/(n + 1)`.

The completed square is the one of the table (`EinsteinLimit.bond_square`, `EinsteinLimit.kin_ge`), with both parts in one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.RootIILimit (dB continuous_dB dB_near)
open RH.GravityLaw.EinsteinLimit (dens₀ abs_dB_self_le)

open scoped Topology InnerProductSpace ComplexConjugate

variable {N : ℕ}

/-- The component of the step from the point `i` to the next one. -/
def stp (i : Fin (N + 1)) (b : Bool) (z : Cf N) : ℝ := -(1 / 2) * dB i i (dir b) z

theorem continuous_stp (i : Fin (N + 1)) (b : Bool) : Continuous (stp (N := N) i b) := continuous_const.mul (continuous_dB i i _)

theorem dir_or (b : Bool) : dir b = 1 ∨ dir b = Complex.I := by cases b <;> simp [dir]

theorem abs_stp_le (i : Fin (N + 1)) (b : Bool) (z : Cf N) : |stp i b z| ≤ gap i z := by
  have h := abs_dB_self_le i (dir b) (dir_or b) z
  rw [stp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- The two components of the step have the length of the bond. -/
theorem sum_stp_sq (i : Fin (N + 1)) (z : Cf N) : ∑ b, stp i b z ^ 2 = gap i z ^ 2 := by
  rw [Fintype.sum_bool]
  by_cases hj : finRotate (N + 1) i = i
  · have h0 : gap i z = 0 := by rw [gap, hj, dist_self]
    have a : ∀ b, stp i b z = 0 := fun b => abs_nonpos_iff.1 ((abs_stp_le i b z).trans h0.le)
    rw [a, a, h0]; norm_num
  · have h := dB_near hj (Or.inl rfl) z
    have e1 : stp i true z = -(1 / 2) * dB i i 1 z := rfl
    have e2 : stp i false z = -(1 / 2) * dB i i Complex.I z := rfl
    rw [e1, e2]; linear_combination h / 4

theorem memLp_stp (i : Fin (N + 1)) (b : Bool) (u : QU N 1) : MemLp (fun z => (stp i b z : ℂ) * embU N 1 u z) 2 (muU N) := by
  refine MemLp.of_le (g := (gapC N i u : Cf N → ℂ)) (Lp.memLp _) ((Complex.continuous_ofReal.comp (continuous_stp i b)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [gapC_ae i u] with z hz
  rw [hz, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ gap i z from dist_nonneg)]
  exact mul_le_mul_of_nonneg_right (abs_stp_le i b z) (norm_nonneg _)

/-- **The step times the state**, from the form domain. -/
def stepU (i : Fin (N + 1)) (b : Bool) : QU N 1 →L[ℂ] HU N :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_stp i b u).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (embU N 1 p) (embU N 1 q)] with z h
        rw [map_add, h, Pi.add_apply, Pi.add_apply]; ring
      map_smul' := fun a q => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a (embU N 1 q)] with z h
        rw [map_smul, h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring } 1 fun u => by
    have h1 : ‖(memLp_stp i b u).toLp _‖ ≤ ‖gapC N i u‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_stp i b u).coeFn_toLp, gapC_ae i u] with z a c
      rw [a, c, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ gap i z from dist_nonneg)]
      exact mul_le_mul_of_nonneg_right (abs_stp_le i b z) (norm_nonneg _)
    have h2 : ‖gapC N i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_parts]
      have a := Finset.single_le_sum (f := fun i => ‖gapC N i u‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      have c : 0 ≤ ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have d := sq_nonneg ‖embU N 1 u‖
      linarith
    rw [one_mul]; exact h1.trans (le_of_sq_le_sq h2 (norm_nonneg _))

theorem stepU_ae (i : Fin (N + 1)) (b : Bool) (u : QU N 1) : (stepU i b u : Cf N → ℂ) =ᵐ[muU N] fun z => (stp i b z : ℂ) * embU N 1 u z := (memLp_stp i b u).coeFn_toLp

theorem sq_ae {x : HU N} {f : Cf N → ℂ} (h : (x : Cf N → ℂ) =ᵐ[muU N] f) : Integrable (fun z => ‖f z‖ ^ 2) (muU N) ∧ ‖x‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂muU N :=
  ⟨(integrable_sq x).congr (h.mono fun z hz => by simp only [hz]), norm_sq_ae h⟩

/-- **The two components together have the norm of the bond.** -/
theorem sum_stepU (i : Fin (N + 1)) (u : QU N 1) : ∑ b, ‖stepU i b u‖ ^ 2 = ‖gapC N i u‖ ^ 2 := by
  rw [Fintype.sum_bool, (sq_ae (stepU_ae i true u)).2, (sq_ae (stepU_ae i false u)).2, (sq_ae (gapC_ae i u)).2, ← integral_add (sq_ae (stepU_ae i true u)).1 (sq_ae (stepU_ae i false u)).1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := sum_stp_sq i z
  rw [Fintype.sum_bool] at h
  simp only [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← h]; ring

/-- **The momentum of a state**: the current along the steps from each point to the next, for the points relabelled together. In the units of the classical lattice it is `ħ (n + 1)/L · momU`. -/
def momU (u : QU N 1) : ℝ := ∑ i, ∑ b, (⟪stepU i b u, gradU i b u⟫_ℂ).im

theorem continuous_momU : Continuous (momU (N := N)) := by
  unfold momU
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => Complex.continuous_im.comp ((stepU i b).continuous.inner (gradU i b).continuous)

theorem momU_smul (c : ℂ) (hc : ‖c‖ = 1) (u : QU N 1) : momU (c • u) = momU u := by
  unfold momU
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]; simp

/-- One square. -/
theorem sq_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (α β : ℝ) (g s x : H) :
    2 * α * (⟪x, g⟫_ℂ).im + 2 * β * (⟪s, x⟫_ℂ).re - ‖x‖ ^ 2 ≤ α ^ 2 * ‖g‖ ^ 2 + β ^ 2 * ‖s‖ ^ 2 + 2 * α * β * (⟪s, g⟫_ℂ).im := by
  have h0 := sq_nonneg ‖(-(α : ℂ) * Complex.I) • g + ((β : ℂ) • s - x)‖
  have h1 := norm_add_sq (𝕜 := ℂ) ((-(α : ℂ) * Complex.I) • g) ((β : ℂ) • s - x)
  have h2 := norm_sub_sq (𝕜 := ℂ) ((β : ℂ) • s) x
  have e1 : ‖(-(α : ℂ) * Complex.I) • g‖ ^ 2 = α ^ 2 * ‖g‖ ^ 2 := by rw [norm_smul, mul_pow]; simp
  have e2 : ‖(β : ℂ) • s‖ ^ 2 = β ^ 2 * ‖s‖ ^ 2 := by rw [norm_smul, mul_pow]; simp
  have e3 : RCLike.re ⟪(β : ℂ) • s, x⟫_ℂ = β * (⟪s, x⟫_ℂ).re := by rw [inner_smul_left, Complex.conj_ofReal]; exact Complex.re_ofReal_mul _ _
  have e4 : RCLike.re ⟪(-(α : ℂ) * Complex.I) • g, (β : ℂ) • s - x⟫_ℂ = α * β * (⟪s, g⟫_ℂ).im - α * (⟪x, g⟫_ℂ).im := by
    have k : ∀ y : H, (⟪g, y⟫_ℂ).im = -(⟪y, g⟫_ℂ).im := fun y => by rw [← inner_conj_symm g y, Complex.conj_im]
    rw [inner_smul_left, inner_sub_right, inner_smul_right]
    show Complex.re _ = _
    simp [k]; ring
  rw [h1, h2, e1, e2, e3, e4] at h0
  linarith

/-- **The square**, in the units of the classical lattice. -/
theorem square {L ħ : ℝ} (hL : 0 < L) {n : ℕ} (lam μ : ℝ) (u : QU n 1) (x : Fin (n + 1) → Bool → HU n) :
    lam * (ħ * ∑ i, ∑ b, (⟪x i b, gradU i b u⟫_ℂ).im) + μ * ∑ i, ∑ b, (⟪stepU i b u, x i b⟫_ℂ).re - L / ((n : ℝ) + 1) / 2 * ∑ i, ∑ b, ‖x i b‖ ^ 2 ≤
      lam ^ 2 * (kap L ħ n * ∑ i, ∑ b, ‖gradU i b u‖ ^ 2) + μ ^ 2 * (dens₀ L n * ∑ i, ‖gapC n i u‖ ^ 2) + lam * μ * (ħ * (((n : ℝ) + 1) / L) * momU u) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    sq_hilbert (lam * ħ * (((n : ℝ) + 1) / L)) (μ * (((n : ℝ) + 1) / L)) (gradU i b u) (stepU i b u) (x i b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_stepU] at h
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ L / ((n : ℝ) + 1) / 2 by positivity)
  rw [momU]
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · field_simp
  · rw [kap, dens₀]; field_simp

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.square
