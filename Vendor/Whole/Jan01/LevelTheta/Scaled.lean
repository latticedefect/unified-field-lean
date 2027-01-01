import Vendor.Whole.Jan01.LevelTheta.Reciprocity
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The scaled dual `√c L*`, and reciprocity for `L` itself

Tom, 2027-01-01: "Go on to step 4" (`dag/plans/2027-01-01_level_N_theta_plan.md`, 4b).

* **`scaled K s`**: `s K = {x : s⁻¹x ∈ K}` (Mathlib's `ZLattice.comap` by `x ↦ s⁻¹x`), a lattice with `Θ_{sK}(w) = Θ_K(s²w)`
  (`thetaSeries_scaled`). The tree's `Dec14/CdBalance/CdShtuka.scaleLattice` is the same on `ι → ℝ`.
* **`dualScaled_int`, `dualScaled_even`**: at level `N ∣ c` (every `w ∈ L*` has `cw ∈ L`, `c|w|² ∈ 2ℤ`), `√c L*` is integral
  and even.
* **`gauss_reciprocity_dual`**: `G^L_c(a, 0) = covol(√c L*)⁻¹ (ic²/a)^k G^{√c L*}_a(−1, 0)`, for `n = 2k`, `L` even and
  integral, `ad − bc = 1`, `a, c > 0`, at level `N ∣ c`: the Gauss sum to the modulus `c` of `L` is one to the modulus `a`
  of `√c L*`.
-/

set_option autoImplicit false

open Complex MeasureTheory Module Filter Topology
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- `x ↦ s⁻¹ x`. -/
noncomputable def scaleE (s : ℝ) (hs : s ≠ 0) : ℝⁿ ≃L[ℝ] ℝⁿ :=
  (LinearEquiv.smulOfNeZero ℝ ℝⁿ s⁻¹ (inv_ne_zero hs)).toContinuousLinearEquiv

theorem scaleE_apply (s : ℝ) (hs : s ≠ 0) (x : ℝⁿ) : scaleE s hs x = s⁻¹ • x := rfl

/-- `s K = {x : s⁻¹x ∈ K}`. -/
noncomputable abbrev scaled (K : Submodule ℤ ℝⁿ) (s : ℝ) (hs : s ≠ 0) : Submodule ℤ ℝⁿ :=
  ZLattice.comap ℝ K (scaleE s hs).toLinearMap

theorem mem_scaled (K : Submodule ℤ ℝⁿ) (s : ℝ) (hs : s ≠ 0) (x : ℝⁿ) : x ∈ scaled K s hs ↔ s⁻¹ • x ∈ K := Iff.rfl

/-- `K ≃ sK`, `x ↦ s x`. -/
noncomputable def scaledEquiv (K : Submodule ℤ ℝⁿ) (s : ℝ) (hs : s ≠ 0) : K ≃ scaled K s hs where
  toFun x := ⟨s • (x : ℝⁿ), by rw [mem_scaled, smul_smul, inv_mul_cancel₀ hs, one_smul]; exact x.2⟩
  invFun y := ⟨s⁻¹ • (y : ℝⁿ), y.2⟩
  left_inv x := by ext1; simp [smul_smul, inv_mul_cancel₀ hs]
  right_inv y := by ext1; simp [smul_smul, mul_inv_cancel₀ hs]

theorem thetaSeries_scaled (K : Submodule ℤ ℝⁿ) (s : ℝ) (hs : s ≠ 0) (w : ℂ) :
    thetaSeries (scaled K s hs) w = thetaSeries K ((s : ℂ) ^ 2 * w) := by
  unfold thetaSeries
  rw [← (scaledEquiv K s hs).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [thetaTerm, scaledEquiv, Equiv.coe_fn_mk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast
  ring_nf

theorem sqrt_ne (c : ℕ) [NeZero c] : Real.sqrt c ≠ 0 := by
  have : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  exact (Real.sqrt_pos.2 this).ne'

theorem sqrt_inv_sq (c : ℕ) [NeZero c] (x : ℝⁿ) : ‖x‖ ^ 2 = c * ‖(Real.sqrt c)⁻¹ • x‖ ^ 2 := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hc.le]
  field_simp

/-- At level `N ∣ c`, `√c L*` is integral. -/
theorem dualScaled_int (L : Submodule ℤ ℝⁿ) (c : ℕ) [NeZero c]
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (x y : scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)) : ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hx := x.2; have hy := y.2
  rw [mem_scaled] at hx hy
  obtain ⟨k, hk⟩ := (mem_dual_iff L _).1 hx _ (hlev _ hy).1
  refine ⟨k, ?_⟩
  rw [← hk, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have hs : Real.sqrt c ≠ 0 := sqrt_ne c
  have h2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have : (Real.sqrt c)⁻¹ * (c : ℝ) * (Real.sqrt c)⁻¹ = 1 := by
    have hs0 : Real.sqrt c ≠ 0 := sqrt_ne c
    field_simp; linarith [h2]
  linear_combination (-(inner ℝ (x : ℝⁿ) (y : ℝⁿ))) * this

/-- At level `N ∣ c`, `√c L*` is even. -/
theorem dualScaled_even (L : Submodule ℤ ℝⁿ) (c : ℕ) [NeZero c]
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (x : scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)) : ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k := by
  have hx := x.2
  rw [mem_scaled] at hx
  obtain ⟨k, hk⟩ := (hlev _ hx).2
  exact ⟨k, by rw [sqrt_inv_sq c (x : ℝⁿ), hk]⟩

/-- **Reciprocity for `L`**: `G^L_c(a, 0) = covol(√c L*)⁻¹ (ic²/a)^k G^{√c L*}_a(−1, 0)`. -/
theorem gauss_reciprocity_dual (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (k : ℕ) (hn : n = 2 * k) (a c : ℕ) [NeZero a] [NeZero c] (b d : ℤ) (hdet : (a : ℤ) * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k) :
    haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
    haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
    gaussSumL L c a 0 =
      (ZLattice.covolume (scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)) volume : ℂ)⁻¹ *
        (I * (c : ℂ) ^ 2 / a) ^ k * gaussSumL (scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)) a (-1) 0 := by
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  refine gauss_reciprocity L hint hev k hn a c b d hdet _ (dualScaled_int L c hlev) (dualScaled_even L c hlev) ?_
  intro w _
  rw [thetaSeries_scaled]
  congr 1
  have : ((Real.sqrt c : ℝ) : ℂ) ^ 2 = (c : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]; push_cast; rfl
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [this]; field_simp

end RH.LevelTheta
