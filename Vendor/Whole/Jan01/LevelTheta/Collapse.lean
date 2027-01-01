import Vendor.Whole.Jan01.LevelTheta.GaussSums
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The sum over `L*` collapses to `L`: `Θ_L(γτ) = covol⁻¹ (τ'/i)^{n/2} G_c(a, 0) Θ_L(τ)`

Tom, 2027-01-01: "Go on" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, step 5).

`CosetPoisson.theta_gamma` gives `Θ_L(γτ) = covol⁻¹ (τ'/i)^{n/2} ∑_{m ∈ L*} e^{πiτ'|m|²} G_c(a, m)`, `τ' = τ + d/c`.
When the level divides `c` (every `w ∈ L*` has `cw ∈ L` and `c|w|² ∈ 2ℤ`):

* **`dualLattice_dualLattice`**: `L** = L` (Mathlib's `dualSubmodule_dualSubmodule_of_basis`, as in the tree's
  `Dim24 … dualLattice_dualLattice_eq`, here in every dimension).
* **`gauss_zero_off`**: `G_c(a, m) = 0` for `m ∈ L* \ L` (G1 with a `w ∈ L*` having `⟨w, m⟩ ∉ ℤ`).
* **`theta_level`**: the sum collapses to `m ∈ L`, where G2 turns `e^{πiτ'|m|²} G_c(a, m)` into `e^{πiτ|m|²} G_c(a, 0)`:
  `Θ_L(γτ) = covol⁻¹ (τ'/i)^{n/2} G_c(a, 0) Θ_L(τ)`. What remains is the value of `G_c(a, 0)` (G3).
-/

set_option autoImplicit false

open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- `L** = L` for a full lattice in `ℝⁿ`. -/
theorem dualLattice_dualLattice (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] :
    DualLattice (DualLattice L) = L := by
  let bZ : Basis (Module.Free.ChooseBasisIndex ℤ L) ℤ L := Module.Free.chooseBasis ℤ L
  let bR : Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ ℝⁿ := bZ.ofZLatticeBasis ℝ L
  have hLspan : Submodule.span ℤ (Set.range bR) = L := by
    simpa using (bZ.ofZLatticeBasis_span (K := ℝ) (L := L))
  let B : LinearMap.BilinForm ℝ ℝⁿ := (innerₗ ℝⁿ : LinearMap.BilinForm ℝ ℝⁿ)
  have hB : LinearMap.BilinForm.Nondegenerate B := by
    simpa [B] using bilinFormOfRealInner_nondegenerate ℝⁿ
  have hSymm : B.IsSymm := ⟨fun x y => by simpa [B, innerₗ_apply_apply] using (real_inner_comm x y).symm⟩
  have hZspan := LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (R := ℤ) B hB hSymm bR
  simpa [DualLattice, hLspan, B] using hZspan

theorem mem_dual_iff (L : Submodule ℤ ℝⁿ) (x : ℝⁿ) :
    x ∈ DualLattice L ↔ ∀ y ∈ L, ∃ k : ℤ, inner ℝ x y = k := by
  simp only [DualLattice, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply,
    algebraMap_int_eq, eq_intCast]
  exact forall₂_congr fun _ _ => ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- `cexp (2πi t) = 1` only for `t ∈ ℤ`. -/
theorem exp_two_pi_eq_one {t : ℝ} (h : cexp (2 * Real.pi * I * (t : ℂ)) = 1) : ∃ k : ℤ, t = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : (t : ℂ) = k := by
    apply mul_left_cancel₀ hpi; rw [hk]; ring
  exact_mod_cast this

/-- For `m ∈ L* \ L`, with the level dividing `c`, `G_c(a, m) = 0`. -/
theorem gauss_zero_off (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a : ℤ)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (m : ℝⁿ) (hm : m ∈ DualLattice L) (hmL : m ∉ L) : gaussSumL L c a m = 0 := by
  rw [← dualLattice_dualLattice L, mem_dual_iff] at hmL
  push Not at hmL
  obtain ⟨w, hw, hwm⟩ := hmL
  have hm' : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) m = k := fun ℓ => by
    obtain ⟨k, hk⟩ := (mem_dual_iff L m).1 hm ℓ ℓ.2
    exact ⟨k, by rw [real_inner_comm]; exact hk⟩
  have hxw : ∀ x : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) w = k := fun x => by
    obtain ⟨k, hk⟩ := (mem_dual_iff L w).1 hw x x.2
    exact ⟨k, by rw [real_inner_comm]; exact hk⟩
  have h := gauss_vanish L hint hev c a m hm' w (hlev w hw).1 hxw (hlev w hw).2
  by_contra hG
  have h1 : cexp (2 * Real.pi * I * (inner ℝ w m : ℝ)) = 1 := by
    have := h.symm; field_simp at this; simpa using this
  obtain ⟨k, hk⟩ := exp_two_pi_eq_one h1
  exact hwm k (by rw [real_inner_comm]; exact hk)

/-- **Schoeneberg's transformation law at level `N | c`**: for `L` even and integral, `ad − bc = 1`, and every
`w ∈ L*` with `cw ∈ L`, `c|w|² ∈ 2ℤ`, `Θ_L(γτ) = covol⁻¹ ((τ + d/c)/i)^{n/2} G_c(a, 0) Θ_L(τ)`. -/
theorem theta_level (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (τ : ℂ) (hτ : 0 < τ.im) :
    thetaSeries L ((a * τ + b) / (c * τ + d)) =
      (1 / ZLattice.covolume L volume) * ((τ + d / c) / I) ^ ((n : ℂ) / 2) *
        (gaussSumL L c a 0 * thetaSeries L τ) := by
  rw [theta_gamma L hint hev a b d c hdet τ hτ]
  congr 1
  have hLD : ∀ ℓ ∈ L, ℓ ∈ DualLattice L := fun ℓ hℓ => (mem_dual_iff L ℓ).2 fun y hy =>
    hint ⟨ℓ, hℓ⟩ ⟨y, hy⟩
  let g : L → DualLattice L := fun ℓ => ⟨ℓ, hLD ℓ ℓ.2⟩
  have hg : Function.Injective g := fun x y h => Subtype.ext (congrArg (fun z : DualLattice L => (z : ℝⁿ)) h)
  set f : DualLattice L → ℂ := fun m =>
    cexp ((Real.pi : ℂ) * I * (τ + d / c) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m with hf
  have hsupp : Function.support f ⊆ Set.range g := by
    intro m hm
    by_cases hmL : (m : ℝⁿ) ∈ L
    · exact ⟨⟨m, hmL⟩, rfl⟩
    · exfalso; apply hm
      simp only [hf, gauss_zero_off L hint hev c a hlev m m.2 hmL, mul_zero]
  rw [← hg.tsum_eq hsupp, thetaSeries, ← tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  simp only [hf, g]
  rw [gauss_square L hint hev c a b d hdet ℓ, thetaTerm]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  field_simp
  ring

end RH.LevelTheta
