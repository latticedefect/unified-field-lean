import Vendor.Whole.Dec21.MyersPerryHole.Spacetime
import Vendor.Whole.Dec21.MyersPerryHole.KerrSchildAlgebra

/-!
# Kerr–Schild metrics `η + H k k`

`ks ε H k` is the metric `diag(ε) + H k_μ k_ν` with `ε_i = ±1`.

* `VacuumData ε U H ψ k`: on the open set `U`, `k` is null (`Σ ε k² = 0`) and geodesic (`Σ ε_α k_α ∂_α k_μ = 0`), and `H, ψ, k`
  satisfy five first- and second-order equations of flat space: `2H Σ ε ∂_α k_μ ∂_α k_ν = ψ (∂_μ k_ν + ∂_ν k_μ)`, `□H = 0`,
  `2 ∂H·∂k_μ + H □k_μ = ∂_μ ψ`, `k·∂H + H ∂·k = ψ`, `k·∂ψ + ψ ∂·k = 0`.
* `ks_inv`: the inverse metric is `diag(ε) − H k^ρ k^σ`.
* `christoffel_ks`: the Christoffel symbols of `ks ε H k` on `U`.

On the proof path: the first half of `RH.MPHole.ricci_kerrSchild`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Kerr–Schild metric `diag(ε) + H k_μ k_ν`. -/
def ks (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun μ ν => (if μ = ν then ε μ else 0) + H x * (k μ x * k ν x)

theorem ks_apply (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (μ ν : ι) :
    ks ε H k x μ ν = (if μ = ν then ε μ else 0) + H x * (k μ x * k ν x) := rfl

/-- The flat-space equations under which `diag(ε) + H k k` is Ricci-flat (`ricci_kerrSchild`). -/
structure VacuumData (ε : ι → ℝ) (U : Set (ι → ℝ)) (H ψ : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) : Prop where
  isOpen : IsOpen U
  sq : ∀ i, ε i * ε i = 1
  cH : ∀ x ∈ U, ContDiffAt ℝ 2 H x
  cψ : ∀ x ∈ U, DifferentiableAt ℝ ψ x
  ck : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 2 (k i) x
  null : ∀ x ∈ U, ∑ α, ε α * k α x * k α x = 0
  geo : ∀ x ∈ U, ∀ μ, ∑ α, ε α * k α x * pd α (k μ) x = 0
  optical : ∀ x ∈ U, ∀ μ ν, 2 * H x * ∑ α, ε α * (pd α (k μ) x * pd α (k ν) x) = ψ x * (pd μ (k ν) x + pd ν (k μ) x)
  harmonic : ∀ x ∈ U, ∑ α, ε α * pd α (pd α H) x = 0
  transport : ∀ x ∈ U, ∀ μ,
    ∑ α, ε α * (2 * (pd α H x * pd α (k μ) x) + H x * pd α (pd α (k μ)) x) = pd μ ψ x
  divergence : ∀ x ∈ U, ∑ α, ε α * k α x * pd α H x + H x * ∑ α, ε α * pd α (k α) x = ψ x
  conserved : ∀ x ∈ U, ∑ α, ε α * k α x * pd α ψ x + ψ x * ∑ α, ε α * pd α (k α) x = 0

/-- The partial derivative `∂_α (H k_μ k_ν)`, expanded. -/
noncomputable def dh (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (α μ ν : ι) (x : ι → ℝ) : ℝ :=
  pd α H x * (k μ x * k ν x) + H x * (pd α (k μ) x * k ν x + k μ x * pd α (k ν) x)

/-- `k·∂H = Σ ε_α k_α ∂_α H`. -/
noncomputable def along (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ α, ε α * k α x * pd α H x

/-- Twice the Christoffel symbol with its first index lowered and `ε_ρ` taken out. -/
noncomputable def chr (ε : ι → ℝ) (H : (ι → ℝ) → ℝ) (k : ι → (ι → ℝ) → ℝ) (ρ μ ν : ι) (x : ι → ℝ) : ℝ :=
  dh H k μ ρ ν x + dh H k ν ρ μ x - dh H k ρ μ ν x + H x * along ε H k x * (k ρ x * (k μ x * k ν x))

variable {ε : ι → ℝ} {U : Set (ι → ℝ)} {H ψ : (ι → ℝ) → ℝ} {k : ι → (ι → ℝ) → ℝ}

namespace VacuumData

variable (D : VacuumData ε U H ψ k)
include D

theorem hH {x : ι → ℝ} (hx : x ∈ U) : HasPD H (fun α => pd α H x) x :=
  hasPD_of_differentiableAt ((D.cH x hx).differentiableAt (by norm_num))

theorem hk (μ : ι) {x : ι → ℝ} (hx : x ∈ U) : HasPD (k μ) (fun α => pd α (k μ) x) x :=
  hasPD_of_differentiableAt ((D.ck μ x hx).differentiableAt (by norm_num))

/-- `Σ ε_α k_α ∂_μ k_α = 0`: `k` is null everywhere. -/
theorem null_deriv {x : ι → ℝ} (hx : x ∈ U) (μ : ι) : ∑ α, ε α * k α x * pd μ (k α) x = 0 := by
  have h1 : HasPD (fun y => ∑ α, ε α * (k α y * k α y))
      (fun i => ∑ α, ε α * (pd i (k α) x * k α x + k α x * pd i (k α) x)) x :=
    HasPD.sum fun α _ => ((D.hk α hx).mul (D.hk α hx)).const_mul (ε α)
  have h2 : (fun y => ∑ α, ε α * (k α y * k α y)) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [← D.null y hy]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h3 := h1.pd μ
  rw [pd_congr h2, (hasPD_const 0).pd] at h3
  have h4 : ∑ α, ε α * (pd μ (k α) x * k α x + k α x * pd μ (k α) x) = 2 * ∑ α, ε α * k α x * pd μ (k α) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
  linarith

theorem hasPD_metric {x : ι → ℝ} (hx : x ∈ U) (μ ν : ι) :
    HasPD (fun y => ks ε H k y μ ν) (fun α => dh H k α μ ν x) x := by
  have h := (hasPD_const (if μ = ν then ε μ else 0)).add ((D.hH hx).mul ((D.hk μ hx).mul (D.hk ν hx)))
  exact h.congr_d fun i => by unfold dh; ring

/-- The inverse of a Kerr–Schild metric is `diag(ε) − H k^ρ k^σ`, `k^ρ = ε_ρ k_ρ`. -/
theorem ks_inv {x : ι → ℝ} (hx : x ∈ U) (ρ σ : ι) :
    (ks ε H k x)⁻¹ ρ σ = (if ρ = σ then ε ρ else 0) - H x * (ε ρ * k ρ x) * (ε σ * k σ x) := by
  have key : ks ε H k x * (Matrix.of fun ρ σ => (if ρ = σ then ε ρ else 0) - H x * (ε ρ * k ρ x) * (ε σ * k σ x)) = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hs : ∑ j, ks ε H k x μ j * ((Matrix.of fun ρ σ => (if ρ = σ then ε ρ else 0)
          - H x * (ε ρ * k ρ x) * (ε σ * k σ x)) j ν)
        = (∑ j, (if μ = j then ε μ else 0) * (if j = ν then ε j else 0))
          - H x * (ε ν * k ν x) * (∑ j, (if μ = j then ε μ else 0) * (ε j * k j x))
          + H x * k μ x * (∑ j, k j x * (if j = ν then ε j else 0))
          - H x * H x * k μ x * (ε ν * k ν x) * ∑ j, ε j * k j x * k j x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ks_apply, Matrix.of_apply]; ring
    rw [hs, D.null x hx]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := D.sq μ
    split_ifs with h
    · subst h; linear_combination (1 - H x * (ε μ * k μ x) * k μ x) * this
    · linear_combination (-(H x * (ε ν * k ν x) * k μ x)) * this
  rw [Matrix.inv_eq_right_inv key, Matrix.of_apply]

theorem sum_dh_first {x : ι → ℝ} (hx : x ∈ U) (μ ν : ι) : ∑ σ, ε σ * k σ x * dh H k μ σ ν x = 0 := by
  have : ∑ σ, ε σ * k σ x * dh H k μ σ ν x
      = (pd μ H x * k ν x + H x * pd μ (k ν) x) * (∑ σ, ε σ * k σ x * k σ x)
        + H x * k ν x * ∑ σ, ε σ * k σ x * pd μ (k σ) x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by unfold dh; ring
  rw [this, D.null x hx, D.null_deriv hx]; ring

theorem sum_dh_along {x : ι → ℝ} (hx : x ∈ U) (μ ν : ι) :
    ∑ σ, ε σ * k σ x * dh H k σ μ ν x = along ε H k x * (k μ x * k ν x) := by
  have : ∑ σ, ε σ * k σ x * dh H k σ μ ν x
      = (∑ σ, ε σ * k σ x * pd σ H x) * (k μ x * k ν x)
        + H x * k ν x * (∑ σ, ε σ * k σ x * pd σ (k μ) x) + H x * k μ x * ∑ σ, ε σ * k σ x * pd σ (k ν) x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by unfold dh; ring
  rw [this, D.geo x hx, D.geo x hx]; unfold along; ring

/-- **The Christoffel symbols of a Kerr–Schild metric**:
`Γ^ρ_{μν} = ½ ε_ρ (∂_μ h_{ρν} + ∂_ν h_{ρμ} − ∂_ρ h_{μν} + H (k·∂H) k_ρ k_μ k_ν)`, `h = H k k`. -/
theorem christoffel_ks {x : ι → ℝ} (hx : x ∈ U) (ρ μ ν : ι) :
    christoffel (ks ε H k) ρ μ ν x = 1 / 2 * (ε ρ * chr ε H k ρ μ ν x) := by
  unfold christoffel
  congr 1
  have h1 : ∀ σ, (ks ε H k x)⁻¹ ρ σ * (pd μ (fun y => ks ε H k y σ ν) x + pd ν (fun y => ks ε H k y σ μ) x
        - pd σ (fun y => ks ε H k y μ ν) x)
      = (if ρ = σ then ε ρ else 0) * (dh H k μ σ ν x + dh H k ν σ μ x - dh H k σ μ ν x)
        - H x * (ε ρ * k ρ x) * (ε σ * k σ x * dh H k μ σ ν x + ε σ * k σ x * dh H k ν σ μ x
          - ε σ * k σ x * dh H k σ μ ν x) := by
    intro σ
    rw [D.ks_inv hx, (D.hasPD_metric hx σ ν).pd, (D.hasPD_metric hx σ μ).pd, (D.hasPD_metric hx μ ν).pd]
    ring
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, D.sum_dh_first hx, D.sum_dh_first hx, D.sum_dh_along hx]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold chr
  ring

/-- The trace `Σ_ρ Γ^ρ_{ρμ}` vanishes: the determinant of the metric is constant. -/
theorem christoffel_trace {x : ι → ℝ} (hx : x ∈ U) (μ : ι) : ∑ ρ, christoffel (ks ε H k) ρ ρ μ x = 0 := by
  have h1 : ∀ ρ, christoffel (ks ε H k) ρ ρ μ x
      = 1 / 2 * (pd μ H x + H x * along ε H k x * k μ x) * (ε ρ * k ρ x * k ρ x)
        + H x * (ε ρ * k ρ x * pd μ (k ρ) x) := by
    intro ρ
    rw [D.christoffel_ks hx]
    unfold chr dh
    ring
  rw [Finset.sum_congr rfl fun ρ _ => h1 ρ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, D.null x hx,
    D.null_deriv hx]
  ring

end VacuumData

end RH.MPHole
