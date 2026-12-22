import Vendor.Whole.Dec21.MyersPerryHole.KerrSchild

/-!
# Kerr–Schild metrics are Ricci-flat under the flat-space equations

`ricci_kerrSchild`: if `H, ψ, k` satisfy `VacuumData ε U H ψ k`, then every component of the Ricci tensor of
`diag(ε) + H k k` vanishes on `U`.

The Ricci tensor is `½ k_μ k_ν H (k·∂ψ + ψ ∂·k)` plus terms that cancel: the derivatives of the Christoffel symbols are
computed by commuting second derivatives, `k·∂(∂·k) = −Σ ∂_α k_β ∂_β k_α` is the geodesic equation differentiated
(`raychaudhuri`), and the product of the Christoffel symbols is `quadratic_term`.

On the proof path: Einstein's vacuum equation for the equal-spin metric, `RH.MPHole.mp_ricci`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ε : ι → ℝ} {U : Set (ι → ℝ)} {H ψ : (ι → ℝ) → ℝ} {k : ι → (ι → ℝ) → ℝ}

/-- The divergence `∂·k = Σ ε_α ∂_α k_α`. -/
noncomputable def dvg (ε : ι → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∑ α, ε α * pd α (k α) x

/-- `Σ ε_ρ ε_l (∂_ρ k_l)²`. -/
noncomputable def sqB (ε : ι → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∑ ρ, ∑ l, ε ρ * ε l * pd ρ (k l) x ^ 2

/-- `Σ ε_ρ ε_l ∂_ρ k_l ∂_l k_ρ`. -/
noncomputable def trB (ε : ι → ℝ) (k : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ ρ, ∑ l, ε ρ * ε l * (pd ρ (k l) x * pd l (k ρ) x)

namespace VacuumData

variable (D : VacuumData ε U H ψ k)
include D

theorem hB (α μ : ι) {x : ι → ℝ} (hx : x ∈ U) : HasPD (pd α (k μ)) (fun β => pd β (pd α (k μ)) x) x :=
  hasPD_of_differentiableAt (differentiableAt_pd (D.ck μ x hx) α)

theorem ha (α : ι) {x : ι → ℝ} (hx : x ∈ U) : HasPD (pd α H) (fun β => pd β (pd α H) x) x :=
  hasPD_of_differentiableAt (differentiableAt_pd (D.cH x hx) α)

theorem hdvg {x : ι → ℝ} (hx : x ∈ U) :
    HasPD (dvg ε k) (fun β => ∑ α, ε α * pd β (pd α (k α)) x) x :=
  HasPD.sum fun α _ => (D.hB α α hx).const_mul (ε α)

/-- `k·∂(∂·k) = −Σ ε ε ∂_ρ k_l ∂_l k_ρ` for a geodesic `k`. -/
theorem raychaudhuri {x : ι → ℝ} (hx : x ∈ U) : ∑ β, ε β * k β x * pd β (dvg ε k) x = -trB ε k x := by
  have h1 : ∀ μ, ∑ α, ε α * (pd μ (k α) x * pd α (k μ) x + k α x * pd μ (pd α (k μ)) x) = 0 := by
    intro μ
    have h : HasPD (fun y => ∑ α, ε α * (k α y * pd α (k μ) y))
        (fun i => ∑ α, ε α * (pd i (k α) x * pd α (k μ) x + k α x * pd i (pd α (k μ)) x)) x :=
      HasPD.sum fun α _ => ((D.hk α hx).mul (D.hB α μ hx)).const_mul (ε α)
    have h2 : (fun y => ∑ α, ε α * (k α y * pd α (k μ) y)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      rw [← D.geo y hy μ]
      exact Finset.sum_congr rfl fun α _ => by ring
    have h3 := h.pd μ
    rw [pd_congr h2, (hasPD_const 0).pd] at h3
    exact h3.symm
  have h2 : ∑ μ, ε μ * ∑ α, ε α * (pd μ (k α) x * pd α (k μ) x + k α x * pd μ (pd α (k μ)) x) = 0 :=
    Finset.sum_eq_zero fun μ _ => by rw [h1, mul_zero]
  have h3 : ∑ μ, ε μ * ∑ α, ε α * (pd μ (k α) x * pd α (k μ) x + k α x * pd μ (pd α (k μ)) x)
      = trB ε k x + ∑ β, ε β * k β x * pd β (dvg ε k) x := by
    have e : ∑ β, ε β * k β x * pd β (dvg ε k) x = ∑ μ, ∑ α, ε μ * (ε α * (k α x * pd μ (pd α (k μ)) x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [(D.hdvg hx).pd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [pd_comm (D.ck μ x hx) β μ]; ring
    rw [e]
    unfold trB
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  linarith

/-- The optical equation contracted: `H Σ ε ε (∂_ρ k_l)² = ψ ∂·k`. -/
theorem optical_trace {x : ι → ℝ} (hx : x ∈ U) : H x * sqB ε k x = ψ x * dvg ε k x := by
  have h1 : ∑ μ, ε μ * (2 * H x * ∑ α, ε α * (pd α (k μ) x * pd α (k μ) x))
      = ∑ μ, ε μ * (ψ x * (pd μ (k μ) x + pd μ (k μ) x)) :=
    Finset.sum_congr rfl fun μ _ => by rw [D.optical x hx]
  have h2 : ∑ μ, ε μ * (2 * H x * ∑ α, ε α * (pd α (k μ) x * pd α (k μ) x)) = 2 * (H x * sqB ε k x) := by
    unfold sqB
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  have h3 : ∑ μ, ε μ * (ψ x * (pd μ (k μ) x + pd μ (k μ) x)) = 2 * (ψ x * dvg ε k x) := by
    unfold dvg
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  linarith

theorem along_eq {x : ι → ℝ} (hx : x ∈ U) : along ε H k x = ψ x - H x * dvg ε k x := by
  have := D.divergence x hx
  unfold along dvg
  linarith

/-- The partial derivatives of `k·∂H`. -/
theorem hasPD_along {x : ι → ℝ} (hx : x ∈ U) :
    HasPD (along ε H k) (fun β => pd β ψ x - (pd β H x * dvg ε k x + H x * pd β (dvg ε k) x)) x := by
  have h := (hasPD_of_differentiableAt (D.cψ x hx)).sub
    ((D.hH hx).mul (hasPD_of_differentiableAt (D.hdvg hx).differentiableAt))
  refine h.congr_f ?_
  filter_upwards [D.isOpen.mem_nhds hx] with y hy
  exact D.along_eq hy

theorem hasPD_dh (α μ ν : ι) {x : ι → ℝ} (hx : x ∈ U) : HasPD (dh H k α μ ν) (fun β => pd β (dh H k α μ ν) x) x := by
  refine hasPD_of_differentiableAt ?_
  exact (((D.ha α hx).mul ((D.hk μ hx).mul (D.hk ν hx))).add
    ((D.hH hx).mul (((D.hB α μ hx).mul (D.hk ν hx)).add ((D.hk μ hx).mul (D.hB α ν hx))))).differentiableAt

theorem contDiffAt_metric {x : ι → ℝ} (hx : x ∈ U) (μ ν : ι) : ContDiffAt ℝ 2 (fun y => ks ε H k y μ ν) x :=
  contDiffAt_const.add ((D.cH x hx).mul ((D.ck μ x hx).mul (D.ck ν x hx)))

/-- `∂_β ∂_α h_{μν} = ∂_α ∂_β h_{μν}`. -/
theorem dh_comm {x : ι → ℝ} (hx : x ∈ U) (α β μ ν : ι) : pd β (dh H k α μ ν) x = pd α (dh H k β μ ν) x := by
  have h : ∀ γ, pd γ (fun y => ks ε H k y μ ν) =ᶠ[nhds x] dh H k γ μ ν := fun γ => by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact (D.hasPD_metric hy μ ν).pd γ
  rw [← pd_congr (h α), ← pd_congr (h β)]
  exact pd_comm (D.contDiffAt_metric hx μ ν) β α

/-- `Σ_ρ ε_ρ ∂_ρ h_{ρν} = ψ k_ν`. -/
theorem div_h {x : ι → ℝ} (hx : x ∈ U) (ν : ι) : ∑ ρ, ε ρ * dh H k ρ ρ ν x = ψ x * k ν x := by
  have h : ∑ ρ, ε ρ * dh H k ρ ρ ν x
      = (∑ α, ε α * k α x * pd α H x + H x * ∑ α, ε α * pd α (k α) x) * k ν x
        + H x * ∑ α, ε α * k α x * pd α (k ν) x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, add_mul]
    exact Finset.sum_congr rfl fun ρ _ => by unfold dh; ring
  rw [h, D.divergence x hx, D.geo x hx]; ring

/-- `Σ_ρ ε_ρ ∂_ρ ∂_ν h_{ρσ} = ∂_ν (ψ k_σ)`. -/
theorem first_term {x : ι → ℝ} (hx : x ∈ U) (ν σ : ι) :
    ∑ ρ, ε ρ * pd ρ (dh H k ν ρ σ) x = pd ν ψ x * k σ x + ψ x * pd ν (k σ) x := by
  have h1 : HasPD (fun y => ∑ ρ, ε ρ * dh H k ρ ρ σ y) (fun β => ∑ ρ, ε ρ * pd β (dh H k ρ ρ σ) x) x :=
    HasPD.sum fun ρ _ => (D.hasPD_dh ρ ρ σ hx).const_mul (ε ρ)
  have h2 : (fun y => ∑ ρ, ε ρ * dh H k ρ ρ σ y) =ᶠ[nhds x] fun y => ψ y * k σ y := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact D.div_h hy σ
  have h3 := h1.pd ν
  rw [pd_congr h2, ((hasPD_of_differentiableAt (D.cψ x hx)).mul (D.hk σ hx)).pd] at h3
  rw [h3]
  exact Finset.sum_congr rfl fun ρ _ => by rw [D.dh_comm hx ν ρ ρ σ]

/-- `□ h_{νσ} = ∂_ν (ψ k_σ) + ∂_σ (ψ k_ν)`. -/
theorem box_term {x : ι → ℝ} (hx : x ∈ U) (ν σ : ι) :
    ∑ ρ, ε ρ * pd ρ (dh H k ρ ν σ) x
      = pd ν ψ x * k σ x + ψ x * pd ν (k σ) x + (pd σ ψ x * k ν x + ψ x * pd σ (k ν) x) := by
  have h1 : ∀ ρ, pd ρ (dh H k ρ ν σ) x
      = pd ρ (pd ρ H) x * (k ν x * k σ x) + pd ρ H x * (pd ρ (k ν) x * k σ x + k ν x * pd ρ (k σ) x)
        + (pd ρ H x * (pd ρ (k ν) x * k σ x + k ν x * pd ρ (k σ) x)
          + H x * (pd ρ (pd ρ (k ν)) x * k σ x + pd ρ (k ν) x * pd ρ (k σ) x
            + (pd ρ (k ν) x * pd ρ (k σ) x + k ν x * pd ρ (pd ρ (k σ)) x))) := fun ρ =>
    (((D.ha ρ hx).mul ((D.hk ν hx).mul (D.hk σ hx))).add
      ((D.hH hx).mul (((D.hB ρ ν hx).mul (D.hk σ hx)).add ((D.hk ν hx).mul (D.hB ρ σ hx))))).pd ρ
  have h2 : ∑ ρ, ε ρ * pd ρ (dh H k ρ ν σ) x
      = (k ν x * k σ x) * (∑ α, ε α * pd α (pd α H) x)
        + k σ x * (∑ α, ε α * (2 * (pd α H x * pd α (k ν) x) + H x * pd α (pd α (k ν)) x))
        + k ν x * (∑ α, ε α * (2 * (pd α H x * pd α (k σ) x) + H x * pd α (pd α (k σ)) x))
        + 2 * H x * ∑ α, ε α * (pd α (k ν) x * pd α (k σ) x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [h1]; ring
  rw [h2, D.harmonic x hx, D.transport x hx, D.transport x hx, D.optical x hx]
  ring

/-- The divergence of `H (k·∂H) k_ρ k_ν k_σ`. -/
theorem cubic_term {x : ι → ℝ} (hx : x ∈ U) (ν σ : ι) :
    ∑ ρ, ε ρ * pd ρ (fun y => H y * along ε H k y * (k ρ y * (k ν y * k σ y))) x
      = (k ν x * k σ x) * (along ε H k x ^ 2 + H x * (∑ β, ε β * k β x * pd β ψ x) + H x ^ 2 * trB ε k x) := by
  have h1 : ∀ ρ, pd ρ (fun y => H y * along ε H k y * (k ρ y * (k ν y * k σ y))) x
      = (pd ρ H x * along ε H k x + H x * (pd ρ ψ x - (pd ρ H x * dvg ε k x + H x * pd ρ (dvg ε k) x)))
          * (k ρ x * (k ν x * k σ x))
        + H x * along ε H k x * (pd ρ (k ρ) x * (k ν x * k σ x)
          + k ρ x * (pd ρ (k ν) x * k σ x + k ν x * pd ρ (k σ) x)) := fun ρ =>
    (((D.hH hx).mul (D.hasPD_along hx)).mul ((D.hk ρ hx).mul ((D.hk ν hx).mul (D.hk σ hx)))).pd ρ
  have h2 : ∑ ρ, ε ρ * pd ρ (fun y => H y * along ε H k y * (k ρ y * (k ν y * k σ y))) x
      = (k ν x * k σ x) * ((along ε H k x - H x * dvg ε k x) * (∑ β, ε β * k β x * pd β H x)
            + H x * (∑ β, ε β * k β x * pd β ψ x) - H x ^ 2 * (∑ β, ε β * k β x * pd β (dvg ε k) x)
            + H x * along ε H k x * ∑ β, ε β * pd β (k β) x)
        + H x * along ε H k x * k σ x * (∑ β, ε β * k β x * pd β (k ν) x)
        + H x * along ε H k x * k ν x * (∑ β, ε β * k β x * pd β (k σ) x) := by
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [h1]; ring
  rw [h2, D.geo x hx, D.geo x hx, D.raychaudhuri hx, show ∑ β, ε β * k β x * pd β H x = along ε H k x from rfl,
    show ∑ β, ε β * pd β (k β) x = dvg ε k x from rfl]
  ring

/-- The derivative of a Christoffel symbol on `U`. -/
theorem pd_christoffel {x : ι → ℝ} (hx : x ∈ U) (ρ μ ν β : ι) :
    pd β (christoffel (ks ε H k) ρ μ ν) x
      = 1 / 2 * (ε ρ * (pd β (dh H k μ ρ ν) x + pd β (dh H k ν ρ μ) x - pd β (dh H k ρ μ ν) x
        + pd β (fun y => H y * along ε H k y * (k ρ y * (k μ y * k ν y))) x)) := by
  have hc := ((D.hH hx).mul (D.hasPD_along hx)).mul ((D.hk ρ hx).mul ((D.hk μ hx).mul (D.hk ν hx)))
  have h := (((((D.hasPD_dh μ ρ ν hx).add (D.hasPD_dh ν ρ μ hx)).sub (D.hasPD_dh ρ μ ν hx)).add
    (hasPD_of_differentiableAt hc.differentiableAt)).const_mul (ε ρ)).const_mul (1 / 2)
  have h2 : christoffel (ks ε H k) ρ μ ν =ᶠ[nhds x] fun y => 1 / 2 * (ε ρ * chr ε H k ρ μ ν y) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact D.christoffel_ks hy ρ μ ν
  rw [pd_congr h2]
  exact h.pd β

theorem hasPD_christoffel {x : ι → ℝ} (hx : x ∈ U) (ρ μ ν : ι) :
    HasPD (christoffel (ks ε H k) ρ μ ν) (fun β => pd β (christoffel (ks ε H k) ρ μ ν) x) x := by
  have hc := ((D.hH hx).mul (D.hasPD_along hx)).mul ((D.hk ρ hx).mul ((D.hk μ hx).mul (D.hk ν hx)))
  have h := (((((D.hasPD_dh μ ρ ν hx).add (D.hasPD_dh ν ρ μ hx)).sub (D.hasPD_dh ρ μ ν hx)).add
    (hasPD_of_differentiableAt hc.differentiableAt)).const_mul (ε ρ)).const_mul (1 / 2)
  have h2 : christoffel (ks ε H k) ρ μ ν =ᶠ[nhds x] fun y => 1 / 2 * (ε ρ * chr ε H k ρ μ ν y) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact D.christoffel_ks hy ρ μ ν
  exact hasPD_of_differentiableAt (h.congr_f h2).differentiableAt

/-- `Σ_ρ ∂_ν Γ^ρ_{ρσ} = 0`. -/
theorem pd_trace {x : ι → ℝ} (hx : x ∈ U) (σ ν : ι) : ∑ ρ, pd ν (christoffel (ks ε H k) ρ ρ σ) x = 0 := by
  have h1 : HasPD (fun y => ∑ ρ, christoffel (ks ε H k) ρ ρ σ y)
      (fun β => ∑ ρ, pd β (christoffel (ks ε H k) ρ ρ σ) x) x := HasPD.sum fun ρ _ => D.hasPD_christoffel hx ρ ρ σ
  have h2 : (fun y => ∑ ρ, christoffel (ks ε H k) ρ ρ σ y) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact D.christoffel_trace hy σ
  have h3 := h1.pd ν
  rw [pd_congr h2, (hasPD_const 0).pd] at h3
  exact h3.symm

/-- `Σ_ρ ∂_ρ Γ^ρ_{νσ}`: only the term along `k_ν k_σ` survives. -/
theorem pd_christoffel_sum {x : ι → ℝ} (hx : x ∈ U) (ν σ : ι) :
    ∑ ρ, pd ρ (christoffel (ks ε H k) ρ ν σ) x
      = 1 / 2 * ((k ν x * k σ x) *
        (along ε H k x ^ 2 + H x * (∑ β, ε β * k β x * pd β ψ x) + H x ^ 2 * trB ε k x)) := by
  have h : ∑ ρ, pd ρ (christoffel (ks ε H k) ρ ν σ) x
      = 1 / 2 * ((∑ ρ, ε ρ * pd ρ (dh H k ν ρ σ) x) + (∑ ρ, ε ρ * pd ρ (dh H k σ ρ ν) x)
        - (∑ ρ, ε ρ * pd ρ (dh H k ρ ν σ) x)
        + ∑ ρ, ε ρ * pd ρ (fun y => H y * along ε H k y * (k ρ y * (k ν y * k σ y))) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by rw [D.pd_christoffel hx]; ring
  rw [h, D.first_term hx, D.first_term hx, D.box_term hx, D.cubic_term hx]
  ring

/-- `Σ_ρ Σ_l Γ^ρ_{νl} Γ^l_{ρσ}`. -/
theorem christoffel_product {x : ι → ℝ} (hx : x ∈ U) (ν σ : ι) :
    ∑ ρ, ∑ l, christoffel (ks ε H k) ρ ν l x * christoffel (ks ε H k) l ρ σ x
      = 1 / 2 * (along ε H k x ^ 2 - H x ^ 2 * (sqB ε k x - trB ε k x)) * (k σ x * k ν x) := by
  have hq := quadratic_term ε (fun α => k α x) (fun α => pd α H x) (fun α μ => pd α (k μ) x) (H x) (D.null x hx)
    (fun l => D.geo x hx l) (fun l => D.null_deriv hx l) σ ν
  have h : ∑ ρ, ∑ l, christoffel (ks ε H k) ρ ν l x * christoffel (ks ε H k) l ρ σ x
      = 1 / 4 * (2 * (along ε H k x ^ 2 - H x ^ 2 * (sqB ε k x - trB ε k x)) * (k σ x * k ν x)) := by
    unfold along sqB trB
    rw [← hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [D.christoffel_ks hx, D.christoffel_ks hx]
    unfold chr dh along
    ring
  rw [h]; ring

end VacuumData

/-- **A Kerr–Schild metric with the flat-space equations of `VacuumData` is Ricci-flat.** -/
theorem ricci_kerrSchild (D : VacuumData ε U H ψ k) {x : ι → ℝ} (hx : x ∈ U) (σ ν : ι) :
    ricci (ks ε H k) σ ν x = 0 := by
  have h1 : ricci (ks ε H k) σ ν x
      = (∑ ρ, pd ρ (christoffel (ks ε H k) ρ ν σ) x) - (∑ ρ, pd ν (christoffel (ks ε H k) ρ ρ σ) x)
        + (∑ l, (∑ ρ, christoffel (ks ε H k) ρ ρ l x) * christoffel (ks ε H k) l ν σ x)
        - ∑ ρ, ∑ l, christoffel (ks ε H k) ρ ν l x * christoffel (ks ε H k) l ρ σ x := by
    unfold ricci riemann
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun l ρ => christoffel (ks ε H k) ρ ρ l x * christoffel (ks ε H k) l ν σ x)]
    ring
  have h5 : ∑ l, (∑ ρ, christoffel (ks ε H k) ρ ρ l x) * christoffel (ks ε H k) l ν σ x = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [D.christoffel_trace hx, zero_mul]
  rw [h1, D.pd_christoffel_sum hx, D.pd_trace hx, D.christoffel_product hx, h5]
  have h2 := D.optical_trace hx
  have h3 := D.conserved x hx
  have h4 : ∑ β, ε β * k β x * pd β ψ x = -(ψ x * dvg ε k x) := by unfold dvg; linarith
  rw [h4]
  linear_combination (1 / 2 * (k σ x * k ν x) * H x) * h2

end RH.MPHole
