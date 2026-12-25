import Vendor.Whole.Dec25.WaveEdge.OffReal
import Vendor.Whole.Dec22.HartnollAdelic.SymSqCompleted
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Landau's product is entire when `Λ(3/2) = 0`

For an odd Hecke wave, with `ν = s − ½`:

* `edgeL ψ s C₁ u = Λ(u + ½)/edgeG(u + ½)` is entire (`differentiable_edgeL`): `Λ` is entire (`wave_L_inputs`) and
  `1/edgeG` is a constant times `(2π)^{z+½} 2^{−(z−½)} Γ((z+½+ν)/2)⁻¹ Γ((z+½−ν)/2)⁻¹` (`differentiable_edgeG_inv`). On
  `Re u > 1` it is the wave's Dirichlet series `L(u)` (`HeckeWave.euler_one`, `edgeG_ne_zero`).
* `edgeZ h c u = 2 R(u) Γ_ℝ(u)⁻² Γ_ℝ(u + 2ν)⁻¹ Γ_ℝ(u − 2ν)⁻¹/c`, with `R = HeckeWave.rsR` the continued Rankin–Selberg
  integral: holomorphic off `0`, `1` (`HeckeWave.differentiableAt_rsR`), with `(u − 1) R(u)` and `u R(u)` convergent
  (`HeckeWave.rsR_residue_one`, `HeckeWave.rsR_residue_zero`) and `Γ_ℝ(·)⁻¹` entire with a zero at `0`
  (`differentiable_Gammaℝ_inv`, `gR_zero`).
* `exists_landau_entire`: if `Λ(3/2) = 0`, i.e. `L̃(1) = 0`, then `ζ(u) L̃(u)² Z̃(u)` agrees off `{0, 1}` with an entire
  function: at `1` the two simple poles of `ζ` and `R` meet the double zero of `L̃²`, at `0` the simple pole of `R` meets the
  zero of `Γ_ℝ(u)⁻¹` (`differentiable_update_two`, the removable singularity theorem at two points).

What was in the tree, used here by name: `wave_L_inputs`, `edgeG`, `HeckeWave.rsR` with `differentiableAt_rsR`,
`rsR_residue_one`, `rsR_residue_zero`; Mathlib's `riemannZeta_residue_one`, `differentiable_Gammaℝ_inv`,
`Complex.differentiable_one_div_Gamma`, `differentiableOn_compl_singleton_and_continuousAt_iff`.

What is not here: the identification of `Z̃` with `ζ(2u) ∑ b(n)² n^{−u}` and the contradiction (`RealPoint.lean`).

On the proof path: the analytic input of Landau's argument for `Λ(3/2) ≠ 0`, `RH.GravityLaw.Root.WaveEdge` at its real point.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology Function

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **Removable singularities at two points.** -/
theorem differentiable_update_two {f : ℂ → ℂ} {a b la lb : ℂ} (hab : a ≠ b)
    (hd : ∀ u, u ≠ a → u ≠ b → DifferentiableAt ℂ f u)
    (ha : Tendsto f (𝓝[≠] a) (𝓝 la)) (hb : Tendsto f (𝓝[≠] b) (𝓝 lb)) :
    Differentiable ℂ (update (update f a la) b lb) := by
  have hF₁ : ∀ u, u ≠ a → update f a la =ᶠ[𝓝 u] f := fun u hu => by
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact update_of_ne hv _ _
  have hF : ∀ u, u ≠ b → update (update f a la) b lb =ᶠ[𝓝 u] update f a la := fun u hu => by
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact update_of_ne hv _ _
  have hF₁a : DifferentiableAt ℂ (update f a la) a := by
    have hS : {u : ℂ | u ≠ b} ∈ 𝓝 a := isOpen_ne.mem_nhds hab
    have hon : DifferentiableOn ℂ (update f a la) {u : ℂ | u ≠ b} := by
      refine (differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨fun u hu => ?_, ?_⟩
      · have hua : u ≠ a := hu.2
        have hub : u ≠ b := hu.1
        exact ((hd u hua hub).congr_of_eventuallyEq (hF₁ u hua)).differentiableWithinAt
      · rw [continuousAt_update_same]
        exact ha
    exact hon.differentiableAt hS
  have hF₁b : Tendsto (update f a la) (𝓝[≠] b) (𝓝 lb) :=
    hb.congr' ((hF₁ b hab.symm).symm.filter_mono nhdsWithin_le_nhds)
  intro u
  by_cases hub : u = b
  · subst hub
    have hS : {v : ℂ | v ≠ a} ∈ 𝓝 u := isOpen_ne.mem_nhds (Ne.symm hab)
    have hon : DifferentiableOn ℂ (update (update f a la) u lb) {v : ℂ | v ≠ a} := by
      refine (differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨fun v hv => ?_, ?_⟩
      · have hva : v ≠ a := hv.1
        have hvb : v ≠ u := hv.2
        exact (((hd v hva hvb).congr_of_eventuallyEq (hF₁ v hva)).congr_of_eventuallyEq
          (hF v hvb)).differentiableWithinAt
      · rw [continuousAt_update_same]
        exact hF₁b
    exact hon.differentiableAt hS
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ (hF u hub)
    by_cases hua : u = a
    · subst hua
      exact hF₁a
    · exact (hd u hua hub).congr_of_eventuallyEq (hF₁ u hua)

/-! ## 1. The wave's `L`-function -/

/-- `L̃(u) = Λ(u + ½)/edgeG(u + ½)`, the entire continuation of the wave's Dirichlet series. -/
noncomputable def edgeL (ψ : ℂ → ℂ) (s C₁ u : ℂ) : ℂ := mellin (gx ψ) (u + 1 / 2) * (edgeG s C₁ (u + 1 / 2))⁻¹

/-- `1/edgeG` is entire. -/
theorem differentiable_edgeG_inv (s C₁ : ℂ) : Differentiable ℂ fun z => (edgeG s C₁ z)⁻¹ := by
  have hΓ : Differentiable ℂ fun w : ℂ => (Complex.Gamma w)⁻¹ := Complex.differentiable_one_div_Gamma
  have e : (fun z => (edgeG s C₁ z)⁻¹) = fun z => (4 * (Real.pi : ℂ) * I * C₁)⁻¹ *
      (((2 * Real.pi : ℝ) : ℂ) ^ (z + 1 / 2) * ((2 : ℂ) ^ (-(z + 1 / 2 - 1)) *
        (Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2))⁻¹ * (Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2))⁻¹)) := by
    funext z
    simp only [edgeG, besselMellin, mul_inv, Complex.cpow_neg, inv_inv]
    ring
  rw [e]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have d1 : Differentiable ℂ fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (z + 1 / 2) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl h2pi)
  have d2 : Differentiable ℂ fun z : ℂ => (2 : ℂ) ^ (-(z + 1 / 2 - 1)) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl two_ne_zero)
  have d3 : Differentiable ℂ fun z : ℂ => (Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2))⁻¹ :=
    hΓ.comp (by fun_prop)
  have d4 : Differentiable ℂ fun z : ℂ => (Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2))⁻¹ :=
    hΓ.comp (by fun_prop)
  exact (differentiable_const _).mul (d1.mul ((d2.mul d3).mul d4))

/-- **`L̃` is entire.** -/
theorem differentiable_edgeL (h : HeckeWave ψ s lam) (C₁ : ℂ) : Differentiable ℂ (edgeL ψ s C₁) := by
  have h1 : Differentiable ℂ fun u : ℂ => mellin (gx ψ) (u + 1 / 2) := fun u =>
    DifferentiableAt.comp (g := mellin (gx ψ)) (f := fun u : ℂ => u + 1 / 2) u ((wave_L_inputs h).1 (u + 1 / 2))
      (differentiableAt_id.add_const _)
  have h2 : Differentiable ℂ fun u : ℂ => (edgeG s C₁ (u + 1 / 2))⁻¹ :=
    (differentiable_edgeG_inv s C₁).comp (differentiable_id.add_const _)
  exact h1.mul h2

/-! ## 2. The Rankin–Selberg side -/

/-- `Γ_ℝ(u)⁻¹ Γ_ℝ(u)⁻¹ Γ_ℝ(u + 2ν)⁻¹ Γ_ℝ(u − 2ν)⁻¹`. -/
noncomputable def gR (ν u : ℂ) : ℂ :=
  (Gammaℝ u)⁻¹ * (Gammaℝ u)⁻¹ * (Gammaℝ (u + 2 * ν))⁻¹ * (Gammaℝ (u - 2 * ν))⁻¹

theorem differentiable_gR (ν : ℂ) : Differentiable ℂ (gR ν) := by
  have h := differentiable_Gammaℝ_inv
  have h2 : Differentiable ℂ fun u : ℂ => (Gammaℝ (u + 2 * ν))⁻¹ := h.comp (differentiable_id.add_const _)
  have h3 : Differentiable ℂ fun u : ℂ => (Gammaℝ (u - 2 * ν))⁻¹ := h.comp (differentiable_id.sub_const _)
  exact ((h.mul h).mul h2).mul h3

theorem gR_zero (ν : ℂ) : gR ν 0 = 0 := by
  simp [gR, Gammaℝ_def, Complex.Gamma_zero]

/-- `Z̃(u) = 2 R(u) Γ_ℝ(u)⁻² Γ_ℝ(u + 2ν)⁻¹ Γ_ℝ(u − 2ν)⁻¹/c`. -/
noncomputable def edgeZ (h : HeckeWave ψ s lam) (c u : ℂ) : ℂ := 2 * h.rsR u * gR (s - 1 / 2) u / c

/-! ## 3. The entire product -/

/-- **Landau's product is entire.** If `Λ(3/2) = 0`, then `ζ(u) L̃(u)² Z̃(u)` agrees at every `u ∉ {0, 1}` with an entire
function. -/
theorem exists_landau_entire (h : HeckeWave ψ s lam) (C₁ c : ℂ) (h0 : mellin (gx ψ) (3 / 2) = 0) :
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧
      ∀ u : ℂ, u ≠ 0 → u ≠ 1 → D u = riemannZeta u * edgeL ψ s C₁ u ^ 2 * edgeZ h c u := by
  set f : ℂ → ℂ := fun u => riemannZeta u * edgeL ψ s C₁ u ^ 2 * edgeZ h c u with hf
  have hL := differentiable_edgeL h C₁
  have hgR := differentiable_gR (s - 1 / 2)
  have hd : ∀ u, u ≠ 1 → u ≠ 0 → DifferentiableAt ℂ f u := fun u h1 h0' =>
    ((differentiableAt_riemannZeta h1).mul ((hL u).pow 2)).mul
      ((((differentiableAt_const (2 : ℂ)).mul (h.differentiableAt_rsR h0' h1)).mul (hgR u)).div_const c)
  have hL1 : edgeL ψ s C₁ 1 = 0 := by
    simp only [edgeL]
    rw [show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num, h0, zero_mul]
  -- the limit at `1`
  have T1 : Tendsto f (𝓝[≠] 1)
      (𝓝 (1 * deriv (edgeL ψ s C₁) 1 ^ 2 * (2 * ((rsM ψ : ℂ) / 2) * gR (s - 1 / 2) 1 / c))) := by
    have tz := riemannZeta_residue_one
    have tl : Tendsto (slope (edgeL ψ s C₁) 1) (𝓝[≠] 1) (𝓝 (deriv (edgeL ψ s C₁) 1)) :=
      (hL 1).hasDerivAt.tendsto_slope
    have tr := h.rsR_residue_one
    have tg : Tendsto (gR (s - 1 / 2)) (𝓝[≠] 1) (𝓝 (gR (s - 1 / 2) 1)) :=
      (hgR 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ((tz.mul (tl.pow 2)).mul (((tendsto_const_nhds.mul tr).mul tg).div_const c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 hu
    have ht : (u - 1) * (u - 1)⁻¹ = 1 := mul_inv_cancel₀ hu1
    simp only [hf, edgeZ, slope_def_field, hL1, sub_zero]
    linear_combination (riemannZeta u * edgeL ψ s C₁ u ^ 2 * (2 * h.rsR u * gR (s - 1 / 2) u / c)) *
      ((u - 1) * (u - 1)⁻¹ + 1) * ht
  -- the limit at `0`
  have T0 : Tendsto f (𝓝[≠] 0)
      (𝓝 (riemannZeta 0 * edgeL ψ s C₁ 0 ^ 2 * (2 * (-(rsM ψ : ℂ) / 2) * deriv (gR (s - 1 / 2)) 0 / c))) := by
    have tz : Tendsto riemannZeta (𝓝[≠] 0) (𝓝 (riemannZeta 0)) :=
      (differentiableAt_riemannZeta zero_ne_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have tl : Tendsto (edgeL ψ s C₁) (𝓝[≠] 0) (𝓝 (edgeL ψ s C₁ 0)) :=
      (hL 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have tr := h.rsR_residue_zero
    have tg : Tendsto (slope (gR (s - 1 / 2)) 0) (𝓝[≠] 0) (𝓝 (deriv (gR (s - 1 / 2)) 0)) :=
      (hgR 0).hasDerivAt.tendsto_slope
    refine ((tz.mul (tl.pow 2)).mul (((tendsto_const_nhds.mul tr).mul tg).div_const c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have ht : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
    simp only [hf, edgeZ, slope_def_field, gR_zero, sub_zero]
    linear_combination (riemannZeta u * edgeL ψ s C₁ u ^ 2 * (2 * h.rsR u * gR (s - 1 / 2) u / c)) * ht
  refine ⟨update (update f 1 _) 0 _, differentiable_update_two one_ne_zero hd T1 T0, fun u hu0 hu1 => ?_⟩
  rw [update_of_ne hu0, update_of_ne hu1]

end RH.GravityLaw.WaveRamanujan
