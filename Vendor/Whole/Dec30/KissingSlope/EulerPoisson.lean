import Mathlib
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.Prereqs
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBoundSummability
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.DualSubmoduleDiscrete

/-!
# Poisson summation for the dilation operator

Tom, 2026-12-30: "Port the 4 unported files, prove Euler–Poisson, derive f′(2) and the τ(2) relation".

The Euler (dilation) operator `E = x · ∇ = Σⱼ xⱼ ∂ⱼ` generates the scalings `f ↦ f(t ·)`. Its Fourier transform is
`𝓕(E f) = −(d · 𝓕 f + E (𝓕 f))` (**`fourier_euler_apply`**): `𝓕(xⱼ g) = (−2πi)⁻¹ ∂ⱼ 𝓕g` and `𝓕(∂ⱼ f) = 2πi ξⱼ 𝓕f`
(Mathlib's `SchwartzMap.lineDerivOp_fourier_eq`, `SchwartzMap.fourier_lineDerivOp_eq`), and `∂ⱼ(ξⱼ F) = F + ξⱼ ∂ⱼ F`.
With Poisson summation over a lattice `Λ` (the port's `SchwartzMap.PoissonSummation_Lattices`):

`Σ_{v ∈ Λ} (E f)(v) = −(1/covol Λ) Σ_{m ∈ Λ*} (d · 𝓕f(m) + (E 𝓕f)(m))`   (**`euler_poisson`**).

Differentiating the Poisson identity for `f(t ·)` at `t = 1` gives the same thing; this is the operator form. It is the
lattice's virial identity: on the left the dilation acts on the configuration, on the right on its dual, and the
dimension `d` is the Jacobian of the scaling.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open LineDeriv FourierTransform

namespace RH.KissingSlope

variable {d : ℕ}

/-- The unit vector `eⱼ` of `ℝᵈ`. -/
abbrev ee (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1

theorem hasTemperateGrowth_inner (m : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x m).HasTemperateGrowth :=
  ((innerSL ℝ).flip m).hasTemperateGrowth

/-- **The Euler (dilation) operator** `x · ∇ = Σⱼ xⱼ ∂ⱼ` on Schwartz functions. -/
def euler (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ j : Fin d, SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x (ee j)) (∂_{ee j} f)

theorem euler_apply_sum (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    euler f x = ∑ j : Fin d, (inner ℝ x (ee j) : ℝ) • fderiv ℝ f x (ee j) := by
  unfold euler
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_inner _),
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- `(E f)(x) = Df(x) x`. -/
theorem euler_apply (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    euler f x = fderiv ℝ f x x := by
  rw [euler_apply_sum]
  have hx : x = ∑ j : Fin d, (inner ℝ x (ee j) : ℝ) • ee j := by
    ext i
    simp [ee, EuclideanSpace.inner_single_right, Finset.sum_apply, Pi.single_apply]
  rw [show fderiv ℝ f x x = fderiv ℝ f x (∑ j : Fin d, (inner ℝ x (ee j) : ℝ) • ee j) from
    congrArg (fderiv ℝ f x) hx, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

/-- `𝓕(xₘ g) = (−2πi)⁻¹ ∂ₘ 𝓕 g`. -/
theorem fourier_smulLeft_inner (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (m : EuclideanSpace ℝ (Fin d)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x m) g) =
      (-(2 * Real.pi * Complex.I))⁻¹ • ∂_{m} (𝓕 g) := by
  have hne : (-(2 * Real.pi * Complex.I)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [SchwartzMap.lineDerivOp_fourier_eq, fourier_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The product rule on the Fourier side: `∂ₘ(⟨·, m⟩ F)(ξ) = ⟨m, m⟩ F(ξ) + ⟨ξ, m⟩ ∂ₘ F(ξ)`. -/
theorem lineDeriv_smulLeft_inner (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (m ξ : EuclideanSpace ℝ (Fin d)) :
    ∂_{m} (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x m) F) ξ =
      (inner ℝ m m : ℝ) • F ξ + (inner ℝ ξ m : ℝ) • fderiv ℝ F ξ m := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : ⇑(SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x m) F) =
      fun x => (inner ℝ x m : ℝ) • F x :=
    SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_inner m) F
  rw [hfun, show (fun x : EuclideanSpace ℝ (Fin d) => (inner ℝ x m : ℝ) • F x) =
    (fun x : EuclideanSpace ℝ (Fin d) => (inner ℝ x m : ℝ)) • (⇑F) from rfl]
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => (inner ℝ x m : ℝ)) ((innerSL ℝ).flip m) ξ :=
    ((innerSL ℝ).flip m).hasFDerivAt
  have hF : HasFDerivAt (⇑F) (fderiv ℝ F ξ) ξ := F.differentiableAt.hasFDerivAt
  rw [(hc.smul hF).fderiv]
  simp [add_comm, innerSL_apply_apply ℝ]

/-- **The Fourier transform of the dilation operator**: `𝓕(E f) = −(d · 𝓕f + E (𝓕 f))`. -/
theorem fourier_euler_apply (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (euler f) ξ = -((d : ℂ) * 𝓕 f ξ + euler (𝓕 f) ξ) := by
  have hterm : ∀ j : Fin d, 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x (ee j))
      (∂_{ee j} f)) ξ = -(𝓕 f ξ + (inner ℝ ξ (ee j) : ℝ) •
      fderiv ℝ (⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) ξ (ee j)) := by
    intro j
    rw [fourier_smulLeft_inner, SchwartzMap.fourier_lineDerivOp_eq, lineDerivOp_smul, smul_smul]
    have hc : (-(2 * Real.pi * Complex.I))⁻¹ * (2 * Real.pi * Complex.I) = -1 := by
      have hne : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp
    rw [hc]
    simp only [neg_smul, one_smul, neg_apply]
    rw [lineDeriv_smulLeft_inner]
    simp [ee]
  rw [euler_apply_sum (𝓕 f) ξ]
  unfold euler
  rw [fourier_sum, sum_apply]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Poisson summation for the dilation operator**: over a lattice `Λ`,
`Σ_{v ∈ Λ} (E f)(v) = −(1/covol Λ) Σ_{m ∈ Λ*} (d · 𝓕f(m) + (E 𝓕f)(m))`. -/
theorem euler_poisson (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' v : Λ, euler f v = -(1 / (ZLattice.covolume Λ : ℂ)) *
      ∑' m : SPPort.SchwartzMap.dualLattice (d := d) Λ, ((d : ℂ) * 𝓕 f m + euler (𝓕 f) m) := by
  have hP := SPPort.SchwartzMap.PoissonSummation_Lattices Λ (euler f) 0
  have hexp : ∀ m : SPPort.SchwartzMap.dualLattice (d := d) Λ, 𝓕 ⇑(euler f) m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : EuclideanSpace ℝ (Fin d)), (m : EuclideanSpace ℝ (Fin d))⟫_[ℝ]) =
      -((d : ℂ) * 𝓕 f m + euler (𝓕 f) m) := by
    intro m
    rw [← SchwartzMap.fourier_coe, fourier_euler_apply]
    simp
  simp only [zero_add] at hP
  rw [hP, tsum_congr hexp, tsum_neg]
  ring

/-! ## Lattice sums of indicators, in every dimension -/

/-- The origin, summed over a lattice. -/
theorem tsum_origin (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (c : ℂ) :
    ∑' v : L, (if (v : EuclideanSpace ℝ (Fin d)) = 0 then c else 0) = c := by
  classical
  simp_rw [Submodule.coe_eq_zero]
  exact tsum_ite_eq (0 : L) (fun _ => c)

theorem summable_origin (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (c : ℂ) :
    Summable fun v : L => (if (v : EuclideanSpace ℝ (Fin d)) = 0 then c else 0) := by
  classical
  exact summable_of_ne_finset_zero (s := {0}) fun v hv => by
    rw [Finset.mem_singleton] at hv
    rw [if_neg (by simpa using hv)]

/-- A finite shell `‖v‖² = a` of a lattice, summed: its number of vectors times the constant. -/
theorem tsum_shell_ncard (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (a : ℝ) (c : ℂ)
    (hfin : {v : EuclideanSpace ℝ (Fin d) | v ∈ L ∧ ‖v‖ ^ 2 = a}.Finite) :
    ∑' v : L, (if ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a then c else 0) =
      ({v : EuclideanSpace ℝ (Fin d) | v ∈ L ∧ ‖v‖ ^ 2 = a}.ncard : ℂ) * c := by
  classical
  set T : Set L := {v : L | ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a} with hT
  have himg : ((↑) : L → EuclideanSpace ℝ (Fin d)) '' T =
      {v : EuclideanSpace ℝ (Fin d) | v ∈ L ∧ ‖v‖ ^ 2 = a} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
    · rintro ⟨hy, hy2⟩; exact ⟨⟨y, hy⟩, hy2, rfl⟩
  have hTfin : T.Finite := Set.Finite.of_finite_image (himg ▸ hfin) Subtype.val_injective.injOn
  have hout : ∀ v ∉ hTfin.toFinset, (if ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a then c else 0) = 0 := fun v hv =>
    if_neg fun h => hv ((Set.Finite.mem_toFinset hTfin).2 h)
  have hin : ∀ v ∈ hTfin.toFinset, (if ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a then c else 0) = c := fun v hv =>
    if_pos ((Set.Finite.mem_toFinset hTfin).1 hv)
  rw [tsum_eq_sum hout, Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← Set.ncard_eq_toFinset_card T hTfin, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

end RH.KissingSlope
