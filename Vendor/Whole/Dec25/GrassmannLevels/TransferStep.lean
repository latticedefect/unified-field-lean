/-
  Vendor/Whole/Dec25/GrassmannLevels/TransferStep.lean

  ym_gap's G3 at the transfer step, proved in this tree (Tom 2026-12-25: "its very close if you need to copy
  something but we shoudl prove it here in lean").

  ym_gap proves that its one-scale inequality contracts the Gram determinant of every pair
  (`YMGap/KreinPencil.lean`, `gramDet_E_le`, `contractsAt_iff_area`). Its proof uses five facts about the
  transfer step `E_ℓ = V.flow.E ℓ` of a chamber and nothing else of the Yang–Mills library:

    `E_ℓ` is linear;  `‖Ω‖ = 1` (`YM.OS.nil_norm`, from `S.Basic`);  `E_ℓ Ω = Ω` (`E_omega`);
    `⟪Ω, E_ℓ u⟫ = ⟪Ω, u⟫` (`inner_omega_E`);  and the hypothesis `ContractsAt`.

  `VacuumStep 𝕜 H` is a linear map `T` of a real or complex inner product space with a vector `omega` having those
  properties, and `Contracts w` is `ContractsAt`. The lemmas below are ym_gap's, copied from
  `.lake/ym_gap/YMGap/BlockContraction.lean` (lines 80–96) and `KreinPencil.lean` (lines 164–181, 376–462)
  @8fa51115 with `V.flow.E ℓ`, `V.omega` and `hb` replaced by `P.T`, `P.omega` and `P.norm_omega`. With
  `GramForm.norm_sq_minor_le_of_area` they give G3 here, with no hypothesis left over:

  * `gramDet_T_le`: a step that contracts off the vacuum by `w ≤ 1` contracts every area by `w²`.
  * `contracts_iff_area`: and conversely.
  * **`norm_sq_minor_T_le`**: under `Contracts w`, the 2×2 minor of the kernel `(x, y) ↦ ⟪x, T y⟫` on the rows
    `u, v` and the columns `u', v'` has squared norm at most `w²` times the two squared areas.

  * `vacuumProjection`, `vacuumProjection_contracts`, **`crossGram_vacuumProjection`**: the step `u ↦ ⟪Ω, u⟫ Ω`
    satisfies the one-scale inequality with `w = 0` in every space with a unit vector, so the theorem is not
    vacuous; there it says that every 2×2 minor of the rank-one kernel `⟪x, Ω⟫⟪Ω, y⟫` vanishes, the kernel the
    transfer kernel tends to and the Plücker relation of the levels' collective kernel.

  For ym_gap nothing mathematical is left: its chamber at each `ℓ` is a `VacuumStep` (the four facts above are
  its lemmas by name), and its `ContractsAt` is `Contracts`.
-/

import Vendor.Whole.Dec25.GrassmannLevels.GramForm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel

set_option autoImplicit false

noncomputable section

namespace RH.GrassmannLevels.GramForm

/-- **A step with a vacuum**: a linear map `T` of a complex inner product space and a unit vector `omega`
fixed by `T` and whose component is kept by `T`. ym_gap's chamber at a level `ℓ`: `T = V.flow.E ℓ`,
`omega = V.omega`. -/
structure VacuumStep (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- The step. -/
  T : H →ₗ[𝕜] H
  /-- The vacuum. -/
  omega : H
  norm_omega : ‖omega‖ = 1
  T_omega : T omega = omega
  inner_omega_T : ∀ u : H, inner 𝕜 omega (T u) = inner 𝕜 omega u

namespace VacuumStep

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : VacuumStep 𝕜 H)

/-- **The one-scale inequality** (ym_gap's `ContractsAt`): the step contracts every vector orthogonal to the
vacuum by the factor `w`. -/
def Contracts (w : ℝ) : Prop :=
  ∀ u : H, inner 𝕜 P.omega u = 0 → ‖P.T u‖ ≤ w * ‖u‖

/-- The part of a vector off the vacuum. -/
def offVacuum (v : H) : H := v - inner 𝕜 P.omega v • P.omega

lemma inner_omega_omega : inner 𝕜 P.omega P.omega = (1 : 𝕜) := by
  rw [inner_self_eq_norm_sq_to_K, P.norm_omega]
  simp

lemma inner_omega_offVacuum (v : H) : inner 𝕜 P.omega (P.offVacuum v) = 0 := by
  unfold offVacuum
  rw [inner_sub_right, inner_smul_right, P.inner_omega_omega, mul_one, sub_self]

lemma T_offVacuum (v : H) : P.T (P.offVacuum v) = P.offVacuum (P.T v) := by
  unfold offVacuum
  rw [map_sub, map_smul, P.T_omega, P.inner_omega_T]

lemma omega_smul_add_offVacuum (u : H) : inner 𝕜 P.omega u • P.omega + P.offVacuum u = u := by
  unfold offVacuum
  abel

lemma norm_sq_omega_add (c : 𝕜) (u : H) (hu : inner 𝕜 P.omega u = 0) :
    ‖c • P.omega + u‖ ^ 2 = ‖c‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, hu, mul_zero, norm_smul, P.norm_omega]
  simp

/-- Off the vacuum, a contraction by `w` contracts areas by `w⁴`. -/
lemma gramDet_T_le_of_orth {w : ℝ} (hc : P.Contracts w) {x y : H}
    (hx : inner 𝕜 P.omega x = 0) (hy : inner 𝕜 P.omega y = 0) :
    gramDet 𝕜 (P.T x) (P.T y) ≤ w ^ 4 * gramDet 𝕜 x y := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [gramDet]
  · obtain ⟨z, t, hz, rfl⟩ := exists_orth_decomp (𝕜 := 𝕜) x y hx0
    have hzΩ : inner 𝕜 P.omega z = 0 := by
      rw [inner_add_right, inner_smul_right, hx, mul_zero, add_zero] at hy
      exact hy
    rw [map_add, map_smul, gramDet_add_smul, gramDet_orth_add_smul hz]
    have h1 := hc x hx
    have h2 := hc z hzΩ
    calc gramDet 𝕜 (P.T x) (P.T z)
        ≤ ‖P.T x‖ ^ 2 * ‖P.T z‖ ^ 2 := gramDet_le _ _
      _ ≤ (w * ‖x‖) ^ 2 * (w * ‖z‖) ^ 2 := by gcongr
      _ = w ^ 4 * (‖x‖ ^ 2 * ‖z‖ ^ 2) := by ring

/-- The area of `u` and `v`, for `v` off the vacuum: the vacuum component of `u` contributes
`|⟪Ω, u⟫|² ‖v‖²`. -/
lemma gramDet_omega_decomp (u v : H) (hv : inner 𝕜 P.omega v = 0) :
    gramDet 𝕜 u v = ‖inner 𝕜 P.omega u‖ ^ 2 * ‖v‖ ^ 2 + gramDet 𝕜 (P.offVacuum u) v := by
  have hu' := P.inner_omega_offVacuum u
  have hn : ‖u‖ ^ 2 = ‖inner 𝕜 P.omega u‖ ^ 2 + ‖P.offVacuum u‖ ^ 2 := by
    have h := P.norm_sq_omega_add (inner 𝕜 P.omega u) (P.offVacuum u) hu'
    rwa [P.omega_smul_add_offVacuum] at h
  have hi : inner 𝕜 u v = inner 𝕜 (P.offVacuum u) v := by
    have h : inner 𝕜 (inner 𝕜 P.omega u • P.omega + P.offVacuum u) v = inner 𝕜 (P.offVacuum u) v := by
      rw [inner_add_left, inner_smul_left, hv, mul_zero, zero_add]
    rwa [P.omega_smul_add_offVacuum] at h
  unfold gramDet
  rw [hn, hi]
  ring

lemma gramDet_T_le_aux {w : ℝ} (hc : P.Contracts w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (u v : H)
    (hv : inner 𝕜 P.omega v = 0) :
    gramDet 𝕜 (P.T u) (P.T v) ≤ w ^ 2 * gramDet 𝕜 u v := by
  have hEv : inner 𝕜 P.omega (P.T v) = 0 := by rw [P.inner_omega_T]; exact hv
  rw [P.gramDet_omega_decomp (P.T u) (P.T v) hEv, P.gramDet_omega_decomp u v hv, P.inner_omega_T,
    ← P.T_offVacuum]
  have h1 := P.gramDet_T_le_of_orth hc (P.inner_omega_offVacuum u) hv
  have h2 : ‖P.T v‖ ^ 2 ≤ (w * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc v hv) 2
  rw [mul_pow] at h2
  have h3 := gramDet_nonneg (𝕜 := 𝕜) (P.offVacuum u) v
  have hsq : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
  have h4 : w ^ 4 ≤ w ^ 2 := by
    calc w ^ 4 = w ^ 2 * w ^ 2 := by ring
      _ ≤ w ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
      _ = w ^ 2 := mul_one _
  have h5 : w ^ 4 * gramDet 𝕜 (P.offVacuum u) v ≤ w ^ 2 * gramDet 𝕜 (P.offVacuum u) v :=
    mul_le_mul_of_nonneg_right h4 h3
  have h6 : ‖inner 𝕜 P.omega u‖ ^ 2 * ‖P.T v‖ ^ 2 ≤ ‖inner 𝕜 P.omega u‖ ^ 2 * (w ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith

/-- **The one-scale inequality contracts every area** (ym_gap's `gramDet_E_le`). -/
theorem gramDet_T_le {w : ℝ} (hc : P.Contracts w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (u v : H) :
    gramDet 𝕜 (P.T u) (P.T v) ≤ w ^ 2 * gramDet 𝕜 u v := by
  by_cases hα : inner 𝕜 P.omega u = 0
  · rw [gramDet_comm (P.T u), gramDet_comm u]
    exact P.gramDet_T_le_aux hc hw0 hw1 v u hα
  · have hv1 : inner 𝕜 P.omega (v + (-(inner 𝕜 P.omega v / inner 𝕜 P.omega u)) • u) = 0 := by
      rw [inner_add_right, inner_smul_right, neg_mul, div_mul_cancel₀ _ hα, add_neg_cancel]
    have h := P.gramDet_T_le_aux hc hw0 hw1 u _ hv1
    rwa [map_add, map_smul, gramDet_add_smul, gramDet_add_smul] at h

/-- **Contraction of areas gives the one-scale inequality** (ym_gap's `contractsAt_of_area`): take the vacuum
as one of the two vectors. -/
theorem contracts_of_area {w : ℝ} (hw0 : 0 ≤ w)
    (h : ∀ u v : H, gramDet 𝕜 (P.T u) (P.T v) ≤ w ^ 2 * gramDet 𝕜 u v) : P.Contracts w := by
  intro v hv
  have h1 := h P.omega v
  have h2 : ‖P.T v‖ ^ 2 ≤ (w * ‖v‖) ^ 2 := by
    rw [mul_pow]
    simpa [gramDet, P.T_omega, P.inner_omega_T, hv, P.norm_omega] using h1
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hw0 (norm_nonneg _))).2

/-- **The one-scale inequality as contraction of areas** (ym_gap's `contractsAt_iff_area`). -/
theorem contracts_iff_area {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    P.Contracts w ↔ ∀ u v : H, gramDet 𝕜 (P.T u) (P.T v) ≤ w ^ 2 * gramDet 𝕜 u v :=
  ⟨fun hc u v => P.gramDet_T_le hc hw0 hw1 u v, P.contracts_of_area hw0⟩

/-- **G3 at a step with a vacuum.** Under the one-scale inequality with factor `w ≤ 1`, the 2×2 minor of the
kernel `(x, y) ↦ ⟪x, T y⟫` on the rows `u, v` and the columns `u', v'` has squared norm at most `w²` times
the two squared areas. -/
theorem norm_sq_minor_T_le {w : ℝ} (hc : P.Contracts w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (u v u' v' : H) :
    ‖crossGram 𝕜 u v (P.T u') (P.T v')‖ ^ 2 ≤ w ^ 2 * (gramDet 𝕜 u v * gramDet 𝕜 u' v') :=
  norm_sq_minor_le_of_area (fun x => P.T x) (fun a b => P.gramDet_T_le hc hw0 hw1 a b) u v u' v'

/-! ### The projection onto the vacuum: the factor `w = 0` -/

/-- The step `u ↦ ⟪Ω, u⟫ Ω`, for any unit vector `Ω`: the limit of a transfer step with a gap. -/
def vacuumProjection (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (omega : H) (h : ‖omega‖ = 1) : VacuumStep 𝕜 H where
  T :=
    { toFun := fun u => inner 𝕜 omega u • omega
      map_add' := fun a b => by rw [inner_add_right, add_smul]
      map_smul' := fun c a => by rw [inner_smul_right, mul_smul, RingHom.id_apply] }
  omega := omega
  norm_omega := h
  T_omega := by
    show inner 𝕜 omega omega • omega = omega
    rw [inner_self_eq_norm_sq_to_K, h]
    simp
  inner_omega_T := fun u => by
    show inner 𝕜 omega (inner 𝕜 omega u • omega) = inner 𝕜 omega u
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h]
    simp

/-- The projection onto the vacuum satisfies the one-scale inequality with factor `0`: the hypotheses of
`norm_sq_minor_T_le` hold in every space with a unit vector. -/
theorem vacuumProjection_contracts (omega : H) (h : ‖omega‖ = 1) : (vacuumProjection 𝕜 omega h).Contracts 0 := by
  intro u hu
  have hu' : inner 𝕜 omega u = 0 := hu
  show ‖inner 𝕜 omega u • omega‖ ≤ 0 * ‖u‖
  rw [hu', zero_smul, norm_zero, zero_mul]

/-- **The rank-one kernel.** At `w = 0` the bound says that every 2×2 minor of the kernel
`(x, y) ↦ ⟪x, Ω⟫⟪Ω, y⟫` vanishes: the kernel the transfer kernel tends to, and the Plücker relation of the
levels' collective kernel (`OAI.Bridge.Corner.collective_plucker`). -/
theorem crossGram_vacuumProjection (omega : H) (h : ‖omega‖ = 1) (u v u' v' : H) :
    crossGram 𝕜 u v (inner 𝕜 omega u' • omega) (inner 𝕜 omega v' • omega) = 0 := by
  have hle := (vacuumProjection 𝕜 omega h).norm_sq_minor_T_le (vacuumProjection_contracts omega h) le_rfl
    zero_le_one u v u' v'
  have h0 : ‖crossGram 𝕜 u v (inner 𝕜 omega u' • omega) (inner 𝕜 omega v' • omega)‖ ^ 2 ≤ 0 := by
    have h1 : (0 : ℝ) ^ 2 * (gramDet 𝕜 u v * gramDet 𝕜 u' v') = 0 := by ring
    rw [h1] at hle
    exact hle
  have hn := norm_nonneg (crossGram 𝕜 u v (inner 𝕜 omega u' • omega) (inner 𝕜 omega v' • omega))
  exact norm_eq_zero.mp (by nlinarith)

end VacuumStep

end RH.GrassmannLevels.GramForm

#print axioms RH.GrassmannLevels.GramForm.VacuumStep.gramDet_T_le
#print axioms RH.GrassmannLevels.GramForm.VacuumStep.contracts_iff_area
#print axioms RH.GrassmannLevels.GramForm.VacuumStep.norm_sq_minor_T_le
#print axioms RH.GrassmannLevels.GramForm.VacuumStep.crossGram_vacuumProjection
