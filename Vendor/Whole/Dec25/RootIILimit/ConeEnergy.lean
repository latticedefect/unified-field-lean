import Vendor.Whole.Dec25.RootIILimit.ConeEvolve
import Vendor.Whole.Dec25.RootIILimit.ConeCurrent

/-!
# The energy of the uncut Gowdy lattice does not move faster than the light cone of the Gowdy metric

For weights `q_j ≥ 0` the weighted energy of a vector of the form domain is `qE q ε u = ∑_j q_j² ‖∇_j u‖² + ε ∑_j q_j q_{j+1} ‖d(z_j, z_{j+1}) u‖²`, the quantum form of `wmEnergy` (`ConeClassic.lean`).

* `flux_core`: on the first `N` components, the derivative of the weighted energy along the finite equation is the current through the bonds, `2 r ε ∑_j (q_{j+1} − q_j)(q_j I_{j,j} − q_{j+1} I_{j,j+1})`, with
  `I_{j,i} = Im ⟪d_j² F, −Δ_i F⟫`, up to an error that tends to `0` uniformly.
* **`gowdy_energy_le`**: for every evolution of the tree with `IsLatticeFlow` for the couplings of the Gowdy metric, **with the coupling `d²` not cut**, on `n + 1 ≥ 2` points, if `(q_j − q_{j+1})² ≤ S² q_j q_{j+1}`:
  `qE q ε(t) (V t σ u) ≤ qE q ε(σ) u · exp (2 ((n+1)/L) S (e^{−σ} − e^{−t}))`. It is the bound of the classical wave map (`waveMap_energy_le`) and of the linear lattice (`energy_le`), with the same constant: no
  factor from the quantisation, no dependence on `ħ`, `Z` or a cut, and no lower order term.
* `gowdy_energy_cone`: with the weights `exp (λ · distance from the support of k)`: the exponent is `2 s_n(λ) (e^{−σ} − e^{−t})`, `s_n(λ) → λ` (`tendsto_growth`).
* `gowdy_energy_floor`: **what this does not give.** The weighted energy of every state is at least `4π² ∑_j q_j² ‖u‖²`, at every time. The zero-point energy is in it at every point, so a state never has little energy
  far from an arc, and no choice of weights gives the vanishing of a commutator from the energy of one state alone.

Used by name: `evolve_le`, `compact_tail`, `Flux` (`ConeEvolve.lean`), `bond_current`, `bond_far`, `bond_reg` (`ConeBond.lean`), `lap_commute`, `bond_commute`, `inner_lv_self`, `bond_self`, `rot_ne` (`ConeCurrent.lean`),
`latSys`, `weakAt_of_flow`, `exists_coupC`, `Sys.eq_V`, `gRen_data` (`FlowUnique.lean`), `exists_uncoupled` (`ManyPoints/Coupled.lean`), `gRen_rate`, `gRen_eps` (`Root/`), `farD_step`, `growth` (`CausalWave.lean`).
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate Real

/-! ## 1. The weighted forms -/

section forms

variable {N : ℕ}

/-- A component of the gradient, on the form domain. -/
def gradC (c : Comp N) : QN N →L[ℂ] HN N := (PiLp.proj 2 (fun _ : Comp N => HN N) c : GS N →L[ℂ] HN N) ∘L (QN N).subtypeL

theorem gradC_apply (c : Comp N) (u : QN N) : gradC c u = (u : GS N) c := rfl

/-- The kinetic form with the weights `α`. -/
def Kin (α : Fin N → ℝ) : QN N →L[ℂ] QN N :=
  ∑ i, (α i : ℂ) • (ContinuousLinearMap.adjoint (gradC (some (i, true))) ∘L gradC (some (i, true)) + ContinuousLinearMap.adjoint (gradC (some (i, false))) ∘L gradC (some (i, false)))

/-- The form of the bonds with the weights `β`. -/
def Pot (β : Fin N → ℝ) : QN N →L[ℂ] QN N := ∑ j, (β j : ℂ) • (ContinuousLinearMap.adjoint (couple j) ∘L couple j)

theorem inner_Kin (α : Fin N → ℝ) (v u : QN N) : ⟪v, Kin α u⟫_ℂ =
    ∑ i, (α i : ℂ) * (⟪(v : GS N) (some (i, true)), (u : GS N) (some (i, true))⟫_ℂ + ⟪(v : GS N) (some (i, false)), (u : GS N) (some (i, false))⟫_ℂ) := by
  rw [Kin, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, inner_smul_right, add_apply, inner_add_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem inner_Pot (β : Fin N → ℝ) (v u : QN N) : ⟪v, Pot β u⟫_ℂ = ∑ j, (β j : ℂ) * ⟪couple j v, couple j u⟫_ℂ := by
  rw [Pot, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem Kin_pos {α : Fin N → ℝ} (h : ∀ i, 0 ≤ α i) : (Kin α).IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
  ((ContinuousLinearMap.isPositive_adjoint_comp_self _).add (ContinuousLinearMap.isPositive_adjoint_comp_self _)).smul_of_nonneg (by exact_mod_cast h i)

theorem Pot_pos {β : Fin N → ℝ} (h : ∀ i, 0 ≤ β i) : (Pot β).IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
  (ContinuousLinearMap.isPositive_adjoint_comp_self _).smul_of_nonneg (by exact_mod_cast h i)

/-- **The weighted energy**: `∑_j q_j² ‖∇_j u‖² + ε ∑_j q_j q_{j+1} ‖d(z_j, z_{j+1}) u‖²`. -/
def qE (q : Fin N → ℝ) (ε : ℝ) (u : QN N) : ℝ := ∑ j, (q j ^ 2 * kin u j + ε * (q j * q (finRotate N j) * ‖couple j u‖ ^ 2))

theorem re_Kin (α : Fin N → ℝ) (u : QN N) : (⟪u, Kin α u⟫_ℂ).re = ∑ i, α i * kin u i := by
  rw [inner_Kin, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, Complex.add_re, kin]
  congr 2 <;> exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem re_Pot (β : Fin N → ℝ) (u : QN N) : (⟪u, Pot β u⟫_ℂ).re = ∑ j, β j * ‖couple j u‖ ^ 2 := by
  rw [inner_Pot, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul]
  congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem qE_eq (q : Fin N → ℝ) (ε : ℝ) (u : QN N) : qE q ε u = (⟪u, Kin (fun j => q j ^ 2) u⟫_ℂ).re + ε * (⟪u, Pot (fun j => q j * q (finRotate N j)) u⟫_ℂ).re := by
  rw [re_Kin, re_Pot, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl

/-- **With all weights `1` it is the energy of the lattice.** -/
theorem qE_one (ε : ℝ) (u : QN N) : qE (fun _ => 1) ε u = energyN N ε u := by
  rw [← sum_locE]
  have h3 : ∑ j, ‖couple ((finRotate N).symm j) u‖ ^ 2 = ∑ j, ‖couple j u‖ ^ 2 := Equiv.sum_comp (finRotate N).symm fun j => ‖couple j u‖ ^ 2
  simp only [qE, locE, one_pow, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
  ring

/-- The vectors of the two forms at a function of the core. -/
theorem inner_Kin_core (α : Fin N → ℝ) (v : QN N) (F : Core N) : ⟪v, Kin α (toQ F)⟫_ℂ = ⟪embN N v, ∑ i, (α i : ℂ) • lv i F⟫_ℂ := by
  rw [inner_Kin, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, green_QN]; rfl

theorem inner_Pot_core (β : Fin N → ℝ) (v : QN N) (F : Core N) : ⟪v, Pot β (toQ F)⟫_ℂ = ⟪embN N v, ∑ j, (β j : ℂ) • bv F j⟫_ℂ := by
  rw [inner_Pot, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, inner_couple]

theorem inner_coupOp_core (v : QN N) (F : Core N) : ⟪v, coupOp N (toQ F)⟫_ℂ = ⟪embN N v, ∑ j, bv F j⟫_ℂ := by
  rw [inner_coupOp_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_couple F v i

end forms

/-! ## 2. The finite approximations -/

section finite

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ} (Y : Sys (QN (n + 1)) (HN (n + 1)))

/-- The basis of the finite approximations is made of products of waves, in the core. -/
def InCore (Y : Sys (QN (n + 1)) (HN (n + 1))) : Prop := ∃ g : ℕ → Fin (n + 1) → κ, ∀ k, Y.S.e k = T.waveBasis (n + 1) (g k) ∧ Y.S.φ k = toQ (T.waveC (g k))

variable {T Y} (hj : ∀ q, Y.j.emb q = embN (n + 1) q) (hB : Y.B = coupOp (n + 1)) (hC : InCore T Y)
include hj hB hC

set_option maxHeartbeats 1600000 in
/-- **The current through the bonds**, on the first `M` components. -/
theorem flux_core (α β : Fin (n + 1) → ℝ) (M : ℕ) (t : ℝ) (u : HN (n + 1)) : ∃ F : Core (n + 1), Y.J M u = toQ F ∧
    2 * (⟪Y.J M (Y.A M t u), Kin α (Y.J M u)⟫_ℂ).re + Y.ε t * (2 * (⟪Y.J M (Y.A M t u), Pot β (Y.J M u)⟫_ℂ).re) =
      2 * Y.r t * Y.ε t * ∑ j, ∑ i, (β j - α i) * (⟪bv F j, lv i F⟫_ℂ).im -
        2 * Y.r t * Y.ε t ^ 2 * (⟪(∑ j, (β j : ℂ) • bv F j) - Y.P M (∑ j, (β j : ℂ) • bv F j), ∑ j, bv F j⟫_ℂ).im := by
  obtain ⟨g, hg⟩ := hC
  set F : Core (n + 1) := ∑ k ∈ Finset.range M, ⟪Y.S.e k, u⟫_ℂ • T.waveC (g k) with hF
  have e1 : Y.J M u = toQ F := by
    rw [J_apply, hF, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, (hg k).2]
  refine ⟨F, e1, ?_⟩
  have e2 : cv none F = Y.P M u := by
    show embN (n + 1) (toQ F) = Y.j.emb (Y.J M u)
    rw [e1, hj]
  -- the Laplacians keep the first components
  have e3 : ∀ i, Y.P M (lv i F) = lv i F := fun i => by
    have h1 : lv i F = ∑ k ∈ Finset.range M, (⟪Y.S.e k, u⟫_ℂ * (T.ev (g k i) : ℂ)) • Y.S.e k := by
      rw [hF, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, T.lv_waveC, (hg k).1, smul_smul]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul]
    congr 1
    have h2 : Y.P M (Y.S.e k) = Y.S.e k := by
      rw [P_apply, Finset.sum_eq_single k]
      · rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_pos rfl, one_smul]
      · intro m _ hm; rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_neg hm, zero_smul]
      · exact fun h => absurd hk h
    exact h2
  have e4 : Y.P M (cv none F) = cv none F := by
    rw [e2]; exact congrArg Y.j.emb (Y.J_P M u)
  have hPP : ∀ x, Y.P M (Y.P M x) = Y.P M x := fun x => congrArg Y.j.emb (Y.J_P M x)
  set f0 := cv none F with hf0
  set h0 := ∑ i, lv i F with hh0
  set bF := ∑ j, bv F j with hbF
  -- the finite equation against a vector of the first components
  have key : ∀ z, Y.P M z = z → (⟪f0, z⟫_ℂ).im = 0 → (⟪Y.A M t u, z⟫_ℂ).re = Y.r t * ((⟪z, h0⟫_ℂ).im + Y.ε t * (⟪z, bF⟫_ℂ).im) := fun z hz h00 => by
    have k1 : ⟪z, Y.G M t u⟫_ℂ = ⟪z, f0⟫_ℂ + ⟪z, h0⟫_ℂ + (Y.ε t : ℂ) * ⟪z, bF⟫_ℂ := by
      have k2 : embN (n + 1) (Y.J M z) = z := by rw [← hj]; exact hz
      rw [inner_G, inner_pert, e1, hB, inner_coupOp_core, inner_toQ, k2, inner_add_right]
    have k3 : (⟪u, z⟫_ℂ).im = 0 := by
      rw [← hz, ← P_symm, ← e2]; exact h00
    have k4 : (⟪z, f0⟫_ℂ).im = 0 := by rw [im_inner_swap, h00, neg_zero]
    have k5 : ⟪Y.A M t u, z⟫_ℂ = Complex.I * (Y.r t : ℂ) * (conj ⟪z, Y.G M t u⟫_ℂ - ((1 + Y.l t : ℝ) : ℂ) * ⟪u, z⟫_ℂ) := by
      rw [A_apply, inner_smul_left, inner_sub_left, inner_smul_left, inner_conj_symm, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, neg_neg]
    rw [k5, k1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.sub_re, Complex.conj_im, Complex.conj_re, Complex.add_im, Complex.add_re, k3, k4]
    ring
  have hreal : ∀ i, (⟪f0, lv i F⟫_ℂ).im = 0 := fun i => by rw [inner_lv_self, Complex.ofReal_im]
  -- the kinetic part
  set kF := ∑ i, (α i : ℂ) • lv i F with hkF
  have a1 : (⟪Y.J M (Y.A M t u), Kin α (Y.J M u)⟫_ℂ).re = Y.r t * (Y.ε t * (⟪kF, bF⟫_ℂ).im) := by
    have hz : Y.P M kF = kF := by rw [hkF, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, e3]
    have b1 : (⟪f0, kF⟫_ℂ).im = 0 := by
      rw [hkF, inner_sum, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, Complex.im_ofReal_mul, hreal, mul_zero]
    have b2 : (⟪kF, h0⟫_ℂ).im = 0 := by
      rw [hkF, hh0, sum_inner, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, inner_sum, Complex.im_sum, Finset.sum_eq_zero fun k _ => lap_commute F i k, mul_zero]
    rw [e1, inner_Kin_core, ← hkF, show embN (n + 1) (Y.J M (Y.A M t u)) = Y.P M (Y.A M t u) from (hj _).symm, P_symm, hz, key kF hz b1, b2, zero_add]
  -- the part of the bonds
  set βF := ∑ j, (β j : ℂ) • bv F j with hβF
  have a2 : (⟪Y.J M (Y.A M t u), Pot β (Y.J M u)⟫_ℂ).re = Y.r t * ((⟪βF, h0⟫_ℂ).im - Y.ε t * (⟪βF - Y.P M βF, bF⟫_ℂ).im) := by
    have b1 : (⟪f0, Y.P M βF⟫_ℂ).im = 0 := by
      rw [← P_symm, e4, hβF, inner_sum, Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_right, Complex.im_ofReal_mul, bond_self, Complex.ofReal_im, mul_zero]
    have b2 : ⟪Y.P M βF, h0⟫_ℂ = ⟪βF, h0⟫_ℂ := by
      rw [P_symm, hh0, map_sum]; simp only [e3]
    have b3 : (⟪βF, bF⟫_ℂ).im = 0 := by
      rw [hβF, hbF, sum_inner, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, inner_sum, Complex.im_sum, Finset.sum_eq_zero fun k _ => bond_commute F i k, mul_zero]
    rw [e1, inner_Pot_core, ← hβF, show embN (n + 1) (Y.J M (Y.A M t u)) = Y.P M (Y.A M t u) from (hj _).symm, P_symm, key _ (hPP _) b1, b2, inner_sub_left, Complex.sub_im, b3]
    ring
  have c1 : (⟪kF, bF⟫_ℂ).im = -∑ j, ∑ i, α i * (⟪bv F j, lv i F⟫_ℂ).im := by
    rw [im_inner_swap, hbF, hkF, sum_inner, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, Complex.im_ofReal_mul]
  have c2 : (⟪βF, h0⟫_ℂ).im = ∑ j, ∑ i, β j * (⟪bv F j, lv i F⟫_ℂ).im := by
    rw [hβF, hh0, sum_inner, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, inner_sum, Complex.im_sum, Finset.mul_sum]
  have c3 : ∑ j, ∑ i, (β j - α i) * (⟪bv F j, lv i F⟫_ℂ).im = (⟪βF, h0⟫_ℂ).im + (⟪kF, bF⟫_ℂ).im := by
    rw [c1, c2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [a1, a2, c3]
  ring

omit hj hB hC in
/-- The current is bounded by the weighted energy. -/
theorem current_sum_le (hn : 1 ≤ n) {q : Fin (n + 1) → ℝ} {S : ℝ} (hS : 0 ≤ S) (hq : ∀ j, 0 ≤ q j) (h : ∀ j, (q j - q (finRotate (n + 1) j)) ^ 2 ≤ S ^ 2 * (q j * q (finRotate (n + 1) j)))
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (F : Core (n + 1)) :
    2 * r * ε * ∑ j, ∑ i, (q j * q (finRotate (n + 1) j) - q i ^ 2) * (⟪bv F j, lv i F⟫_ℂ).im ≤ 4 * r * S * √ε * qE q ε (toQ F) := by
  set ρ := finRotate (n + 1) with hρ
  have hN := rot_ne hn
  have hs : √ε ^ 2 = ε := Real.sq_sqrt hε
  set P : Fin (n + 1) → ℝ := fun i => √(kin (toQ F) i) with hP
  have hP2 : ∀ i, P i ^ 2 = kin (toQ F) i := fun i => Real.sq_sqrt (kin_nonneg _ _)
  have e5 : ∑ j, (q (ρ j) * P (ρ j)) ^ 2 = ∑ j, (q j * P j) ^ 2 := Equiv.sum_comp ρ fun j => (q j * P j) ^ 2
  have h1 : ∀ j, ∑ i, (q j * q (ρ j) - q i ^ 2) * (⟪bv F j, lv i F⟫_ℂ).im = (q (ρ j) - q j) * (q j * (⟪bv F j, lv j F⟫_ℂ).im - q (ρ j) * (⟪bv F j, lv (ρ j) F⟫_ℂ).im) := fun j => by
    rw [Finset.sum_eq_add j (ρ j) (hN j).symm (fun i _ hi => by rw [bond_far F hN hi.1 hi.2, mul_zero]) (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h]
    ring
  calc 2 * r * ε * ∑ j, ∑ i, (q j * q (ρ j) - q i ^ 2) * (⟪bv F j, lv i F⟫_ℂ).im
      ≤ ∑ j, 2 * r * S * √ε * (2 * (√ε ^ 2 * (q j * q (ρ j) * ‖couple j (toQ F)‖ ^ 2)) + (q j * P j) ^ 2 + (q (ρ j) * P (ρ j)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [h1]
        set D := ‖couple j (toQ F)‖ with hD
        have k1 := bond_current F hN (j := j) (i := j) (Or.inl rfl)
        have k2 := bond_current F hN (j := j) (i := ρ j) (Or.inr rfl)
        have k3 := flux_abs_le (δ := D) (P := q j * P j) (P' := q (ρ j) * P (ρ j)) (by positivity : 0 ≤ 2 * r) hS (Real.sqrt_nonneg ε) (hq j) (hq (ρ j)) (h j)
        have k4 : |q j * (⟪bv F j, lv j F⟫_ℂ).im - q (ρ j) * (⟪bv F j, lv (ρ j) F⟫_ℂ).im| ≤ 2 * D * (q j * P j + q (ρ j) * P (ρ j)) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hq j), abs_of_nonneg (hq (ρ j))]
          have := mul_le_mul_of_nonneg_left k1 (hq j)
          have := mul_le_mul_of_nonneg_left k2 (hq (ρ j))
          linarith
        have k5 : 2 * r * ε * ((q (ρ j) - q j) * (q j * (⟪bv F j, lv j F⟫_ℂ).im - q (ρ j) * (⟪bv F j, lv (ρ j) F⟫_ℂ).im)) ≤
            2 * r * ε * (|q j - q (ρ j)| * (2 * D * (q j * P j + q (ρ j) * P (ρ j)))) := by
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left k4 (abs_nonneg _)
        rw [hs] at k3 ⊢
        linarith
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e5, qE, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp only [mul_pow, hP2]
        rw [← Finset.mul_sum]
        ring

omit hB hC in
/-- **The bonds times a function of the core are uniformly close to their first components.** -/
theorem bond_tail (β : Fin (n + 1) → ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ M in atTop, ∀ F : Core (n + 1),
    ‖(∑ j, (β j : ℂ) • bv F j) - Y.P M (∑ j, (β j : ℂ) • bv F j)‖ ≤ η * ‖toQ F‖ := by
  have one : ∀ (j : Fin (n + 1)) {η : ℝ}, 0 < η → ∀ᶠ M in atTop, ∀ F : Core (n + 1), ‖bv F j - Y.P M (bv F j)‖ ≤ η * ‖toQ F‖ := fun j η hη => by
    set δ := (η / 216) ^ 2 with hδd
    have hδ : 0 < δ := by positivity
    have hsδ : √δ = η / 216 := Real.sqrt_sq (by positivity)
    have hS : IsCompactOperator (mulOp (wB hδ j) ∘L Y.j.emb) := Y.S.isCompact_emb.clm_comp (mulOp (wB hδ j))
    filter_upwards [compact_tail Y hS (show 0 < η / 2 by positivity)] with M hM F
    set b := mulOp (wB hδ j) (cv none F) with hb
    have h1 : ‖b - Y.P M b‖ ≤ η / 2 * ‖toQ F‖ := by
      have := hM (toQ F)
      rwa [ContinuousLinearMap.comp_apply, hj] at this
    have h2 := bond_reg F hδ j
    have h3 := norm_P_le Y M (bv F j - b)
    have e : bv F j - Y.P M (bv F j) = (bv F j - b) + (b - Y.P M b) - Y.P M (bv F j - b) := by rw [map_sub]; abel
    rw [e]
    have h4 := norm_sub_le ((bv F j - b) + (b - Y.P M b)) (Y.P M (bv F j - b))
    have h5 := norm_add_le (bv F j - b) (b - Y.P M b)
    rw [hsδ] at h2
    linarith
  set B := ∑ j, |β j| + 1 with hB
  have hB0 : 0 < B := by have := Finset.sum_nonneg fun (j : Fin (n + 1)) (_ : j ∈ Finset.univ) => abs_nonneg (β j); linarith
  filter_upwards [eventually_all.2 fun j => one j (show 0 < η / B by positivity)] with M hM F
  have e : (∑ j, (β j : ℂ) • bv F j) - Y.P M (∑ j, (β j : ℂ) • bv F j) = ∑ j, (β j : ℂ) • (bv F j - Y.P M (bv F j)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_sub]
  rw [e]
  calc _ ≤ ∑ j, |β j| * (η / B * ‖toQ F‖) := norm_sum_le_of_le _ fun j _ => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM j F) (abs_nonneg _)
    _ = (∑ j, |β j|) / B * η * ‖toQ F‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 * η * ‖toQ F‖ := by gcongr; rw [div_le_one hB0]; linarith
    _ = _ := by ring

omit hj hB hC in
/-- The sum of the bonds is bounded by the energy norm. -/
theorem norm_bonds_le (F : Core (n + 1)) : ‖∑ j, bv F j‖ ≤ ((n : ℝ) + 1) * 163 * ‖toQ F‖ := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), ‖bv F j‖ ≤ 163 * ‖toQ F‖ := fun j _ => by
    have h1 := bond_reg F one_pos j
    have h2 : ‖mulOp (wB one_pos j) (cv none F)‖ ≤ 1 * ‖toQ F‖ := by
      refine ((mulOp (wB one_pos j)).le_opNorm _).trans (mul_le_mul ((norm_mulOp_le _).trans ?_) (embN_contr (toQ F)) (norm_nonneg _) zero_le_one)
      have := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (f := fun z : Fin (n + 1) → ℍ => ((wR 1 j z : ℝ) : ℂ)) (wB one_pos j).continuous (C := 1) zero_le_one fun z => by
        have := (wB_apply one_pos j z).symm ▸ (show ‖((wR 1 j z : ℝ) : ℂ)‖ ≤ 1 by
          rw [Complex.norm_real, wR, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith)
        exact this
      exact this
    have h3 := norm_add_le (bv F j - mulOp (wB one_pos j) (cv none F)) (mulOp (wB one_pos j) (cv none F))
    rw [sub_add_cancel] at h3
    rw [Real.sqrt_one] at h1
    have := norm_nonneg (toQ F)
    linarith
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **The bound of the current for the lattice**: `Flux` holds as soon as `4 r S √ε ≤ c e^{−t}` and the coupling decreases. -/
theorem flux_lattice (hn : 1 ≤ n) {q : Fin (n + 1) → ℝ} {S σ τ c : ℝ} (hS : 0 ≤ S) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ j, (q j - q (finRotate (n + 1) j)) ^ 2 ≤ S ^ 2 * (q j * q (finRotate (n + 1) j))) (hr : ∀ t, 0 ≤ Y.r t) (hε' : ∀ t, Y.ε' t ≤ 0) (hc : ∀ t, 4 * Y.r t * S * √(Y.ε t) ≤ c * Real.exp (-t)) :
    Flux Y (Kin fun j => q j ^ 2) (Pot fun j => q j * q (finRotate (n + 1) j)) σ τ c := by
  intro η hη
  set β : Fin (n + 1) → ℝ := fun j => q j * q (finRotate (n + 1) j) with hβ
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn (f := fun t => 2 * Y.r t * Y.ε t ^ 2) ((continuous_const.mul Y.cr).mul (Y.cε.pow 2)).continuousOn
  set B := |m| * (((n : ℝ) + 1) * 163) + 1 with hBd
  have hB0 : 0 < B := by positivity
  filter_upwards [bond_tail hj β (show 0 < η / B by positivity)] with M hM t ht u
  obtain ⟨F, e1, e2⟩ := flux_core hj hB hC (fun j => q j ^ 2) β M t u
  rw [e2, e1]
  have h1 := current_sum_le hn hS hq h (hr t) (Y.nε t) F
  have hE0 : 0 ≤ qE q (Y.ε t) (toQ F) := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (sq_nonneg _) (kin_nonneg _ _))
    (mul_nonneg (Y.nε t) (mul_nonneg (mul_nonneg (hq _) (hq _)) (sq_nonneg _)))
  have h2 := mul_le_mul_of_nonneg_right (hc t) hE0
  have h3 : wE Y (Kin fun j => q j ^ 2) (Pot β) t (toQ F) = qE q (Y.ε t) (toQ F) := (qE_eq q _ _).symm
  have h4 : Y.ε' t * (⟪toQ F, Pot β (toQ F)⟫_ℂ).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hε' t)
    (by rw [re_Pot]; exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hq _) (hq _)) (sq_nonneg _))
  set X := (∑ j, (β j : ℂ) • bv F j) - Y.P M (∑ j, (β j : ℂ) • bv F j) with hX
  have h5 : |2 * Y.r t * Y.ε t ^ 2 * (⟪X, ∑ j, bv F j⟫_ℂ).im| ≤ η * ‖toQ F‖ ^ 2 := by
    rw [abs_mul]
    have k1 : |2 * Y.r t * Y.ε t ^ 2| ≤ |m| := (hm t ht).trans (le_abs_self m)
    have k2 : |(⟪X, ∑ j, bv F j⟫_ℂ).im| ≤ (η / B * ‖toQ F‖) * (((n : ℝ) + 1) * 163 * ‖toQ F‖) :=
      (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul (hM F) (norm_bonds_le F) (norm_nonneg _) (by positivity)))
    calc _ ≤ |m| * ((η / B * ‖toQ F‖) * (((n : ℝ) + 1) * 163 * ‖toQ F‖)) := mul_le_mul k1 k2 (abs_nonneg _) (abs_nonneg _)
      _ = (|m| * (((n : ℝ) + 1) * 163)) / B * η * ‖toQ F‖ ^ 2 := by ring
      _ ≤ 1 * η * ‖toQ F‖ ^ 2 := by gcongr; rw [div_le_one hB0]; linarith
      _ = _ := by ring
  have h6 := (abs_le.1 h5).1
  rw [h3]
  linarith

end finite

/-! ## 3. The Gowdy lattices -/

section gowdy

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ} {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

theorem inCore_spec0 {n : ℕ} {Y : Sys (QN (n + 1)) (HN (n + 1))} (hj : Y.j = formE T (n + 1)) (hS : HEq Y.S (spec0 T (n + 1))) : InCore T Y := by
  obtain ⟨j, S, B, posB, ε, ε', r, l, d1, d2, d3, d4, d5⟩ := Y
  obtain rfl : j = formE T (n + 1) := hj
  obtain rfl : S = spec0 T (n + 1) := eq_of_heq hS
  refine ⟨(exists_uncoupled T (n + 1)).choose, fun k => ?_⟩
  have h1 : (spec0 T (n + 1)).e k = T.waveBasis (n + 1) ((exists_uncoupled T (n + 1)).choose k) := (exists_uncoupled T (n + 1)).choose_spec.choose_spec.1 k
  refine ⟨h1, embN_injective ?_⟩
  exact ((spec0 T (n + 1)).emb_φ k).trans (h1.trans (T.embN_waveC _).symm)

/-- The rate times the root of the coupling: `ħZ` drops out. -/
theorem speed_eq {w L : ℝ} (hw : w ≠ 0) (hL : L ≠ 0) (m S e : ℝ) : 4 * (w * m / (2 * L)) * S * (e / w) = 2 * (m / L * S) * e := by
  field_simp
  ring

/-- **The energy of the uncut Gowdy lattice moves no faster than light.** For every evolution of the quantised Gowdy wave map on `n + 1 ≥ 2` points, with the coupling `d(z_j, z_{j+1})²` of the tree, and weights with
`(q_j − q_{j+1})² ≤ S² q_j q_{j+1}`, the weighted energy grows from `σ` to `t` by at most the factor `exp (2 ((n+1)/L) S (e^{−σ} − e^{−t}))`: that of the classical wave map. -/
theorem gowdy_energy_le (hn : 1 ≤ n) (hZ : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) {q : Fin (n + 1) → ℝ} {S : ℝ} (hS : 0 ≤ S) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ j, (q j - q (finRotate (n + 1) j)) ^ 2 ≤ S ^ 2 * (q j * q (finRotate (n + 1) j))) {σ t : ℝ} (ht : σ ≤ t) (u : QN (n + 1)) :
    ∃ u', embN (n + 1) u' = V t σ (embN (n + 1) u) ∧
      qE q (eps (gRen Z ħ) n t) u' ≤ qE q (eps (gRen Z ħ) n σ) u * Real.exp (2 * ((n + 1) / L * S) * (Real.exp (-σ) - Real.exp (-t))) := by
  obtain ⟨hd, hc, hr⟩ := gRen_data (L := L) n hZ hL
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n hd hc hr with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : V t σ = Y.V t σ := Y.eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) t σ
  have hflux := flux_lattice (T := T) (Y := Y) (σ := σ) (τ := t) (c := 2 * ((n + 1) / L * S)) (fun _ => rfl) rfl (inCore_spec0 T rfl HEq.rfl) hn hS hq h
    (fun s => by
      have : Y.r s = ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := gRen_rate n hZ hL s
      rw [this]; positivity)
    (fun s => by
      show -2 * Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2 ≤ 0
      have : 0 ≤ 2 * Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2 := by positivity
      linarith [this, show -2 * Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2 = -(2 * Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2) by ring])
    (fun s => by
      have a1 : Y.r s = ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := gRen_rate n hZ hL s
      have a2 : Y.ε s = (Real.exp (-s) / (ħ * Z ħ n)) ^ 2 := by
        have : Y.ε s = Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2 := gRen_eps n hZ.le s
        rw [this, div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [a1, a2, Real.sqrt_sq (by positivity)]
      exact (speed_eq hZ.ne' hL.ne' _ _ _).le)
  obtain ⟨u', h1, h2⟩ := evolve_le Y (Kin_pos fun j => sq_nonneg (q j)) (Pot_pos fun j => mul_nonneg (hq j) (hq (finRotate (n + 1) j))) (by positivity) hflux (right_mem_Icc.2 ht) u
  refine ⟨u', h1.trans (by rw [hVY]; rfl), ?_⟩
  rw [qE_eq, qE_eq]
  exact h2

/-- **The same with the weights that grow with the distance from the support of `k`**: the speed is `s_n(λ)/λ → 1` in the units of the cone of the Gowdy metric. -/
theorem gowdy_energy_cone (hn : 1 ≤ n) (hZ : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (k : Test L) {lam : ℝ} (hlam : 0 ≤ lam) {σ t : ℝ} (ht : σ ≤ t) (u : QN (n + 1)) :
    ∃ u', embN (n + 1) u' = V t σ (embN (n + 1) u) ∧ qE (fun j => Real.exp (lam * farD L n k j)) (eps (gRen Z ħ) n t) u' ≤
      qE (fun j => Real.exp (lam * farD L n k j)) (eps (gRen Z ħ) n σ) u * Real.exp (2 * growth L lam n * GowdyField.cone t σ) := by
  have hcone : GowdyField.cone t σ = Real.exp (-σ) - Real.exp (-t) := by
    rw [GowdyField.cone, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
  rw [hcone]
  exact gowdy_energy_le T hn hZ hL hV (S := 2 * Real.sinh (lam * (L / (n + 1)) / 2)) (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by positivity))) (fun j => (Real.exp_pos _).le)
    (fun j => exp_sub_sq_le (by rw [← mul_sub, abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (farD_step hL n k j) hlam)) ht u

/-- **The zero-point energy is in every weighted energy.** So `gowdy_energy_cone` never makes the energy of a state far from an arc small. -/
theorem gowdy_energy_floor {N : ℕ} {q : Fin N → ℝ} (hq : ∀ j, 0 ≤ q j) {ε : ℝ} (hε : 0 ≤ ε) (u : QN N) : 4 * π ^ 2 * (∑ j, q j ^ 2) * ‖embN N u‖ ^ 2 ≤ qE q ε u := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := norm_bound N u j
  have h2 : 0 ≤ ε * (q j * q (finRotate N j) * ‖couple j u‖ ^ 2) := mul_nonneg hε (mul_nonneg (mul_nonneg (hq _) (hq _)) (sq_nonneg _))
  have h3 : 4 * π ^ 2 * ‖embN N u‖ ^ 2 ≤ kin u j := by rw [kin]; linarith [sq_nonneg ‖(u : GS N) (some (j, false))‖]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (q j))
  linarith

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.flux_core
#print axioms RH.GravityLaw.RootIILimit.gowdy_energy_le
#print axioms RH.GravityLaw.RootIILimit.gowdy_energy_cone
#print axioms RH.GravityLaw.RootIILimit.gowdy_energy_floor
