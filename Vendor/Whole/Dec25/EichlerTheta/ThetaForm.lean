import Mathlib
import Vendor.Whole.Dec25.EichlerTheta.IsoFourier
import Vendor.Whole.Dec25.EichlerTheta.PolyTheta
import Vendor.Whole.Dec25.EichlerTheta.HurwitzLattice
import Vendor.Whole.Dec25.EichlerTheta.GammaZeroTwo
import Vendor.FLT.P2M.Sol.S_CongruenceSubgroup_one_mem_strictPeriods_Gamma0

/-!
# The theta series of the Hurwitz order with an isotropic weight is a cusp form of weight `n + 2` on `Γ₀(2)`

Part B2–B3 of Eichler's link at level 2 (Tom: "Prove the link for every p and n"). For every `n ≥ 1` and every weight
`P ∈ isoSpan 4 n` (the span of `ℓ_a(x)ⁿ`, `a ∈ ℂ⁴` isotropic):

  `Θ_P(τ) = Σ_{x ∈ ℌ} P(x) q^{N x} = Σ_m (Σ_{x ∈ S m} P(coords x)) q^m ∈ S_{n+2}(Γ₀(2))`   (**`eichler_theta`**),

and for `n = 0`, `P = 1`, `Σ_m #S(m) q^m ∈ M₂(Γ₀(2))` with `#S(m) = 24 Σ_{d | m odd} d` (**`eichler_theta_weight_two`**).

**Route.** `L = √2 ℌ` (`hurL`, even), `Θ_P(τ) = wSeries hurL P(·/√2) τ`. `T`: `L` is even. `S`: one Poisson summation,
`iso_transform_S`, gives `Θ_P | S = c · Θ_{L*, P}`; `L*` has integral norms (`dual_hurL_integral`), so `Θ_{L*,P}` has
period `2` and `Θ_P | U₂ = Θ_P | S T⁻² S⁻¹ = Θ_P` (`slash_U₂_of_S`); `−1` acts trivially in even weight. With
`Γ₀(2) = ⟨T, U₂, −1⟩` (`slash_eq_of_generators₂`) this is invariance. Holomorphy and the `q`-expansion:
`wSeries_differentiableAt_pow`, `hasSum_wSeries_pow`, `sum_shell_hurL`. The cusps: every `γ` is in `Γ₀(2)` or in
`Γ₀(2) S Tʲ` (`mem_Gamma0_two_or`), so `Θ_P | γ` is `Θ_P` or `c Θ_{L*,P}(· + j)`, which tend to `P(0)` and `c P(0)` at
`i∞` (`tendsto_wSeries`); `P(0) = 0` for `n ≥ 1` (`isoSpan_apply_zero`). Odd `n`: the coefficients vanish
(`sum_S_eq_zero_of_odd`, `x ↦ −x` on `S m`), and the form is `0`.

**Used by name.** Everything listed in the four modules beside this one; `RH.ThetaEveryRank.slash_T_of_periodic`;
from the Fermat tree `denom_S`, `coe_S_smul`, `denom_T_zpow`, `coe_T_zpow_smul`
(`S_CuspForm_exists_gamma0_four_apply_eq_eta_pow_mul`), `P2MW.S_CongruenceSubgroup_one_mem_strictPeriods_Gamma0.solution`
(`1` is a strict period of `Γ₀(N)`); Jacobi through `RH.DLadder.Four.card_S_eq_vendored`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerTheta

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.ThetaEveryRank
open RH.DLadder.Four
open Complex UpperHalfPlane Filter Topology CongruenceSubgroup
open scoped RealInnerProductSpace MatrixGroups ModularForm Manifold
open P2MW.S_CuspForm_exists_gamma0_four_apply_eq_eta_pow_mul.EtaGamma0Four
  (denom_S coe_S_smul denom_T_zpow coe_T_zpow_smul)

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

instance : DiscreteTopology (DualLattice hurL) := discreteTopology_dualLattice (L := hurL)

instance : IsZLattice ℝ (DualLattice hurL) := isZLattice_dualLattice (L := hurL)

/-! ## 1. The weight on the scaled lattice and the two theta series -/

/-- `P(v/√2)`, so that its value at `√2 x` is `P(x)`. -/
def weightP (P : ℝ⁴ → ℂ) (v : ℝ⁴) : ℂ := P ((Real.sqrt 2)⁻¹ • v)

variable {n : ℕ} {P : ℝ⁴ → ℂ}

theorem weightP_mem (hP : P ∈ isoSpan 4 n) : weightP P ∈ isoSpan 4 n := isoSpan_comp_smul hP _

theorem weightP_hurVec (x : Quaternion ℚ) : weightP P (hurVec x) = P (coords x) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [weightP, hurVec, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem weightP_zero : weightP P 0 = P 0 := by rw [weightP, smul_zero]

/-- **The theta series of the Hurwitz order with weight `P`**: `Σ_{x ∈ ℌ} P(x) e^{2πiτ N x}`. -/
def thetaH (P : ℝ⁴ → ℂ) (τ : ℂ) : ℂ := wSeries hurL (weightP P) τ

/-- The theta series of the dual lattice `hurL* = D₄/√2`. -/
def thetaD (P : ℝ⁴ → ℂ) (τ : ℂ) : ℂ := wSeries (DualLattice hurL) (weightP P) τ

/-- **The `q`-expansion**: the `q^m` coefficient of `Θ_P` is `Σ_{x ∈ S m} P(coords x)`. -/
theorem hasSum_thetaH (hP : P ∈ isoSpan 4 n) (τ : ℍ) :
    HasSum (fun m : ℕ => (∑ x ∈ S m, P (coords x)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaH P τ) := by
  obtain ⟨K, hK⟩ := norm_le_of_mem_isoSpan (weightP_mem hP)
  have h := hasSum_wSeries_pow hurL evenNormSq_hurL hK τ
  refine h.congr_fun fun m => ?_
  rw [sum_shell_hurL]
  simp only [weightP_hurVec]

theorem thetaH_add_one (τ : ℂ) : thetaH P (τ + 1) = thetaH P τ := wSeries_add_one hurL evenNormSq_hurL τ

theorem thetaD_add_two (τ : ℂ) : thetaD P (τ + 2) = thetaD P τ :=
  wSeries_add_two (DualLattice hurL) dual_hurL_integral τ

theorem thetaH_differentiableAt (hP : P ∈ isoSpan 4 n) (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (thetaH P) z := by
  obtain ⟨K, hK⟩ := norm_le_of_mem_isoSpan (weightP_mem hP)
  exact wSeries_differentiableAt_pow hurL hK z hz

theorem tendsto_thetaH (hP : P ∈ isoSpan 4 n) : Tendsto (fun τ : ℍ => thetaH P τ) atImInfty (𝓝 (P 0)) := by
  obtain ⟨K, hK⟩ := norm_le_of_mem_isoSpan (weightP_mem hP)
  rw [← weightP_zero (P := P)]
  exact tendsto_wSeries hurL hK

theorem tendsto_thetaD (hP : P ∈ isoSpan 4 n) : Tendsto (fun τ : ℍ => thetaD P τ) atImInfty (𝓝 (P 0)) := by
  obtain ⟨K, hK⟩ := norm_le_of_mem_isoSpan (weightP_mem hP)
  rw [← weightP_zero (P := P)]
  exact tendsto_wSeries (DualLattice hurL) hK

/-! ## 2. The slash action -/

theorem slash_neg_one_of_even (f : ℍ → ℂ) {k : ℤ} (hk : Even k) : f ∣[k] (-1 : SL(2, ℤ)) = f := by
  ext z
  rw [ModularForm.SL_slash_apply]
  have h1 : ((-1 : SL(2, ℤ)) • z) = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp [Matrix.SpecialLinearGroup.coe_neg]
  rw [h1]
  have hd : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -1 := by
    simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.coe_neg]
  rw [show (UpperHalfPlane.denom (-1 : SL(2, ℤ)) z) = -1 from hd, (Even.neg hk).neg_one_zpow, mul_one]

theorem slash_T_zpow_eq (H : ℍ → ℂ) (k j : ℤ) : H ∣[k] (ModularGroup.T ^ j) = fun z => H (ModularGroup.T ^ j • z) := by
  ext z
  rw [ModularForm.SL_slash_apply, denom_T_zpow, one_zpow, mul_one]

theorem tendsto_T_zpow_smul (j : ℤ) : Tendsto (fun z : ℍ => ModularGroup.T ^ j • z) atImInfty atImInfty := by
  refine tendsto_comap_iff.2 ?_
  have h : (UpperHalfPlane.im ∘ fun z : ℍ => ModularGroup.T ^ j • z) = UpperHalfPlane.im := by
    funext z
    show (ModularGroup.T ^ j • z : ℍ).im = z.im
    have h := congrArg Complex.im (coe_T_zpow_smul j z)
    simpa using h
  rw [h]
  exact tendsto_comap

/-- **`Θ_P | S` is a constant times the theta series of the dual lattice.** -/
theorem slash_S_thetaH (hP : P ∈ isoSpan 4 n) :
    ∃ c : ℂ, (fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] ModularGroup.S = fun z : ℍ => c * thetaD P z := by
  refine ⟨((1 / ZLattice.covolume hurL MeasureTheory.volume : ℝ) : ℂ) * (-(-1) ^ n), ?_⟩
  ext z
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  rw [ModularForm.SL_slash_apply, denom_S, coe_S_smul]
  have h1 : -((z : ℂ))⁻¹ = -1 / (z : ℂ) := by rw [neg_div, one_div]
  rw [h1]
  have hS := iso_transform_S hurL (weightP_mem hP) z.im_pos
  rw [thetaH, hS]
  have h2 : ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_natCast, thetaD]
  rw [zpow_neg, show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hI : (Complex.I) ^ 2 = -1 := Complex.I_sq
  field_simp
  rw [neg_pow]
  push_cast
  ring_nf
  rw [hI]
  ring

/-- **`Θ_P` is invariant under `Γ₀(2)` in weight `n + 2`**, `n` even. -/
theorem slash_thetaH (hn : Even n) (hP : P ∈ isoSpan 4 n) :
    ∀ γ ∈ ((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)),
      (fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] γ = fun z : ℍ => thetaH P z := by
  have hk : Even ((n : ℤ) + 2) := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨(m : ℤ) + 1, by rw [hm]; push_cast; ring⟩
  refine slash_eq_of_generators₂ (slash_T_of_periodic (thetaH P) _ thetaH_add_one) ?_
    (slash_neg_one_of_even _ hk)
  apply slash_U₂_of_S
  obtain ⟨c, hc⟩ := slash_S_thetaH hP
  rw [hc, slash_T_zpow_eq]
  funext z
  rw [coe_T_zpow_smul]
  congr 1
  have := thetaD_add_two (P := P) ((z : ℂ) + ((-2 : ℤ) : ℂ))
  rw [← this]
  congr 1
  push_cast
  ring

/-- **At every cusp**: for every `γ ∈ SL₂(ℤ)`, `Θ_P | γ → c P(0)` at `i∞` for some constant `c`. -/
theorem tendsto_slash_thetaH (hn : Even n) (hP : P ∈ isoSpan 4 n) (γ : SL(2, ℤ)) :
    ∃ c : ℂ, Tendsto ((fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] γ) atImInfty (𝓝 (c * P 0)) := by
  rcases mem_Gamma0_two_or γ with hγ | ⟨g, hg, j, rfl⟩
  · refine ⟨1, ?_⟩
    have h : (fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] γ = fun z : ℍ => thetaH P z :=
      slash_thetaH hn hP _ ⟨γ, hγ, rfl⟩
    rw [h, one_mul]
    exact tendsto_thetaH hP
  · obtain ⟨c, hc⟩ := slash_S_thetaH hP
    refine ⟨c, ?_⟩
    have hgi : (fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] g = fun z : ℍ => thetaH P z :=
      slash_thetaH hn hP _ ⟨g, hg, rfl⟩
    rw [SlashAction.slash_mul, SlashAction.slash_mul, hgi, hc, slash_T_zpow_eq]
    exact ((tendsto_thetaD hP).const_mul c).comp (tendsto_T_zpow_smul j)

/-! ## 3. The forms -/

theorem one_mem_strictPeriods_Gamma0_two :
    (1 : ℝ) ∈ (((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))).strictPeriods :=
  P2MW.S_CongruenceSubgroup_one_mem_strictPeriods_Gamma0.solution 2

theorem holo_thetaH (hP : P ∈ isoSpan 4 n) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => thetaH P z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := thetaH P)
    (fun z hz => (thetaH_differentiableAt hP z hz).differentiableWithinAt) fun z hz => ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- **`Θ_P` is a modular form of weight `n + 2` on `Γ₀(2)`**, `n` even, with `q^m` coefficient `Σ_{x ∈ S m} P(x)`. -/
theorem exists_modularForm_thetaH (hn : Even n) (hP : P ∈ isoSpan 4 n) :
    ∃ f : ModularForm (Gamma0 2) ((n : ℤ) + 2), (∀ z : ℍ, f z = thetaH P z) ∧
      ∀ m : ℕ, (qExpansion 1 f).coeff m = ∑ x ∈ S m, P (coords x) := by
  let f : ModularForm (Gamma0 2) ((n : ℤ) + 2) :=
    { toFun := fun z : ℍ => thetaH P z
      slash_action_eq' := slash_thetaH hn hP
      holo' := holo_thetaH hP
      bdd_at_cusps' := fun hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        obtain ⟨c, hc'⟩ := tendsto_slash_thetaH hn hP γ
        exact hc'.isBigO_one ℝ }
  exact ⟨f, fun _ => rfl, fun m =>
    (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_Gamma0_two (f := f)
      (hasSum_thetaH hP) m).symm⟩

/-- **`Θ_P` is a cusp form of weight `n + 2` on `Γ₀(2)`**, `n ≥ 2` even. -/
theorem exists_cuspForm_thetaH (hn : Even n) (hn0 : n ≠ 0) (hP : P ∈ isoSpan 4 n) :
    ∃ f : CuspForm (Gamma0 2) ((n : ℤ) + 2), (∀ z : ℍ, f z = thetaH P z) ∧
      ∀ m : ℕ, (qExpansion 1 f).coeff m = ∑ x ∈ S m, P (coords x) := by
  have h0 : P 0 = 0 := isoSpan_apply_zero hn0 hP
  let f : CuspForm (Gamma0 2) ((n : ℤ) + 2) :=
    { toFun := fun z : ℍ => thetaH P z
      slash_action_eq' := slash_thetaH hn hP
      holo' := holo_thetaH hP
      zero_at_cusps' := fun hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        obtain ⟨c, hc'⟩ := tendsto_slash_thetaH hn hP γ
        rw [h0, mul_zero] at hc'
        exact hc' }
  exact ⟨f, fun _ => rfl, fun m =>
    (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_Gamma0_two (f := f)
      (hasSum_thetaH hP) m).symm⟩

/-! ## 4. Odd degree -/

theorem coords_neg (x : Quaternion ℚ) : coords (-x) = -coords x := by
  ext k
  fin_cases k <;> simp [coords]

theorem nrm_neg (x : ℌ) : nrm (-x) = nrm x := by
  have h : ((nrm (-x) : ℕ) : ℚ) = ((nrm x : ℕ) : ℚ) := by
    rw [nrm_cast, nrm_cast, Subring.coe_neg, Quaternion.normSq_neg]
  exact_mod_cast h

/-- **Odd degree**: `Σ_{x ∈ S m} P(x) = 0`, since `x ↦ −x` permutes `S m` and `P(−x) = −P(x)`. -/
theorem sum_S_eq_zero_of_odd (hn : Odd n) (hP : P ∈ isoSpan 4 n) (m : ℕ) : ∑ x ∈ S m, P (coords x) = 0 := by
  have hneg : ∑ x ∈ S m, P (coords x) = ∑ x ∈ S m, P (coords ((-x : ℌ) : Quaternion ℚ)) := by
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => neg_neg x)
      (fun x _ => neg_neg x) (fun x _ => by rw [neg_neg])
    · rw [mem_S] at hx ⊢; rw [nrm_neg, hx]
    · rw [mem_S] at hx ⊢; rw [nrm_neg, hx]
  have hodd : ∀ x : ℌ, P (coords ((-x : ℌ) : Quaternion ℚ)) = -P (coords x) := by
    intro x
    rw [Subring.coe_neg, coords_neg, isoSpan_neg hP, hn.neg_one_pow, neg_one_mul]
  rw [Finset.sum_congr rfl fun x _ => hodd x, Finset.sum_neg_distrib] at hneg
  have : (2 : ℂ) * ∑ x ∈ S m, P (coords x) = 0 := by linear_combination hneg
  simpa using this

/-! ## 5. The theorems -/

/-- **Eichler's theta series at level 2.** For every `n ≥ 1` and every weight `P ∈ isoSpan 4 n` (the span of the powers
`ℓ_a(x)ⁿ`, `a ∈ ℂ⁴` isotropic) there is a cusp form of weight `n + 2` on `Γ₀(2)` whose `q^m` coefficient is
`Σ_{x ∈ S m} P(coords x)`, the sum of the weight over the Hurwitz quaternions of norm `m`. -/
theorem eichler_theta (n : ℕ) (hn : 1 ≤ n) (P : EuclideanSpace ℝ (Fin 4) → ℂ) (hP : P ∈ isoSpan 4 n) :
    ∃ f : CuspForm (Gamma0 2) ((n : ℤ) + 2), ∀ m : ℕ, (qExpansion 1 f).coeff m = ∑ x ∈ S m, P (coords x) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨f, -, hf⟩ := exists_cuspForm_thetaH he (by omega) hP
    exact ⟨f, hf⟩
  · refine ⟨0, fun m => ?_⟩
    rw [sum_S_eq_zero_of_odd ho hP m]
    have h : ⇑(0 : CuspForm (Gamma0 2) ((n : ℤ) + 2)) = (0 : ℍ → ℂ) := rfl
    rw [h, UpperHalfPlane.qExpansion_zero]
    simp

/-- **Weight 2, `P = 1`**: `Σ_m #S(m) q^m` is a modular form of weight `2` on `Γ₀(2)`. -/
theorem eichler_theta_weight_two :
    ∃ f : ModularForm (Gamma0 2) 2, ∀ m : ℕ, (qExpansion 1 f).coeff m = ((S m).card : ℂ) := by
  obtain ⟨f, -, hf⟩ := exists_modularForm_thetaH (n := 0) ⟨0, rfl⟩ one_mem_isoSpan_zero
  refine ⟨f, fun m => ?_⟩
  rw [hf m]
  simp

/-- **Joined to Jacobi**: the weight-2 form has `q^m` coefficient `24 Σ_{d | m, d odd} d` for `m ≥ 1`
(`RH.DLadder.Four.card_S_eq_vendored`) and constant term `1`. -/
theorem eichler_theta_weight_two_jacobi :
    ∃ f : ModularForm (Gamma0 2) 2, (qExpansion 1 f).coeff 0 = 1 ∧
      ∀ m : ℕ, 0 < m → (qExpansion 1 f).coeff m = 24 * (Fo m : ℂ) := by
  obtain ⟨f, hf⟩ := eichler_theta_weight_two
  refine ⟨f, ?_, fun m hm => ?_⟩
  · rw [hf 0]
    have h : S 0 = {0} := by
      ext x
      rw [mem_S, Finset.mem_singleton, nrm_eq_zero]
    rw [h, Finset.card_singleton, Nat.cast_one]
  · rw [hf m, card_S_eq_vendored m hm]
    push_cast
    ring

end RH.EichlerTheta

#print axioms RH.EichlerTheta.hasSum_thetaH
#print axioms RH.EichlerTheta.slash_S_thetaH
#print axioms RH.EichlerTheta.slash_thetaH
#print axioms RH.EichlerTheta.tendsto_slash_thetaH
#print axioms RH.EichlerTheta.exists_modularForm_thetaH
#print axioms RH.EichlerTheta.exists_cuspForm_thetaH
#print axioms RH.EichlerTheta.sum_S_eq_zero_of_odd
#print axioms RH.EichlerTheta.eichler_theta
#print axioms RH.EichlerTheta.eichler_theta_weight_two
#print axioms RH.EichlerTheta.eichler_theta_weight_two_jacobi
