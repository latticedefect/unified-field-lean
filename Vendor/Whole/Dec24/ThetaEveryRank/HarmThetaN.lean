import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.HarmFourierN
import Vendor.Whole.Dec24.ThetaEveryRank.Joins

/-!
# The harmonic theta series at every rank, and the design identity

Tom, 2026-12-25. For `L ⊂ ℝⁿ` even unimodular and `‖a‖ = ‖b‖`, `Σ_{v ∈ L} (⟨v, a⟩² − ⟨v, b⟩²) e^{πiτ‖v‖²}` is a cusp form of weight
`n/2 + 2` (`harm_isCuspForm`, `harm_cusp_every_rank`): the ranks 8, 16, 24 of `HarmTheta8`, `HarmTheta`, `HarmTheta24` in one theorem.
The series is `wSeries` with the weight `Pw a b`.

**`design`**: whenever weight `n/2 + 2` has no cusp form for `SL₂(ℤ)` (`NoCusp`), every shell `S` of an even unimodular `L ⊂ ℝⁿ` has
`n Σ_{r ∈ S_m} (r · x)² = 4m |S_m| (x · x)`. `noCusp_of_rank`: this is so at `n = 8, 16, 24` (weights 6, 10, 14), so the
identity `Σ_r (r · x)² = (4N/n)(x · x)` on the roots (`design_roots`) holds there (`design_roots_ranks`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN
open Harm
open scoped RealInnerProductSpace SchwartzMap FourierTransform MatrixGroups ModularForm
open Complex SchwartzMap UpperHalfPlane

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

variable (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a b : EuclideanSpace ℝ (Fin n))

/-- `P(v) = ⟨v, a⟩² − ⟨v, b⟩²`. -/
def Pw (v : ℝⁿ) : ℂ := ((⟪v, a⟫ ^ 2 - ⟪v, b⟫ ^ 2 : ℝ) : ℂ)

theorem norm_Pw_le (v : ℝⁿ) : ‖Pw a b v‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
  have h : ∀ e : ℝⁿ, ⟪v, e⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖e‖ ^ 2 := fun e => by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v e) 2
  have ha := h a
  have hb := h b
  rw [Pw, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪v, a⟫, sq_nonneg ⟪v, b⟫, sq_nonneg ‖a‖, sq_nonneg ‖b‖]

variable [DiscreteTopology L₀] [IsZLattice ℝ L₀]

/-- **Poisson summation for the harmonic series**, every rank:
`Θ_P(−1/τ) = covol(L)⁻¹ (τ/i)^{n/2} τ² Θ_{P, L*}(τ)` when `‖a‖ = ‖b‖`. -/
theorem harm_transform_S (hab : ‖a‖ = ‖b‖) {τ : ℂ} (hτ : 0 < τ.im) :
    wSeries L₀ (Pw a b) (-1 / τ) =
      (1 / ZLattice.covolume L₀ MeasureTheory.volume) * ((τ / Complex.I) ^ ((n : ℂ) / 2) * τ ^ 2) *
        wSeries (DualLattice L₀) (Pw a b) τ := by
  let f : 𝓢(ℝⁿ, ℂ) := hK hτ a - hK hτ b
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := n) (L := L₀) (f := f) (v := 0)
  have hlhs : (∑' ℓ : L₀, f (0 + (ℓ : ℝⁿ))) = wSeries L₀ (Pw a b) (-1 / τ) := by
    unfold wSeries
    refine tsum_congr fun ℓ => ?_
    simp only [f, zero_add, _root_.sub_apply, hK_apply, wTerm, Pw, thetaTerm]
    push_cast
    ring_nf
  have hF : ∀ m : ℝⁿ, 𝓕 (fun x : ℝⁿ => f x) m =
      (τ / Complex.I) ^ ((n : ℂ) / 2) * τ ^ 2 * Pw a b m *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖m‖ ^ 2 : ℝ) : ℂ)) := by
    intro m
    have h1 : 𝓕 (fun x : ℝⁿ => f x) m = 𝓕 (hK hτ a) m - 𝓕 (hK hτ b) m := by
      change 𝓕 f m = _
      have h := map_sub (SchwartzMap.fourierTransformCLM ℂ (V := ℝⁿ) (E := ℂ)) (hK hτ a) (hK hτ b)
      simp only [SchwartzMap.fourierTransformCLM_apply] at h
      simp only [f, h]
      rfl
    rw [h1, fourier_hK, fourier_hK, hab, Pw]
    push_cast
    ring
  rw [hlhs] at hps
  rw [hps]
  unfold wSeries
  conv_rhs => rw [mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro m
  rw [hF]
  simp [wTerm, thetaTerm]
  ring_nf

/-- **For an even unimodular lattice, `Θ_P(−1/τ) = τ^{n/2 + 2} Θ_P(τ)`.** -/
theorem harm_S (hE : EvenNormSq L₀) (hU : Unimodular L₀) (hab : ‖a‖ = ‖b‖) {w : ℤ} (hw : (n : ℤ) = 2 * w) {τ : ℂ}
    (hτ : 0 < τ.im) : wSeries L₀ (Pw a b) (-1 / τ) = τ ^ (w + 2) * wSeries L₀ (Pw a b) τ := by
  have hcov : ZLattice.covolume L₀ MeasureTheory.volume = 1 := by simpa [Unimodular] using hU
  have hdual : DualLattice L₀ = L₀ :=
    dualLattice_eq_of_integral_unimodular (L := L₀) (integral_of_evenNormSq (L := L₀) hE) hU
  have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ
  rw [harm_transform_S L₀ a b hab hτ, hcov, hdual, cpow_half (dvd_eight_of_theta L₀ hE hU) hw, zpow_add₀ hτ0]
  push_cast
  norm_cast
  ring

/-- **The harmonic theta series is a cusp form of weight `n/2 + 2`**, with `q^m` coefficient `Σ_{‖v‖² = 2m} P(v)`. -/
theorem harm_isCuspForm (hE : EvenNormSq L₀) (hU : Unimodular L₀) (hab : ‖a‖ = ‖b‖) {w : ℤ} (hw : (n : ℤ) = 2 * w) :
    ∃ f : ModularForm 𝒮ℒ (w + 2), ModularForm.IsCuspForm f ∧ (∀ z : ℍ, f z = wSeries L₀ (Pw a b) z) ∧
      ∀ m, (qExpansion 1 f).coeff m = ∑ v ∈ shell L₀ m, Pw a b v := by
  obtain ⟨f, hf, hc⟩ := exists_modularForm (wSeries L₀ (Pw a b)) (w + 2) (wSeries_add_one L₀ hE)
    (fun τ hτ => harm_S L₀ a b hE hU hab hw hτ) (wSeries_differentiableAt L₀ (norm_Pw_le a b))
    (hasSum_wSeries L₀ hE (norm_Pw_le a b))
  refine ⟨f, ?_, hf, hc⟩
  rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero, hc, shell_zero]
  simp [Pw]

/-! ## The statement for `L ⊂ ℝⁿ` with `½ x · y` -/

/-- The shell `x · x = 4m` of `L`, as a finite set. -/
def shellZ {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) (m : ℕ) : Finset (Fin n → ℝ) := (count_finite hL m).toFinset

omit a b in
theorem mem_shellZ {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) {m : ℕ} {x : Fin n → ℝ} :
    x ∈ shellZ hL m ↔ x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ) := by
  rw [shellZ, Set.Finite.mem_toFinset]
  rfl

theorem card_shellZ {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) (m : ℕ) : (shellZ hL m).card = cnt L m :=
  (Set.ncard_eq_toFinset_card _ (count_finite hL m)).symm

theorem sum_shell_eq {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) [DiscreteTopology (latRR L)] (m : ℕ) (g : ℝⁿ → ℂ) :
    ∑ v ∈ shell (latRR L) m, g v = ∑ x ∈ shellZ hL m, g (embRL x) := by
  classical
  have himg : shell (latRR L) m = (shellZ hL m).image embRL := by
    apply Finset.coe_injective
    rw [Finset.coe_image, shellZ, Set.Finite.coe_toFinset, image_shell]
  rw [himg, Finset.sum_image fun x _ y _ h => embRL_injective h]

/-- **At every rank**: for `L ⊂ ℝⁿ` even unimodular, `n = 2w`, and `a · a = b · b`, the series
`Σ_m (Σ_{x ∈ L, x · x = 4m} ((x · a)² − (x · b)²)) q^m` is a cusp form of weight `n/2 + 2` for `SL₂(ℤ)`. -/
theorem harm_cusp_every_rank {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w)
    {x y : Fin n → ℝ} (hxy : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ f : ModularForm 𝒮ℒ (w + 2), ModularForm.IsCuspForm f ∧
      ∀ m, (qExpansion 1 f).coeff m = ((∑ r ∈ shellZ hL m, ((r ⬝ᵥ x) ^ 2 - (r ⬝ᵥ y) ^ 2) : ℝ) : ℂ) := by
  have := discreteTopology_latRR hL.1
  have := isZLattice_latRR hL.1 hL.2
  have hab : ‖embRL x‖ = ‖embRL y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_embRL_sq, norm_embRL_sq, hxy]
  obtain ⟨f, hcf, -, hc⟩ := harm_isCuspForm (latRR L) (embRL x) (embRL y) (evenNormSq_latRR hL.1)
    (unimodular_latRR hL.1 hL.2) hab hw
  refine ⟨(4 : ℂ) • f, ?_, fun m => ?_⟩
  · rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero] at hcf ⊢
    rw [show (⇑((4 : ℂ) • f) : ℍ → ℂ) = (4 : ℂ) • ⇑f from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, hcf, smul_zero]
  · rw [show (⇑((4 : ℂ) • f) : ℍ → ℂ) = (4 : ℂ) • ⇑f from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, hc, sum_shell_eq hL, smul_eq_mul,
      Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pw, inner_embRL, inner_embRL]
    push_cast
    ring

/-! ## The design identity -/

/-- Weight `k` has no cusp form for `SL₂(ℤ)`. -/
def NoCusp (k : ℤ) : Prop := ∀ f : ModularForm 𝒮ℒ k, ModularForm.IsCuspForm f → f = 0

omit a b in
theorem noCusp_of {k : ℤ} (h : k < 12 ∨ k = 14) : NoCusp k := by
  intro f hf
  rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero] at hf
  have hr : ∀ g : ModularForm 𝒮ℒ (k - 12), g = 0 := by
    rcases h with h | rfl
    · exact rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero (by omega))
    · exact rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero
  ext z
  have h1 := ModularForm.discriminant_mul_discriminantEquiv_apply (ModularForm.toCuspForm f hf) z
  rw [hr (CuspForm.discriminantEquiv (ModularForm.toCuspForm f hf))] at h1
  have h2 : (ModularForm.toCuspForm f hf) z = f z := rfl
  rw [h2] at h1
  rw [← h1]
  simp

/-- `Σ_{r ∈ S_m} (r · x)²`. -/
def T {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) (m : ℕ) (x : Fin n → ℝ) : ℝ := ∑ r ∈ shellZ hL m, (r ⬝ᵥ x) ^ 2

theorem T_eq_of_norm_eq {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w)
    (hno : NoCusp (w + 2)) (m : ℕ) {x y : Fin n → ℝ} (hxy : x ⬝ᵥ x = y ⬝ᵥ y) : T hL m x = T hL m y := by
  obtain ⟨f, hcf, hc⟩ := harm_cusp_every_rank hL hw hxy
  have h := hc m
  rw [hno f hcf, FunLike.coe_zero, qExpansion_zero, map_zero] at h
  have h' : ∑ r ∈ shellZ hL m, ((r ⬝ᵥ x) ^ 2 - (r ⬝ᵥ y) ^ 2) = 0 := by exact_mod_cast h.symm
  rw [Finset.sum_sub_distrib] at h'
  exact sub_eq_zero.1 h'

theorem T_smul {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) (m : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    T hL m (c • x) = c ^ 2 * T hL m x := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- **The design identity at every rank whose weight `n/2 + 2` has no cusp form**: in every shell `x · x = 4m`,
`n Σ_r (r · x)² = 4m #S_m (x · x)`. -/
theorem design {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (hno : NoCusp (w + 2))
    (m : ℕ) (x : Fin n → ℝ) : (n : ℝ) * ∑ r ∈ shellZ hL m, (r ⬝ᵥ x) ^ 2 = 4 * m * cnt L m * (x ⬝ᵥ x) := by
  have hx0 : 0 ≤ x ⬝ᵥ x := dot_self_nonnegR x
  have heach : ∀ j : Fin n, T hL m x = (x ⬝ᵥ x) * T hL m (Pi.single j 1) := by
    intro j
    rw [← Real.sq_sqrt hx0, ← T_smul]
    apply T_eq_of_norm_eq hL hw hno
    rw [smul_dotProduct, dotProduct_smul, single_dotProduct, Pi.single_eq_same, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, Real.mul_self_sqrt hx0]
  have htr : ∑ j : Fin n, T hL m (Pi.single j 1) = 4 * m * cnt L m := by
    unfold T
    rw [Finset.sum_comm]
    have : ∀ r ∈ shellZ hL m, ∑ j : Fin n, (r ⬝ᵥ Pi.single j (1 : ℝ)) ^ 2 = 4 * (m : ℝ) := by
      intro r hr
      rw [← ((mem_shellZ hL).1 hr).2]
      exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_single, mul_one, sq]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_shellZ, nsmul_eq_mul]
    ring
  have hsum : ∑ _j : Fin n, T hL m x = (x ⬝ᵥ x) * ∑ j : Fin n, T hL m (Pi.single j 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => heach j
  rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  show (n : ℝ) * T hL m x = _
  rw [hsum]
  ring

omit a b in
/-- Ranks 8, 16 and 24: weights 6, 10 and 14 have no cusp form. -/
theorem noCusp_of_rank {n : ℕ} (hn : n = 8 ∨ n = 16 ∨ n = 24) {w : ℤ} (hw : (n : ℤ) = 2 * w) : NoCusp (w + 2) :=
  noCusp_of (by omega)

/-- **The design identity on the roots**, at every rank `n > 0` whose weight `n/2 + 2` has no cusp form:
`Σ_r (r · x)² = (4N/n)(x · x)`, `N` the number of roots. -/
theorem design_roots (hn : 0 < n) {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w)
    (hno : NoCusp (w + 2)) (x : Fin n → ℝ) :
    ∑ᶠ r ∈ {r | r ∈ L ∧ r ⬝ᵥ r = 4}, (r ⬝ᵥ x) ^ 2 = 4 * (cnt L 1 : ℝ) / n * (x ⬝ᵥ x) := by
  have h := design hL hw hno 1 x
  have hset : {r | r ∈ L ∧ r ⬝ᵥ r = 4} = (shellZ hL 1 : Set (Fin n → ℝ)) := by
    ext r
    rw [Finset.mem_coe, mem_shellZ, Set.mem_ofPred_eq, Nat.cast_one, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn.ne'
  rw [hset, finsum_mem_coe_finset]
  rw [div_mul_eq_mul_div, eq_div_iff hn0, mul_comm, h]
  push_cast
  ring

/-- **Ranks 8, 16 and 24**, in the form of `RootDataR8`, `RootDataR` and `design_of_goodLat`. -/
theorem design_roots_ranks (hn : n = 8 ∨ n = 16 ∨ n = 24) {L : AddSubgroup (Fin n → ℝ)} (hL : EvenUni L)
    (x : Fin n → ℝ) :
    ∑ᶠ r ∈ {r | r ∈ L ∧ r ⬝ᵥ r = 4}, (r ⬝ᵥ x) ^ 2 = 4 * (cnt L 1 : ℝ) / n * (x ⬝ᵥ x) := by
  obtain ⟨w, hw⟩ := exists_weight hL
  exact design_roots (by omega) hL hw (noCusp_of_rank hn hw) x

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.norm_Pw_le
#print axioms RH.ThetaEveryRank.harm_transform_S
#print axioms RH.ThetaEveryRank.harm_S
#print axioms RH.ThetaEveryRank.harm_isCuspForm
#print axioms RH.ThetaEveryRank.mem_shellZ
#print axioms RH.ThetaEveryRank.card_shellZ
#print axioms RH.ThetaEveryRank.sum_shell_eq
#print axioms RH.ThetaEveryRank.harm_cusp_every_rank
#print axioms RH.ThetaEveryRank.noCusp_of
#print axioms RH.ThetaEveryRank.T_eq_of_norm_eq
#print axioms RH.ThetaEveryRank.T_smul
#print axioms RH.ThetaEveryRank.design
#print axioms RH.ThetaEveryRank.noCusp_of_rank
#print axioms RH.ThetaEveryRank.design_roots
#print axioms RH.ThetaEveryRank.design_roots_ranks
