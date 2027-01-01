import Vendor.Whole.Jan01.LevelTheta.Characteristic
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.DualLatticeFinite
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The analytic half of Schoeneberg's theorem: `Θ_L(γτ)` as a sum over `L*` with finite Gauss sums

Tom, 2027-01-01: "Go on" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, step 5, analytic half).

For an even integral lattice `L ⊂ ℝⁿ` (`⟨ℓ, ℓ'⟩ ∈ ℤ`, `|ℓ|² ∈ 2ℤ`) and `γ = (a b; c d)` with `ad − bc = 1`, `c ≥ 1`:

`Θ_L(γτ) = covol(L)⁻¹ ((τ + d/c)/i)^{n/2} ∑_{m ∈ L*} e^{πiτ|m|²} e^{πi(d/c)|m|²} G_c(a, m)`,
`G_c(a, m) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} e^{2πi⟨x, m⟩/c}` (`theta_gamma`).

**The proof.** `γτ = a/c − 1/(c²(τ + d/c))`. Split `L = ⊔_{x ∈ L/cL} (x + cL)` (`cosetEquiv`, from a ℤ-basis); on `x + cμ` the
part `a/c` of the exponent is `e^{πi(a/c)|x|²}` (evenness and integrality kill the rest), and the part `−1/(c²τ')` is the theta
series with characteristic `x/c` at `−1/τ'`; then `thetaChar_S` (`Characteristic.lean`). What remains for the `Γ₀(N)` law is
finite: evaluating the Gauss sums `G_c(a, m)` for `N ∣ c` (plan step 4).
-/

set_option autoImplicit false

open scoped SchwartzMap FourierTransform
open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

section Cosets

variable {E : Type*} [AddCommGroup E] [Module ℤ E] (L : Submodule ℤ E) [Module.Free ℤ L] [Module.Finite ℤ L]

/-- A ℤ-basis of `L`. -/
noncomputable abbrev bas : Basis (Module.Free.ChooseBasisIndex ℤ L) ℤ L := Module.Free.chooseBasis ℤ L

/-- The representative `∑ kᵢ bᵢ` of a class of `L/cL`, `0 ≤ kᵢ < c`. -/
noncomputable def rep (c : ℕ) (k : Module.Free.ChooseBasisIndex ℤ L → Fin c) : L := ∑ i, ((k i : ℕ) : ℤ) • bas L i

theorem repr_rep_add (c : ℕ) (k : Module.Free.ChooseBasisIndex ℤ L → Fin c) (μ : L) (i) :
    (bas L).repr (rep L c k + (c : ℤ) • μ) i = (k i : ℕ) + c * (bas L).repr μ i := by
  simp [rep, map_sum, Finsupp.single_apply, mul_comm]

/-- **`L = ⊔_{x ∈ L/cL} (x + cL)`.** -/
noncomputable def cosetEquiv (c : ℕ) [NeZero c] : (Module.Free.ChooseBasisIndex ℤ L → Fin c) × L ≃ L where
  toFun p := rep L c p.1 + (c : ℤ) • p.2
  invFun ℓ := (fun i => ⟨((bas L).repr ℓ i % c).toNat, by
      have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
      have h1 := Int.emod_nonneg ((bas L).repr ℓ i) hc.ne'
      have h2 := Int.emod_lt_of_pos ((bas L).repr ℓ i) hc
      omega⟩,
    (bas L).equivFun.symm fun i => (bas L).repr ℓ i / c)
  left_inv := by
    rintro ⟨k, μ⟩
    have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
    have hk : ∀ i, ((k i : ℕ) : ℤ) < c := fun i => by exact_mod_cast (k i).2
    ext i
    · simp only [repr_rep_add]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (hk i)]
      simp
    · have : (bas L).equivFun.symm (fun i => (bas L).repr (rep L c k + (c : ℤ) • μ) i / c) = μ := by
        apply (bas L).equivFun.injective
        funext i
        simp only [LinearEquiv.apply_symm_apply, repr_rep_add, Basis.equivFun_apply]
        rw [Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt (by positivity) (hk i), zero_add]
      simp only [this]
  right_inv := by
    intro ℓ
    apply (bas L).repr.injective
    ext i
    have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
    simp [rep, map_sum, Finsupp.single_apply, Basis.equivFun_symm_apply]
    have h1 := Int.emod_nonneg ((bas L).repr ℓ i) hc.ne'
    rw [max_eq_left h1]
    exact Int.emod_add_mul_ediv _ _

end Cosets

section Analytic

/-- The exponent on a coset `x + cμ`: the part `a/c` of `γτ` leaves `e^{πi(a/c)|x|²}`, the part `−1/(c²τ')` is the theta
kernel at `x/c + μ`. -/
theorem coset_exponent (x μ : ℝⁿ) (a : ℤ) (c : ℕ) (hc : (c : ℝ) ≠ 0) (τ' : ℂ) (hτ' : τ' ≠ 0)
    (k1 k2 : ℤ) (h1 : inner ℝ x μ = k1) (h2 : ‖μ‖ ^ 2 = 2 * k2) :
    cexp ((Real.pi : ℂ) * I * ((‖x + (c : ℝ) • μ‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2)) =
      cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        cexp ((Real.pi : ℂ) * I * (-1 / τ') * ((‖(1 / (c : ℝ)) • x + μ‖ ^ 2 : ℝ) : ℂ)) := by
  have hn1 : ‖x + (c : ℝ) • μ‖ ^ 2 = ‖x‖ ^ 2 + 2 * c * k1 + c ^ 2 * (2 * k2) := by
    rw [norm_add_sq_real, inner_smul_right, h1, norm_smul, mul_pow, h2, Real.norm_natCast]; ring
  have hn2 : ‖(1 / (c : ℝ)) • x + μ‖ ^ 2 = ‖x‖ ^ 2 / c ^ 2 + 2 * k1 / c + 2 * k2 := by
    rw [norm_add_sq_real, inner_smul_left, h1, norm_smul, mul_pow, h2]
    simp only [RCLike.conj_to_real, Real.norm_eq_abs, abs_div, abs_one, Nat.abs_cast]
    field_simp
  rw [← Complex.exp_add]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have : (Real.pi : ℂ) * I * ((‖x + (c : ℝ) • μ‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) =
      ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖x‖ ^ 2 : ℝ) : ℂ) +
        (Real.pi : ℂ) * I * (-1 / τ') * ((‖(1 / (c : ℝ)) • x + μ‖ ^ 2 : ℝ) : ℂ)) +
        ((a * k1 + a * c * k2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [hn1, hn2]; push_cast; field_simp; ring
  rw [this, Complex.exp_add _ (((a * k1 + a * c * k2 : ℤ) : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem im_gamma_pos (a : ℤ) (c : ℕ) (τ' : ℂ) (hτ' : 0 < τ'.im) (hc : (c : ℝ) ≠ 0) :
    0 < ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2).im := by
  have h1 : (a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2 = (((a : ℝ) / c : ℝ) : ℂ) + (-1 / τ') / (((c : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_ofReal_im]
  exact div_pos (neg_one_div_im_pos hτ') (by positivity)

/-- **Splitting into cosets**: `Θ_L(a/c − 1/(c²τ')) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} θ_{L, x/c}(−1/τ')`. -/
theorem theta_cosets (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (a : ℤ) (c : ℕ) [NeZero c] (τ' : ℂ) (hτ' : 0 < τ'.im) :
    thetaSeries L ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) =
      ∑ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
        cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          thetaChar L ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (-1 / τ') := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hτ0 : τ' ≠ 0 := by rintro rfl; simp at hτ'
  have hs := summable_thetaTerm L (im_gamma_pos a c τ' hτ' hc)
  unfold thetaSeries
  rw [← (cosetEquiv L c).tsum_eq]
  have hs2 : Summable fun p => thetaTerm L ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) (cosetEquiv L c p) :=
    (cosetEquiv L c).summable_iff.2 hs
  rw [hs2.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold thetaChar
  rw [← tsum_mul_left]
  refine tsum_congr fun μ => ?_
  obtain ⟨k1, h1⟩ := hint (rep L c k) μ
  obtain ⟨k2, h2⟩ := hev μ
  have e := coset_exponent ((rep L c k : L) : ℝⁿ) (μ : ℝⁿ) a c hc τ' hτ0 k1 k2 h1 h2
  have hsm : ((c : ℤ) • (μ : ℝⁿ)) = ((c : ℝ) • (μ : ℝⁿ)) := by
    rw [← Int.cast_smul_eq_zsmul ℝ]; simp
  simp only [thetaTerm, cosetEquiv, Equiv.coe_fn_mk, Submodule.coe_add, Submodule.coe_smul_of_tower, hsm] at e ⊢
  convert e using 2 <;> ring

/-- The Gauss sum `G_c(a, m) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} e^{2πi⟨x, m⟩/c}`. -/
noncomputable def gaussSumL (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L] (c : ℕ) (a : ℤ) (m : ℝⁿ) : ℂ :=
  ∑ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
    cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
      cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) m)

/-- **The analytic half of Schoeneberg's theorem**: for `ad − bc = 1`, `c ≥ 1`, `τ' = τ + d/c`,
`Θ_L(γτ) = covol⁻¹ (τ'/i)^{n/2} ∑_{m ∈ L*} e^{πiτ'|m|²} G_c(a, m)`. -/
theorem theta_gamma (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaSeries L ((a * τ + b) / (c * τ + d)) =
      (1 / ZLattice.covolume L volume) * ((τ + d / c) / I) ^ ((n : ℂ) / 2) *
        ∑' m : DualLattice L, cexp ((Real.pi : ℂ) * I * (τ + d / c) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          gaussSumL L c a m := by
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  set τ' := τ + (d : ℂ) / c with hτ'
  have hτ'im : 0 < τ'.im := by
    have : τ' = τ + (((d : ℝ) / c : ℝ) : ℂ) := by rw [hτ']; push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero]; exact hτ
  have hτ'0 : τ' ≠ 0 := by rintro h; rw [h] at hτ'im; simp at hτ'im
  have hden : (c : ℂ) * τ + d ≠ 0 := by
    intro h
    have : τ' = 0 := by rw [hτ']; field_simp; linear_combination h
    exact hτ'0 this
  have hγ : (a * τ + b) / (c * τ + d) = (a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2 := by
    rw [hτ']
    have hd : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
    have h2 : τ + (d : ℂ) / c = (c * τ + d) / c := by field_simp
    have hden' : τ * c + d ≠ 0 := by rw [mul_comm]; exact hden
    rw [h2]
    field_simp
    linear_combination (-1 : ℂ) * hd
  rw [hγ, theta_cosets L hint hev a c τ' hτ'im]
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have hsd := summable_thetaTerm (DualLattice L) hτ'im
  simp only [thetaChar_S L _ hτ'im, gaussSumL]
  have hsum : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin (c : ℕ), Summable fun m : DualLattice L =>
      cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ)) := by
    intro k
    refine Summable.of_norm_bounded hsd.norm fun m => ?_
    rw [norm_mul, Complex.norm_exp (2 * Real.pi * I * _)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp [thetaTerm, mul_comm, mul_left_comm, mul_assoc]
  have e1 : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin (c : ℕ),
      cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        (1 / (ZLattice.covolume L volume : ℂ) * (τ' / I) ^ ((n : ℂ) / 2) *
          ∑' m : DualLattice L, cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
            cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ))) =
      1 / (ZLattice.covolume L volume : ℂ) * (τ' / I) ^ ((n : ℂ) / 2) *
        ∑' m : DualLattice L, cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          (cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
            cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ))) := by
    intro k; rw [tsum_mul_left]; ring
  simp only [e1]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun k _ => (hsum k).mul_left _]
  congr 1
  refine tsum_congr fun m => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Analytic

end RH.LevelTheta
