import Vendor.Whole.Dec20.LisiTriality.DefectAll
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau
import Vendor.Oct31.Doubling

/-!
# The harmonic theta series of `E8` in every degree, and the degree-12 moment as `Δ·E₄`

`RH.E8Harmonic` (Dec18, `E8HarmonicTheta.lean`) proves, for every degree `k`, the two transformation laws of
`harmSum k τ = ∑_{x ∈ E8} (x₀ + i x₁)ᵏ e^{πiτ|x|²/4}` (doubled coordinates): `harmSum_S` and `harmSum_add_one`, with
holomorphy (`differentiableOn_harmSum`) and the bound (`summable_harmTerm`). It builds the form only at `k = 8`
(`thetaUMF`, `Θ_u = 120 Δ`). Here the same construction is made for every `k`:

* `thetaK k : ModularForm 𝒮ℒ (k + 4)`, `Θ_k = ∑_{v ∈ E8} (v₀ + iv₁)ᵏ q^{|v|²/2}` (`v = x/2`), with `q`-coefficients
  `harmCoeffK k n = ∑_{|v|² = 2n} (v₀ + iv₁)ᵏ` (`thetaK_coeff`), constant term `0` for `k ≥ 1` (`harmCoeffK_zero`).
* On the shells of `RH.E8Anisotropy`: `∑_{S_n} (y₀ + i y₁)ᵏ = 2ᵏ harmCoeffK k n` (`shell_harm`).
* `k = 4`: `Θ_4` is a cusp form of weight 8 < 12, so `0`, and `∑_{S_n} (y₀ + i y₁)⁴ = 0` on every shell
  (`shell_harm_four`).
* `k = 12`: `Θ_12` is a cusp form of weight 16, `Δ` times a weight-4 form (`CuspForm.discriminantEquiv`), so
  `Δ` times a multiple of `E₄` (`levelOne_weight_four_rank_one`). The multiple is read at `q¹`: the 240 roots give
  `∑ (x₀ + i x₁)¹² = −860160 = 4096·(−210)` (`sum_roots_gauss_twelve`, kernel computation in `ℤ[i]`). Hence
  `∑_{S_n} (y₀ + i y₁)¹² = −860160 a(n)`, `a(n)` the coefficients of `ΔE₄` (`shell_harm_twelve`), with
  `a(n) = ∑_{i ≤ n} τ(i) e₄(n − i)` (`aDE_eq`), `a = 1, 216, −3348` at `n = 1, 2, 3`.
-/

set_option autoImplicit false

namespace RH.DimensionVelocity.HarmTheta

open Complex ModularForm RH.E8Harmonic
open scoped Real MatrixGroups

/-! ## The form `Θ_k` for every degree `k` -/

/-- `Θ_k(τ) = ∑_{v ∈ E8} (v₀ + iv₁)ᵏ e^{πiτ|v|²}` (`v = x/2`). -/
noncomputable def thetaKfun (k : ℕ) (τ : ℂ) : ℂ := harmSum k τ / 2 ^ k

theorem thetaKfun_S (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) : thetaKfun k (-1 / τ) = τ ^ (k + 4) * thetaKfun k τ := by
  rw [thetaKfun, thetaKfun, harmSum_S k hτ]; ring

theorem thetaKfun_add_one (k : ℕ) (τ : ℂ) : thetaKfun k (τ + 1) = thetaKfun k τ := by
  rw [thetaKfun, thetaKfun, harmSum_add_one]

/-- `Θ_k` on the upper half plane. -/
noncomputable def thetaKH (k : ℕ) (τ : UpperHalfPlane) : ℂ := thetaKfun k τ

theorem thetaKH_slash_T (k : ℕ) : thetaKH k ∣[((k : ℤ) + 4)] ModularGroup.T = thetaKH k := by
  funext τ
  rw [slash_action_eq'_iff, thetaKH, thetaKH, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, thetaKfun_add_one]
  simp

theorem thetaKH_slash_S (k : ℕ) : thetaKH k ∣[((k : ℤ) + 4)] ModularGroup.S = thetaKH k := by
  funext τ
  rw [slash_action_eq'_iff, thetaKH, thetaKH, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], thetaKfun_S k τ.im_pos]
  have hw : ((k : ℤ) + 4) = ((k + 4 : ℕ) : ℤ) := by push_cast; ring
  rw [hw, zpow_natCast]
  simp

theorem thetaKH_slash (k : ℕ) (γ : SL(2, ℤ)) : thetaKH k ∣[((k : ℤ) + 4)] γ = thetaKH k :=
  SlashInvariantForm.slash_action_generators_SL2Z (thetaKH_slash_S k) (thetaKH_slash_T k) γ

open RH.Thesis.PackingE8 in
/-- The `q`-coefficients of `Θ_k`: `∑_{v ∈ E8, |v|² = 2n} (v₀ + iv₁)ᵏ`. -/
noncomputable def harmCoeffK (k n : ℕ) : ℂ :=
  ∑' x : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n}, (dotU x / 2) ^ k

open RH.Thesis.PackingE8 in
/-- **The `q`-expansion of `Θ_k`**: `Θ_k(τ) = ∑ₙ harmCoeffK k n · qⁿ`. -/
theorem hasSum_thetaK_qExpansion (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ harmCoeffK k n • Function.Periodic.qParam 1 τ ^ n) (thetaKfun k τ) := by
  let N : (Fin 8 → ℤ) → ℕ := fun x ↦ ((∑ i, x i ^ 2) / 8).toNat
  have h := ((summable_harmTerm k hτ).hasSum.div_const (2 ^ k)).tsum_fiberwise N
  refine h.congr_fun fun n ↦ ?_
  set A : Set (Fin 8 → ℤ) := {x | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} with hAdef
  have hind : (N ⁻¹' {n}).indicator (fun x ↦ harmTerm k τ x / 2 ^ k) =
      A.indicator (fun x ↦ (dotU x / 2) ^ k * Function.Periodic.qParam 1 τ ^ n) := by
    funext x
    by_cases hx : InE8 x
    · obtain ⟨m, hm⟩ := RH.E8Modular.eight_dvd_of_inE8 hx
      have hNx : N x = m.toNat := by simp [N, hm]
      have hmem : x ∈ A ↔ x ∈ N ⁻¹' {n} := by
        simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hNx, hm, hx, true_and]
        have hk0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
        omega
      by_cases hA : x ∈ A
      · rw [Set.indicator_of_mem (hmem.mp hA), Set.indicator_of_mem hA, harmTerm, if_pos hx, hA.2,
          Function.Periodic.qParam, ← Complex.exp_nat_mul, div_pow]
        push_cast
        rw [show (π : ℂ) * I * τ * (8 * (n : ℂ)) / 4 = (n : ℂ) * (2 * π * I * τ / 1) by ring]
        ring
      · rw [Set.indicator_of_notMem (fun h ↦ hA (hmem.mpr h)), Set.indicator_of_notMem hA]
    · have hA : x ∉ A := fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hA]
      by_cases hN : x ∈ N ⁻¹' {n}
      · rw [Set.indicator_of_mem hN, harmTerm, if_neg hx, zero_div]
      · rw [Set.indicator_of_notMem hN]
  rw [tsum_subtype (N ⁻¹' {n}) (fun x ↦ harmTerm k τ x / 2 ^ k), hind,
    ← tsum_subtype A (fun x ↦ (dotU x / 2) ^ k * Function.Periodic.qParam 1 τ ^ n), tsum_mul_right, smul_eq_mul,
    harmCoeffK]

/-- **`Θ_k` is a modular form of weight `k + 4` for `SL₂(ℤ)`**, for every `k`. -/
noncomputable def thetaK (k : ℕ) : ModularForm 𝒮ℒ ((k : ℤ) + 4) where
  toFun := thetaKH k
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact thetaKH_slash k A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := thetaKfun k)
      (fun z hz ↦ ((differentiableOn_harmSum k z hz).div_const (2 ^ k))) fun z hz ↦ ?_
    simp [thetaKH, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [thetaKH_slash k γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      fun τ ↦ hasSum_thetaK_qExpansion k τ.im_pos

theorem thetaK_coeff (k n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑(thetaK k)) = harmCoeffK k n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaK k)
    (fun τ ↦ hasSum_thetaK_qExpansion k τ.im_pos) n).symm

/-- `Θ_k` has constant term `0` for `k ≥ 1`: the only vector of norm `0` is `0`, and `(0·u)ᵏ = 0`. -/
theorem harmCoeffK_zero {k : ℕ} (hk : 1 ≤ k) : harmCoeffK k 0 = 0 := by
  unfold harmCoeffK
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  obtain ⟨-, h⟩ := x.2
  have h' : ∑ i, (x : Fin 8 → ℤ) i ^ 2 = 0 := by simpa using h
  have hx : ∀ i, (x : Fin 8 → ℤ) i = 0 := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((x : Fin 8 → ℤ) j))).mp h' i
      (Finset.mem_univ i)
    simpa using this
  have hd : dotU (x : Fin 8 → ℤ) = 0 := by simp [dotU, hx]
  rw [hd, zero_div, zero_pow (by omega)]

/-! ## On the shells -/

/-- The vectors of `E8` of norm `2n` (doubled coordinates) are the shell `e8ShellDbl n`. -/
theorem set_eq_shell (n : ℕ) :
    {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} = ↑(RH.E8Anisotropy.e8ShellDbl n) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, RH.E8Anisotropy.mem_e8ShellDbl]
  exact Iff.rfl

/-- **`∑_{S_n} (y₀ + i y₁)ᵏ = 2ᵏ harmCoeffK k n`** on every shell, in every degree. -/
theorem shell_harm (k n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, RH.E8Harmonic.dotU x ^ k = 2 ^ k * harmCoeffK k n := by
  rw [harmCoeffK, set_eq_shell,
    Finset.tsum_subtype' (RH.E8Anisotropy.e8ShellDbl n) (fun x ↦ (dotU x / 2) ^ k)]
  simp only [div_pow, ← Finset.sum_div]
  field_simp

/-! ## Degree 4: a cusp form of weight 8, so zero -/

theorem thetaK_four_eq_zero : thetaK 4 = 0 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaK 4)) = 0 := by
    rw [thetaK_coeff, harmCoeffK_zero (by norm_num)]
  have hr : Module.rank ℂ (CuspForm 𝒮ℒ (((4 : ℕ) : ℤ) + 4)) = 0 :=
    CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)
  have hc : ModularForm.toCuspForm (thetaK 4) h0 = 0 := rank_zero_iff_forall_zero.mp hr _
  ext τ
  have := congrArg (fun f : CuspForm 𝒮ℒ (((4 : ℕ) : ℤ) + 4) ↦ f τ) hc
  simpa using this

/-- **`∑_{S_n} (y₀ + i y₁)⁴ = 0`** on every shell of `E8`. -/
theorem shell_harm_four (n : ℕ) : ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, RH.E8Harmonic.dotU x ^ 4 = 0 := by
  rw [shell_harm, ← thetaK_coeff, thetaK_four_eq_zero]
  simp [UpperHalfPlane.qExpansion_zero]

/-! ## `Δ·E₄`, the cusp form of weight 16 -/

/-- `Δ E₄ ∈ S₁₆`. -/
noncomputable def deltaE4 : CuspForm 𝒮ℒ 16 := CuspForm.ofMulDiscriminant (k := 16) ModularForm.E₄

/-- The `q`-coefficients of `Δ E₄`. -/
noncomputable def aDE (n : ℕ) : ℂ := PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑deltaE4)

/-- The `q`-coefficients of `E₄`: `e₄(0) = 1`, `e₄(m) = 240 σ₃(m)` for `m ≥ 1`. -/
noncomputable def e4c (m : ℕ) : ℂ := if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℂ)

theorem e4c_zero : e4c 0 = 1 := by simp [e4c]

theorem e4c_of_pos {m : ℕ} (hm : 1 ≤ m) : e4c m = 240 * (ArithmeticFunction.sigma 3 m : ℂ) := by
  rw [e4c, if_neg (by omega)]

theorem coeff_E4 (m : ℕ) : PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₄) = e4c m := by
  rw [RH.Doubling.qExpansion_E4_eq_vendored, map_add, PowerSeries.coeff_C_mul, RH.Doubling.coeff_B3_vendored,
    PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [e4c]
  · rw [if_neg hm.ne', e4c_of_pos hm, zero_add]

theorem qExpansion_deltaE4 :
    UpperHalfPlane.qExpansion 1 ⇑deltaE4 =
      UpperHalfPlane.qExpansion 1 ModularForm.discriminant * UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₄ := by
  have hD : (⇑deltaE4 : UpperHalfPlane → ℂ) = ⇑CuspForm.discriminant * ⇑ModularForm.E₄ := by
    funext z
    rw [deltaE4, CuspForm.ofMulDiscriminant_apply, Pi.mul_apply, CuspForm.coe_discriminant]
  rw [hD, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL CuspForm.discriminant ModularForm.E₄,
    CuspForm.coe_discriminant]

/-- **`a(n) = ∑_{i ≤ n} τ(i) e₄(n − i)`**, the coefficients of `Δ E₄`. -/
theorem aDE_eq (n : ℕ) :
    aDE n = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * e4c (n - i) := by
  rw [aDE, qExpansion_deltaE4, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_E4]
  rfl

theorem heckeTau_eq_leech (n : ℕ) : RH.HeckeTau.tau n = RH.LeechLock.tau n := by
  rw [RH.LisiTriality.leechTau_eq]; rfl

theorem heckeTau_zero : RH.HeckeTau.tau 0 = 0 := RH.Doubling.Delta_coeff_zero_vendored

theorem heckeTau_one : RH.HeckeTau.tau 1 = 1 := by
  rw [heckeTau_eq_leech, RH.LeechLock.tau_one]

theorem heckeTau_two : RH.HeckeTau.tau 2 = -24 := by
  rw [heckeTau_eq_leech, RH.LeechLock.tau_two]

theorem heckeTau_three : RH.HeckeTau.tau 3 = 252 := by
  rw [heckeTau_eq_leech, RH.LeechLock.tau_three]

theorem sigma3_one : ArithmeticFunction.sigma 3 1 = 1 := by decide

theorem sigma3_two : ArithmeticFunction.sigma 3 2 = 9 := by decide

theorem aDE_one : aDE 1 = 1 := by
  rw [aDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one]
  norm_num [e4c_zero]

theorem aDE_two : aDE 2 = 216 := by
  rw [aDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two]
  norm_num [e4c_zero, e4c_of_pos, sigma3_one]

theorem aDE_three : aDE 3 = -3348 := by
  rw [aDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two,
    heckeTau_three]
  norm_num [e4c_zero, e4c_of_pos, sigma3_one, sigma3_two]

/-! ## Degree 12: `Θ_12 = −210 Δ E₄` -/

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x₀ + ix₁)¹² = −860160` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_gauss_twelve : ∑ x ∈ e8RootsDbl, (⟨x 0, x 1⟩ : GaussianInt) ^ 12 = ⟨-860160, 0⟩ := by
  decide +kernel

/-- `∑_{v root of E8} (v₀ + iv₁)¹² = −210`. -/
theorem harmCoeffK_twelve_one : harmCoeffK 12 1 = -210 := by
  unfold harmCoeffK
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotU x / 2) ^ 12)]
  have hd : ∀ x : Fin 8 → ℤ, dotU x = GaussianInt.toComplex ⟨x 0, x 1⟩ := fun x ↦ by
    simp [dotU, GaussianInt.toComplex_def]; ring
  simp only [div_pow, ← Finset.sum_div, hd, ← map_pow, ← map_sum, sum_roots_gauss_twelve]
  simp [GaussianInt.toComplex_def]
  norm_num

theorem E4_ne_zero : (ModularForm.E₄ : ModularForm 𝒮ℒ 4) ≠ 0 := fun h ↦ by
  have h1 := ModularForm.E₄_qExpansion_coeff_one
  rw [h] at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

/-- `Θ_12 = c Δ E₄` for some `c`, at the level of `q`-expansions: the cusp form `Θ_12` of weight 16 is `Δ` times a
weight-4 form, a multiple of `E₄`. -/
theorem exists_qExpansion_thetaK_twelve :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaK 12) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE4 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaK 12)) = 0 := by
    rw [thetaK_coeff, harmCoeffK_zero (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaK 12) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaK 12) h0) with hg
  set g4 : ModularForm 𝒮ℒ 4 := ModularForm.mcast (by norm_num) g with hg4
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E4_ne_zero).mp hrank g4
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑ModularForm.E₄ := by
    have : (⇑g4 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE4, mul_smul_comm]

/-- **`Θ_12 = −210 Δ E₄`**, coefficientwise: `harmCoeffK 12 n = −210 a(n)`. -/
theorem harmCoeffK_twelve (n : ℕ) : harmCoeffK 12 n = -210 * aDE n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaK_twelve
  have hcoef : ∀ m, harmCoeffK 12 m = c * aDE m := fun m ↦ by
    rw [← thetaK_coeff, hc, map_smul, smul_eq_mul, aDE]
  have hc1 : c = -210 := by
    have h1 := hcoef 1
    rw [harmCoeffK_twelve_one, aDE_one, mul_one] at h1
    exact h1.symm
  rw [hcoef, hc1]

/-- **`∑_{S_n} (y₀ + i y₁)¹² = −860160 a(n)`** on every shell of `E8`, `a(n)` the `q`-coefficients of `Δ E₄`. -/
theorem shell_harm_twelve (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, RH.E8Harmonic.dotU x ^ 12 = -860160 * aDE n := by
  rw [shell_harm, harmCoeffK_twelve]
  ring

end RH.DimensionVelocity.HarmTheta

#print axioms RH.DimensionVelocity.HarmTheta.thetaK
#print axioms RH.DimensionVelocity.HarmTheta.thetaK_coeff
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_zero
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_four
#print axioms RH.DimensionVelocity.HarmTheta.thetaK_four_eq_zero
#print axioms RH.DimensionVelocity.HarmTheta.deltaE4
#print axioms RH.DimensionVelocity.HarmTheta.sum_roots_gauss_twelve
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_twelve
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_twelve
#print axioms RH.DimensionVelocity.HarmTheta.aDE_eq
#print axioms RH.DimensionVelocity.HarmTheta.aDE_one
#print axioms RH.DimensionVelocity.HarmTheta.aDE_two
#print axioms RH.DimensionVelocity.HarmTheta.aDE_three
