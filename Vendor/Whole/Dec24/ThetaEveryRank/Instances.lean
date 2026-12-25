import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.HarmThetaN
import Vendor.Whole.Dec24.ThetaEveryRank.Rational
import Vendor.Whole.Dec24.WittSixteen.ThetaEight
import Vendor.Whole.Dec24.WittSixteen.RealRoots
import Vendor.Whole.Dec24.NiemeierClasses.Design24
import Vendor.Oct31.Doubling

/-!
# Ranks 8, 16 and 24 as instances

Tom, 2026-12-25. The three rank-specific copies' statements, each written as `type_of%` of the existing theorem, proved from the
every-rank theorems of this folder and not from the copies.

* modularity: `weight4_instance`, `weight8_instance`, `weight12_instance`;
* the harmonic form: `harm8_instance`, `harm16_instance`, `harm24_instance`;
* the shells: `rLR_eight_instance`, `rLR_sixteen_instance`, `rL_eq_of_goodLat_instance`, `lattice_theta_instance`;
* the design identity: `rootDataR8_instance`, `rootDataR_instance`, `design_of_goodLat_instance`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open Complex UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm CongruenceSubgroup

/-! ## 1. Modularity -/

theorem hecke_gamma {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L₀] [IsZLattice ℝ L₀]
    (hE : SPPort.SpherePacking.RankN.EvenNormSq L₀) (hU : SPPort.SpherePacking.RankN.Unimodular L₀) {w : ℤ}
    (hw : (n : ℤ) = 2 * w) : ∃ f : ModularForm Γ(1) w,
      ∀ z : ℍ, f z = SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaSeries L₀ z := by
  have h := hecke_submodule L₀ hE hU hw
  rw [← CongruenceSubgroup.Gamma_one_coe_eq_SL] at h
  exact ⟨h.choose, h.choose_spec.1⟩

theorem weight4_instance : type_of%
    @SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify.NiemeierRootless.thetaSeries_is_modularForm_weight4 :=
  fun L _ _ hE hU => hecke_gamma L hE hU (w := 4) (by norm_num)

theorem weight8_instance : type_of%
    @SPPort.SpherePacking.Dim16.Uniqueness.RigidityClassify.NiemeierRootless.thetaSeries_is_modularForm_weight8 :=
  fun L _ _ hE hU => hecke_gamma L hE hU (w := 8) (by norm_num)

theorem weight12_instance : type_of%
    @SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless.thetaSeries_is_modularForm_weight12 :=
  fun L _ _ hE hU => hecke_gamma L hE hU (w := 12) (by norm_num)

theorem harm_gamma {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (a b : EuclideanSpace ℝ (Fin n))
    [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : SPPort.SpherePacking.RankN.EvenNormSq L₀)
    (hU : SPPort.SpherePacking.RankN.Unimodular L₀) (hab : ‖a‖ = ‖b‖) {w : ℤ} (hw : (n : ℤ) = 2 * w) :
    ∃ f : ModularForm Γ(1) (w + 2), ∀ z : ℍ, f z = wSeries L₀ (Pw a b) z := by
  obtain ⟨f, -, hf, -⟩ := harm_isCuspForm L₀ a b hE hU hab hw
  have h : ∃ f : ModularForm 𝒮ℒ (w + 2), ∀ z : ℍ, f z = wSeries L₀ (Pw a b) z := ⟨f, hf⟩
  rwa [← CongruenceSubgroup.Gamma_one_coe_eq_SL] at h

theorem harm8_instance : type_of% @RH.WittSixteen.Harm8.harm_isModularForm :=
  fun L a b _ _ hE hU hab => harm_gamma L a b hE hU hab (w := 4) (by norm_num)

theorem harm16_instance : type_of% @RH.WittSixteen.Harm.harm_isModularForm :=
  fun L a b _ _ hE hU hab => harm_gamma L a b hE hU hab (w := 8) (by norm_num)

theorem harm24_instance : type_of% @RH.NiemeierClasses.Harm.harm_isModularForm :=
  fun L a b _ _ hE hU hab => harm_gamma L a b hE hU hab (w := 12) (by norm_num)

/-! ## 2. The shells -/

theorem E4_coeff (m : ℕ) (hm : 1 ≤ m) : (qExpansion 1 E₄).coeff m = 240 * (ArithmeticFunction.sigma 3 m : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, if_neg (by omega)]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem E4_sq_coeff (m : ℕ) (hm : 1 ≤ m) :
    (qExpansion 1 E₄ ^ 2).coeff m = 480 * (ArithmeticFunction.sigma 7 m : ℂ) := by
  have h : (⇑(e4pow 2) : ℍ → ℂ) = ⇑RH.Doubling.E8 := by
    funext z
    rw [e4pow_apply]
    exact RH.Doubling.E4_sq_eq_E8_vendored z
  rw [← qExpansion_e4pow, h, RH.Doubling.qExpansion_E8_eq_vendored, map_add, PowerSeries.coeff_C_mul,
    RH.Doubling.coeff_B7_vendored, PowerSeries.coeff_one, if_neg (by omega), zero_add]

theorem rLR_eight_instance : type_of% @RH.WittSixteen.rLR_eight := by
  intro L heven hdual m hm
  have h := (theta_eq_E4_pow (k := 1) rfl (by norm_num) (L := L) ⟨heven, hdual⟩).2 m
  rw [pow_one, E4_coeff m hm] at h
  have h2 : cnt L m = 240 * ArithmeticFunction.sigma 3 m := by exact_mod_cast h
  exact h2

theorem rLR_sixteen_instance : type_of% @RH.WittSixteen.rLR_sixteen := by
  intro L heven hdual m hm
  have h := (theta_eq_E4_pow (k := 2) rfl (by norm_num) (L := L) ⟨heven, hdual⟩).2 m
  rw [E4_sq_coeff m hm] at h
  have h2 : cnt L m = 480 * ArithmeticFunction.sigma 7 m := by exact_mod_cast h
  exact h2

/-- The rational shell counts `rL` of `RH.PlaneJoins`, at every rank. -/
theorem cnt_realOf_rL {n : ℕ} (A : AddSubgroup (Fin n → ℚ)) (m : ℕ) : cnt (realOf A) m = RH.PlaneJoins.rL A m := by
  rw [cnt_realOf, RH.PlaneJoins.rL]
  congr 1
  ext x
  simp only [RH.PlaneJoins.shellL, Set.mem_ofPred_eq, RH.AbsoluteShtuka.halfDot_apply]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by rw [h]; ring⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, by linarith⟩

/-- The rational theta function `thetaL` of `RH.PlaneJoins`, at every rank; on `latA gen` it is `thetaA gen`. -/
theorem theta_realOf {n : ℕ} (A : AddSubgroup (Fin n → ℚ)) (τ : ℂ) : Theta (realOf A) τ = RH.PlaneJoins.thetaL A τ := by
  let e : A ≃ realOf A := Equiv.ofBijective (fun x => ⟨castR n x, mem_realOf.2 ⟨x, x.2, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (castR_injective (congrArg Subtype.val h)), fun v => by
      obtain ⟨x, hx, h⟩ := mem_realOf.1 v.2
      exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  rw [Theta, RH.PlaneJoins.thetaL, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  show Complex.exp ((Real.pi : ℂ) * Complex.I * (((castR n x ⬝ᵥ castR n x) / 2 : ℝ) : ℂ) * τ) = _
  rw [castR_dot, RH.AbsoluteShtuka.halfDot_apply]
  congr 1
  push_cast
  ring

theorem ratEvenUni_of {n : ℕ} {A : AddSubgroup (Fin n → ℚ)} (h1 : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (h2 : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t) (h3 : ∀ x : Fin n → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    RatEvenUni A := ⟨h2, fun x => ⟨h3 x, fun hx y hy => h1 x hx y hy⟩⟩

theorem rL_eq_of_goodLat_instance : type_of% @RH.WittSixteen.rL_eq_of_goodLat := by
  intro A B hA hB N
  rw [← cnt_realOf_rL, ← cnt_realOf_rL]
  exact (theta_eq_of_lt (by norm_num) (evenUni_realOf (ratEvenUni_of hA.integral hA.even hA.dual))
    (evenUni_realOf (ratEvenUni_of hB.integral hB.even hB.dual))).2 N

/-- `Θ_Λ = E₄³ − 720 Δ`. -/
theorem thetaLeech_eq_oneCusp : RH.LeechLock.ThetaLeech = oneCusp 3 le_rfl 0 :=
  (RH.LeechLock.leech_theta_unique _
    (by rw [oneCusp_coeff, (e4pow_coeff 3).1, (e4Delta_coeff 3 le_rfl).1]; norm_num)
    (by rw [oneCusp_coeff, (e4pow_coeff 3).2.1, (e4Delta_coeff 3 le_rfl).2.1]; norm_num)).symm

theorem oneCusp_three (N : ℂ) (z : ℍ) :
    oneCusp 3 le_rfl N z = RH.LeechLock.ThetaLeech z + N * ModularForm.discriminant z := by
  rw [thetaLeech_eq_oneCusp]
  show e4pow 3 z + (N - 240 * ((3 : ℕ) : ℂ)) * e4Delta 3 _ z =
    e4pow 3 z + (0 - 240 * ((3 : ℕ) : ℂ)) * e4Delta 3 _ z + N * ModularForm.discriminant z
  rw [e4Delta_apply]
  simp only [Nat.sub_self, pow_zero, one_mul]
  ring

/-- **Rank 24: `Θ_L = Θ_Λ + N Δ`**, for `L ⊂ ℝ²⁴` with `½ x · y`. -/
theorem theta24 {L : AddSubgroup (Fin 24 → ℝ)} (hL : EvenUni L) (z : ℍ) :
    Theta L z = RH.LeechLock.ThetaLeech z + (cnt L 1 : ℂ) * ModularForm.discriminant z := by
  rw [← oneCusp_three, ← latMF_oneCusp rfl le_rfl (by norm_num) hL (by norm_num), latMF_apply]

theorem lattice_theta_instance : type_of% @RH.PlaneJoins.lattice_theta := by
  intro L hE hU τ
  have := RH.PlaneJoins.discrete_of_even hE
  have : IsZLattice ℝ L :=
    SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.IsZLatticeOfUnimodular.isZLattice_of_unimodular_work
      (L := L) hU
  obtain ⟨f, hf, hc⟩ := hecke_submodule (n := 24) L hE hU (w := 4 * ((3 : ℕ) : ℤ)) (by norm_num)
  have hr : ∀ m, (shell L m).card = RH.PlaneJoins.rR L m := fun m =>
    (Set.ncard_eq_toFinset_card _ (shell_finite L m)).symm
  have he : f = oneCusp 3 le_rfl (RH.PlaneJoins.rR L 1) := by
    refine eq_of_coeff_le _ _ fun m hm => ?_
    have hm' : m ≤ 1 := hm
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · rw [hc, shell_zero, oneCusp_coeff, (e4pow_coeff 3).1, (e4Delta_coeff 3 le_rfl).1]
      simp
    · rw [hc, hr, oneCusp_coeff, (e4pow_coeff 3).2.1, (e4Delta_coeff 3 le_rfl).2.1]
      ring
  rw [← oneCusp_three, ← he, hf]
  rfl

/-! ## 3. The design identity -/

theorem rootDataR8_instance : type_of% @RH.WittSixteen.rootDataR8_of_evenUnimodular := by
  intro L heven hdual
  have hL : EvenUni L := ⟨heven, hdual⟩
  have h1 : cnt L 1 = 240 := by
    have h := rLR_eight_instance heven hdual 1 le_rfl
    rw [show ArithmeticFunction.sigma 3 1 = 1 by simp [ArithmeticFunction.sigma_apply]] at h
    exact h
  have hset : RH.WittSixteen.rootsOfR8 L = {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := by
    ext r
    simp [RH.WittSixteen.rootsOfR8]
  refine ⟨by rw [hset]; exact count_finite hL 1, by rw [hset]; exact h1, fun x => ?_⟩
  have h := design_roots_ranks (Or.inl rfl) hL x
  rw [h1] at h
  refine Eq.trans h ?_
  push_cast
  ring

theorem rootDataR_instance : type_of% @RH.WittSixteen.rootDataR_of_evenUnimodular := by
  intro L heven hdual
  have hL : EvenUni L := ⟨heven, hdual⟩
  have h1 : cnt L 1 = 480 := by
    have h := rLR_sixteen_instance heven hdual 1 le_rfl
    rw [show ArithmeticFunction.sigma 7 1 = 1 by simp [ArithmeticFunction.sigma_apply]] at h
    exact h
  have hset : RH.WittSixteen.rootsOfR L = {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := by
    ext r
    simp [RH.WittSixteen.rootsOfR]
  refine ⟨by rw [hset]; exact count_finite hL 1, by rw [hset]; exact h1, fun x => ?_⟩
  have h := design_roots_ranks (Or.inr (Or.inl rfl)) hL x
  rw [h1] at h
  refine Eq.trans h ?_
  push_cast
  ring

/-- The design identity for a lattice of `ℚⁿ`, `n = 8, 16, 24`. -/
theorem design_rat {n : ℕ} (hn : n = 8 ∨ n = 16 ∨ n = 24) {A : AddSubgroup (Fin n → ℚ)} (hA : RatEvenUni A)
    (x : Fin n → ℚ) :
    ∑ᶠ r ∈ {r | r ∈ A ∧ r ⬝ᵥ r = 4}, (r ⬝ᵥ x) ^ 2 = 4 * (RH.PlaneJoins.rL A 1 : ℚ) / n * (x ⬝ᵥ x) := by
  have hL := evenUni_realOf hA
  have h := design_roots_ranks hn hL (castR n x)
  have himg : {r | r ∈ realOf A ∧ r ⬝ᵥ r = 4} = castR n '' {r | r ∈ A ∧ r ⬝ᵥ r = 4} := by
    ext v
    constructor
    · rintro ⟨hv, hr⟩
      obtain ⟨r, hrA, rfl⟩ := mem_realOf.1 hv
      refine ⟨r, ⟨hrA, ?_⟩, rfl⟩
      rw [castR_dot] at hr
      exact_mod_cast hr
    · rintro ⟨r, ⟨hrA, hr⟩, rfl⟩
      refine ⟨mem_realOf.2 ⟨r, hrA, rfl⟩, ?_⟩
      rw [castR_dot, hr]
      norm_num
  have hfin : {r : Fin n → ℚ | r ∈ A ∧ r ⬝ᵥ r = 4}.Finite := by
    have h1 := count_finite hL 1
    rw [Nat.cast_one, mul_one, himg] at h1
    exact h1.of_finite_image castR_injective.injOn
  rw [himg, finsum_mem_image castR_injective.injOn, finsum_mem_eq_finite_toFinset_sum _ hfin, castR_dot,
    cnt_realOf_rL] at h
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [castR_dot] at h
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact h

theorem design_of_goodLat_instance : type_of% @RH.NiemeierClasses.design_of_goodLat := by
  intro A hA x
  have h := design_rat (Or.inr (Or.inr rfl)) (ratEvenUni_of hA.integral hA.even hA.dual) x
  refine Eq.trans h ?_
  push_cast
  ring

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.hecke_gamma
#print axioms RH.ThetaEveryRank.weight4_instance
#print axioms RH.ThetaEveryRank.weight8_instance
#print axioms RH.ThetaEveryRank.weight12_instance
#print axioms RH.ThetaEveryRank.harm_gamma
#print axioms RH.ThetaEveryRank.harm8_instance
#print axioms RH.ThetaEveryRank.harm16_instance
#print axioms RH.ThetaEveryRank.harm24_instance
#print axioms RH.ThetaEveryRank.E4_coeff
#print axioms RH.ThetaEveryRank.E4_sq_coeff
#print axioms RH.ThetaEveryRank.rLR_eight_instance
#print axioms RH.ThetaEveryRank.rLR_sixteen_instance
#print axioms RH.ThetaEveryRank.cnt_realOf_rL
#print axioms RH.ThetaEveryRank.theta_realOf
#print axioms RH.ThetaEveryRank.ratEvenUni_of
#print axioms RH.ThetaEveryRank.rL_eq_of_goodLat_instance
#print axioms RH.ThetaEveryRank.thetaLeech_eq_oneCusp
#print axioms RH.ThetaEveryRank.oneCusp_three
#print axioms RH.ThetaEveryRank.theta24
#print axioms RH.ThetaEveryRank.lattice_theta_instance
#print axioms RH.ThetaEveryRank.rootDataR8_instance
#print axioms RH.ThetaEveryRank.rootDataR_instance
#print axioms RH.ThetaEveryRank.design_rat
#print axioms RH.ThetaEveryRank.design_of_goodLat_instance
