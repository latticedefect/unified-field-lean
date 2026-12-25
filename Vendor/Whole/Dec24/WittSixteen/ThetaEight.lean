import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RootData8
import Vendor.Whole.Dec24.WittSixteen.HarmTheta8
import Vendor.Whole.Dec24.WittSixteen.SP8.QExpansionCoeff
import Vendor.Whole.Dec24.WittSixteen.SP8.DualSelf
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.EisensteinBase
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.CuspFormIsoModforms
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.QExpansionLemmas.QExpansionAlgebra
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.CodeLadder.CodeLadder

/-!
# The theta half of "`E8` is the only even unimodular lattice of rank 8"

Tom, 2026-12-25. Rank 8 of the argument of `RealRoots.lean` / `ThetaRoots.lean` (rank 16), with the numbers changed: the
theta series of an even unimodular lattice of rank 8 (form `½ x · y`) is a modular form of weight 4 for `SL₂(ℤ)`
(`SP8/`, the rank-8 copy of the Sphere-Packing corpus' Poisson argument), weight 4 has no cusp forms, so it is the
corpus' `E₄` (`SPPort.E4_q_exp`): `thetaCoeff_eq_E4`, hence `rLR_eight` (`#{x · x = 4m} = 240 σ₃(m)`, `m ≥ 1`) and 240
roots. The theta series with the harmonic coefficient `⟨v, a⟩² − ⟨v, b⟩²`, `‖a‖ = ‖b‖`, has weight 6 and is a cusp form,
hence zero (`RH.WittSixteen.Harm8.shell_sum_harm_eq_zero`, `HarmTheta8.lean`); the trace `Σ_j T(e_j) = 2 · 240` gives
`Σ_{‖v‖² = 2} ⟨v, a⟩² = 60 ‖a‖²` (`Eight.design`), that is `Σ_r (r · x)² = 120 (x · x)`.

* `rootDataR8_of_evenUnimodular`: every even unimodular lattice of `ℝ⁸` (`RH.GlobalShtuka.IsEvenUnimodular` unfolded).
* `rootData8_of_evenUnimodular`: every even unimodular lattice of `ℚ⁸`, through `x ↦ (x : ℝ)` (`latQ`): the image is
  self-dual in `ℝ⁸` because a real vector with even products against `A` is rational (`ratQ_of_dot`, `A` spans `ℚ⁸`
  by `spanQ_top`).
* `rootData8_e8`: the instance `RH.AbsoluteShtuka.e8` (`cA`), self-dual by `RH.CodeLadder.even_unimodular_of_code`
  for the Hamming code (`ham_orth`, `ham_R`, `ham_rows`, `constrA_hamGen`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen

namespace Eight

open SPPort.SpherePacking.Rank8 SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace CongruenceSubgroup MatrixGroups

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-! ## 1. The theta series of an even unimodular lattice of `EuclideanSpace ℝ (Fin 8)` is `E₄` -/

/-- **The theta coefficients are those of `E₄`**: the theta series is a modular form of weight 4 with constant term 1, and
weight 4 has no cusp forms. -/
theorem thetaCoeff_eq_E4 (L₀ : Submodule ℤ ℝ⁸) [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : EvenNormSq L₀)
    (hU : Unimodular L₀) (N : ℕ) :
    ((thetaCoeff L₀ N : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 SPPort.E₄).coeff N := by
  obtain ⟨f, hf⟩ := NiemeierRootless.thetaSeries_is_modularForm_weight4 L₀ hE hU
  have h0 := NiemeierRootless.qExpansion_coeff_zero_thetaSeries L₀ hE f hf
  have hcusp : SPPort.IsCuspForm Γ(1) 4 (f - SPPort.E₄) := by
    rw [SPPort.IsCuspForm_iff_coeffZero_eq_zero]
    have hq := SPPort.qExpansion_sub1 f SPPort.E₄
    rw [ModularForm.coe_sub, hq]
    simp only [map_sub, h0, SPPort.E4_q_exp_zero, sub_self]
  have hfeq : f = SPPort.E₄ := sub_eq_zero.1 (SPPort.IsCuspForm_weight_lt_eq_zero 4 (by norm_num) _ hcusp)
  have hc := NiemeierRootless.qExpansion_coeff_thetaSeries_eq_thetaCoeff (L := L₀) hE N f hf
  rw [hfeq] at hc
  exact hc.symm

/-- **`r(m) = 240 σ₃(m)`** for an even unimodular lattice of `EuclideanSpace ℝ (Fin 8)`, `m ≥ 1`. -/
theorem thetaCoeff_sigma (L₀ : Submodule ℤ ℝ⁸) [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : EvenNormSq L₀)
    (hU : Unimodular L₀) (m : ℕ) (hm : 1 ≤ m) : thetaCoeff L₀ m = 240 * ArithmeticFunction.sigma 3 m := by
  have h := thetaCoeff_eq_E4 L₀ hE hU m
  have h2 := congrFun SPPort.E4_q_exp m
  simp only [if_neg (by omega : m ≠ 0)] at h2
  rw [h2] at h
  exact_mod_cast h

/-! ## 2. The design identity -/

section Design

variable (L₀ : Submodule ℤ ℝ⁸) [DiscreteTopology L₀] [IsZLattice ℝ L₀]

omit [IsZLattice ℝ L₀] in
/-- The vectors of norm² 2. -/
def shell : Finset ℝ⁸ := (finite_thetaShell L₀ 1).toFinset

omit [IsZLattice ℝ L₀] in
theorem mem_shell {v : ℝ⁸} : v ∈ shell L₀ ↔ v ∈ L₀ ∧ ‖v‖ ^ 2 = 2 := by
  rw [shell, Set.Finite.mem_toFinset]
  show v ∈ L₀ ∧ ‖v‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) ↔ _
  norm_num

omit [IsZLattice ℝ L₀] in
theorem tsum_shell (g : ℝ⁸ → ℂ) :
    (∑' z : L₀, if ‖(z : ℝ⁸)‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) then g z else 0) = ∑ v ∈ shell L₀, g v := by
  classical
  let F' : Finset L₀ := (shell L₀).subtype (· ∈ L₀)
  rw [tsum_eq_sum (s := F')]
  · rw [← Finset.sum_subtype_of_mem (f := g) (p := (· ∈ L₀)) (fun v hv => ((mem_shell L₀).1 hv).1)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := ((mem_shell L₀).1 (Finset.mem_subtype.1 hz)).2
    rw [if_pos (by rw [hz']; norm_num)]
  · intro z hz
    rw [if_neg]
    intro h
    apply hz
    exact Finset.mem_subtype.2 ((mem_shell L₀).2 ⟨z.2, by rw [h]; norm_num⟩)

omit [IsZLattice ℝ L₀] in
/-- `T(a) = Σ_{‖v‖² = 2} ⟨v, a⟩²`. -/
def T (a : ℝ⁸) : ℝ := ∑ v ∈ shell L₀, ⟪v, a⟫ ^ 2

variable {L₀}

theorem T_eq_of_norm_eq (hE : EvenNormSq L₀) (hU : Unimodular L₀) {a b : ℝ⁸} (hab : ‖a‖ = ‖b‖) :
    T L₀ a = T L₀ b := by
  have h := Harm8.shell_sum_harm_eq_zero L₀ a b hE hU hab 1
  rw [tsum_shell L₀ (fun v => ((Harm8.Pw a b v : ℝ) : ℂ))] at h
  have h' : ((∑ v ∈ shell L₀, Harm8.Pw a b v : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact h
  have h'' : ∑ v ∈ shell L₀, Harm8.Pw a b v = 0 := by exact_mod_cast h'
  unfold T
  simp only [Harm8.Pw, Finset.sum_sub_distrib] at h''
  linarith

omit [IsZLattice ℝ L₀] in
theorem T_smul (c : ℝ) (a : ℝ⁸) : T L₀ (c • a) = c ^ 2 * T L₀ a := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_right]
  ring

/-- `e₀ = (1, 0, …, 0)`. -/
def e0 : ℝ⁸ := EuclideanSpace.single 0 1

theorem norm_single_one (j : Fin 8) : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ⁸)‖ = 1 := by
  simp

/-- **`Σ_{‖v‖² = 2} ⟨v, a⟩² = 60 ‖a‖²`** for an even unimodular lattice of `ℝ⁸`. -/
theorem design (hE : EvenNormSq L₀) (hU : Unimodular L₀) (a : ℝ⁸) : T L₀ a = 60 * ‖a‖ ^ 2 := by
  have hcard : (shell L₀).card = 240 := by
    have h := thetaCoeff_sigma L₀ hE hU 1 le_rfl
    show thetaCoeff L₀ 1 = 240
    rw [h]
    simp [ArithmeticFunction.sigma_apply]
  have hnorm : ∀ a : ℝ⁸, T L₀ a = ‖a‖ ^ 2 * T L₀ e0 := by
    intro a
    have h : ‖a‖ = ‖‖a‖ • e0‖ := by
      rw [norm_smul, e0, norm_single_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
    rw [T_eq_of_norm_eq hE hU h, T_smul]
  have htr : ∑ j : Fin 8, T L₀ (EuclideanSpace.single j 1) = 2 * 240 := by
    unfold T
    rw [Finset.sum_comm]
    have : ∀ v ∈ shell L₀, ∑ j : Fin 8, ⟪v, (EuclideanSpace.single j (1 : ℝ) : ℝ⁸)⟫ ^ 2 = 2 := by
      intro v hv
      rw [← ((mem_shell L₀).1 hv).2, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard]
    norm_num
  have heach : ∀ j : Fin 8, T L₀ (EuclideanSpace.single j 1) = T L₀ e0 := fun j =>
    T_eq_of_norm_eq hE hU (by rw [e0, norm_single_one, norm_single_one])
  rw [Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htr
  simp only [nsmul_eq_mul] at htr
  norm_num at htr
  rw [hnorm a]
  have h60 : T L₀ e0 = 60 := by linarith
  rw [h60]
  ring

end Design

theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- If every nonzero vector of `L` has norm at least `1`, `L` is discrete. -/
theorem discreteTopology_of_one_le_norm (L : Submodule ℤ ℝ⁸)
    (hmin : ∀ v : ℝ⁸, v ∈ L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [Metric.isOpen_iff]
  intro y hy
  have hy' : y = x := by simpa [Set.mem_singleton_iff] using hy
  subst y
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · simp [Set.mem_singleton_iff, hzx]
  have hsub : ((z : ℝ⁸) - (x : ℝ⁸)) ∈ L := sub_mem z.property x.property
  have hsub0 : ((z : ℝ⁸) - (x : ℝ⁸)) ≠ 0 := by
    intro h0
    apply hzx
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hge : (1 : ℝ) ≤ ‖(z : ℝ⁸) - (x : ℝ⁸)‖ := hmin _ hsub hsub0
  have hge' : (1 : ℝ) ≤ dist z x := by simpa [Subtype.dist_eq, dist_eq_norm] using hge
  have hz' : dist z x < 1 := by simpa [Metric.mem_ball] using hz
  exact False.elim ((not_lt_of_ge hge') hz')

/-! ## 2. A self-dual lattice of `ℝ⁸` is full, and its image `x ↦ x/√2` -/

variable {L : AddSubgroup (Fin 8 → ℝ)}

/-- **Self-duality forces `L` to span `ℝ⁸`.** -/
theorem span_top_of_selfDual (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (L : Set (Fin 8 → ℝ)) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ :=
    (Submodule.span ℝ (L : Set (Fin 8 → ℝ))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : Fin 8 → ℝ := fun i => f (Pi.single i 1)
  have hfw : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin 8 → ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hker : ∀ y ∈ L, w ⬝ᵥ y = 0 := fun y hy => by
    have := hle (Submodule.subset_span hy)
    rw [LinearMap.mem_ker, hfw] at this
    exact this
  have hw0 : w ≠ 0 := by
    intro hw
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [hfw, hw, zero_dotProduct]
    rfl
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm (mt dotProduct_self_eq_zero.1 hw0))
  set t : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have htw : t • w ∈ L := (hdual (t • w)).1 fun y hy => ⟨0, by rw [smul_dotProduct, hker y hy]; simp⟩
  obtain ⟨z, hz⟩ := heven _ htw
  have h1 : (t • w) ⬝ᵥ (t • w) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  rw [h1] at hz
  have hz' : (4 * z : ℤ) = 1 := by exact_mod_cast hz.symm
  omega

/-- `x ↦ x/√2`, from `ℝ⁸` with `½ x · y` to `EuclideanSpace ℝ (Fin 8)`. -/
def embRL : (Fin 8 → ℝ) →ₗ[ℝ] ℝ⁸ where
  toFun x := WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • x)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

theorem embRL_apply (x : Fin 8 → ℝ) (i : Fin 8) : (embRL x) i = (Real.sqrt 2)⁻¹ * x i := rfl

theorem inner_embRL (x y : Fin 8 → ℝ) : ⟪embRL x, embRL y⟫ = (x ⬝ᵥ y) / 2 := by
  simp only [embRL, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial,
    Pi.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (y i * x i) * sqrt_two_inv_sq

theorem norm_embRL_sq (x : Fin 8 → ℝ) : ‖embRL x‖ ^ 2 = (x ⬝ᵥ x) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_embRL]

theorem embRL_injective : Function.Injective embRL := by
  intro x y h
  funext i
  have h1 := congrArg (fun v : ℝ⁸ => v i) h
  simp only [embRL_apply] at h1
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))) h1

/-- The image of `L`, as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin 8)`. -/
def latRR (L : AddSubgroup (Fin 8 → ℝ)) : Submodule ℤ ℝ⁸ := (L.map embRL.toAddMonoidHom).toIntSubmodule

theorem mem_latRR {v : ℝ⁸} : v ∈ latRR L ↔ ∃ x ∈ L, embRL x = v := AddSubgroup.mem_map

theorem embRL_mem_latRR {x : Fin 8 → ℝ} (hx : x ∈ L) : embRL x ∈ latRR L := mem_latRR.2 ⟨x, hx, rfl⟩

theorem dot_self_nonnegR (x : Fin 8 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem evenNormSq_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) : EvenNormSq (latRR L) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_latRR.1 hv
  obtain ⟨t, ht⟩ := heven x hx
  have ht0 : 0 ≤ t := by
    have := dot_self_nonnegR x
    rw [ht] at this
    exact_mod_cast (by linarith : (0 : ℝ) ≤ t)
  refine ⟨t.toNat, ?_⟩
  rw [norm_embRL_sq, ht]
  have : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht0
  rw [this]
  ring

theorem one_le_norm_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) :
    ∀ v : ℝ⁸, v ∈ latRR L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖ := by
  intro v hv hv0
  obtain ⟨n, hn⟩ := evenNormSq_latRR heven v hv
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hv0
    have : ‖v‖ ^ 2 = 0 := by simpa using hn
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by rw [hn]; nlinarith
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg v)).1 hsq

theorem discreteTopology_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) : DiscreteTopology (latRR L) :=
  discreteTopology_of_one_le_norm _ (one_le_norm_latRR heven)

theorem span_real_top_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (latRR L : Set ℝ⁸) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = embRL (Real.sqrt 2 • WithLp.ofLp v) := by
    ext i
    rw [embRL_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hmem : Real.sqrt 2 • WithLp.ofLp v ∈ Submodule.span ℝ (L : Set (Fin 8 → ℝ)) := by
    rw [span_top_of_selfDual heven hdual]
    trivial
  have h2 : embRL (Real.sqrt 2 • WithLp.ofLp v) ∈ Submodule.span ℝ (embRL '' (L : Set (Fin 8 → ℝ))) := by
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem hmem
  rw [hv]
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact embRL_mem_latRR hx

theorem isZLattice_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    @IsZLattice ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) :=
  @IsZLattice.mk ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) (span_real_top_latRR heven hdual)

/-- **The image is self-dual**: for `x` in the dual of `latRR L`, `√2 x` lies in the dual of `L`, which is `L`. -/
theorem dualLattice_le_latRR (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) ≤ latRR L := by
  intro x hx
  have hx' : ∀ y ∈ latRR L, ∃ m : ℤ, ⟪x, y⟫ = m := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_one).1
      ((LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ⁸ : LinearMap.BilinForm ℝ ℝ⁸))).1 hx y hy)
    exact ⟨m, by simpa [innerₗ_apply_apply] using hm.symm⟩
  let z : Fin 8 → ℝ := Real.sqrt 2 • WithLp.ofLp x
  have hzdot : ∀ y : Fin 8 → ℝ, z ⬝ᵥ y = 2 * ⟪x, embRL y⟫ := by
    intro y
    have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num))
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [z, embRL, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, star_trivial, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(Real.sqrt 2) * x i * y i) * h2 + ((Real.sqrt 2)⁻¹ * x i * y i) * h3
  have hzL : z ∈ L := (hdual z).1 fun y hy => by
    obtain ⟨m, hm⟩ := hx' (embRL y) (embRL_mem_latRR hy)
    exact ⟨m, by rw [hzdot, hm]⟩
  refine mem_latRR.2 ⟨z, hzL, ?_⟩
  ext i
  rw [embRL_apply]
  simp only [z, Pi.smul_apply, smul_eq_mul]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp

theorem dualLattice_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) = latRR L :=
  le_antisymm (dualLattice_le_latRR hdual)
    (le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latRR heven)))

theorem unimodular_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : Unimodular (latRR L) := by
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  have hle : latRR L ≤ DualLattice (latRR L) := (dualLattice_latRR heven hdual).ge
  have hcard := card_discriminantGroup_eq_covolume_sq (latRR L) hle
  have htop : latticeInDual (latRR L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (mem_latticeInDual_iff _ x).2 (dualLattice_le_latRR hdual x.2)
  haveI : Subsingleton (DiscriminantGroup (latRR L)) := by
    unfold DiscriminantGroup
    rw [htop]
    infer_instance
  rw [Nat.card_of_subsingleton (0 : DiscriminantGroup (latRR L))] at hcard
  have hpos := ZLattice.covolume_pos (latRR L) MeasureTheory.volume
  unfold Unimodular
  push_cast at hcard
  nlinarith

theorem thetaShell_latRR (N : ℕ) :
    thetaShell (latRR L) N = embRL '' {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (N : ℝ)} := by
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨x, hx, rfl⟩ := mem_latRR.1 hv
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [norm_embRL_sq] at hn
    linarith
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨embRL_mem_latRR hx, ?_⟩
    rw [norm_embRL_sq, hn]
    ring

theorem thetaCoeff_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) (N : ℕ) :
    @thetaCoeff (latRR L) (discreteTopology_latRR heven) N = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (N : ℝ)} := by
  haveI := discreteTopology_latRR heven
  rw [thetaCoeff, ← Set.ncard_eq_toFinset_card _ (finite_thetaShell (latRR L) N), thetaShell_latRR,
    Set.ncard_image_of_injective _ embRL_injective]


end Eight

open Eight
open SPPort.SpherePacking.Rank8 SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-! ## 3. Even unimodular lattices of `ℝ⁸` -/

/-- **`r(m) = 240 σ₃(m)`**: for an even unimodular lattice `L` of `ℝ⁸` (form `½ x · y`) and every `m ≥ 1`, the number of
`x ∈ L` with `x · x = 4m` is `240 σ₃(m)`. The theta clause of `RH.GlobalShtuka.IsGenusOfLattices` at rank 8. -/
theorem rLR_eight {L : AddSubgroup (Fin 8 → ℝ)} (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) (m : ℕ) (hm : 1 ≤ m) :
    Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = 240 * ArithmeticFunction.sigma 3 m := by
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  rw [← thetaCoeff_latRR heven m]
  exact thetaCoeff_sigma _ (evenNormSq_latRR heven) (unimodular_latRR heven hdual) m hm

theorem image_rootsOfR8 {L : AddSubgroup (Fin 8 → ℝ)} (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) :
    embRL '' rootsOfR8 L = (@Eight.shell (latRR L) (discreteTopology_latRR heven) : Set ℝ⁸) := by
  haveI := discreteTopology_latRR heven
  ext v
  rw [Finset.mem_coe, Eight.mem_shell]
  constructor
  · rintro ⟨r, ⟨hr, hrr⟩, rfl⟩
    refine ⟨embRL_mem_latRR hr, ?_⟩
    rw [norm_embRL_sq, hrr]
    norm_num
  · rintro ⟨hv, hn⟩
    obtain ⟨r, hr, rfl⟩ := mem_latRR.1 hv
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    rw [norm_embRL_sq] at hn
    linarith

/-- **The theta half at rank 8, for lattices of `ℝ⁸`.** For `L` even unimodular for `½ x · y`
(`RH.GlobalShtuka.IsEvenUnimodular L` unfolded), the roots are 240 and `Σ_r (r · x)² = 120 (x · x)`. -/
theorem rootDataR8_of_evenUnimodular {L : AddSubgroup (Fin 8 → ℝ)}
    (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : RootDataR8 L := by
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  have hfin : (rootsOfR8 L).Finite := by
    have h : (embRL '' rootsOfR8 L).Finite := by
      rw [image_rootsOfR8 heven]
      exact Finset.finite_toSet _
    exact h.of_finite_image embRL_injective.injOn
  refine ⟨hfin, ?_, ?_⟩
  · have h := rLR_eight heven hdual 1 le_rfl
    have hset : rootsOfR8 L = {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := by
      ext r
      simp [rootsOfR8]
    rw [hset, h]
    simp [ArithmeticFunction.sigma_apply]
  · intro x
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have himg : Eight.shell (latRR L) = hfin.toFinset.image embRL := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Set.Finite.coe_toFinset, image_rootsOfR8 heven]
    have hT := Eight.design (evenNormSq_latRR heven) (unimodular_latRR heven hdual) (embRL x)
    unfold Eight.T at hT
    rw [himg, Finset.sum_image (fun r _ r' _ h => embRL_injective h)] at hT
    have h1 : ∀ r ∈ hfin.toFinset, (r ⬝ᵥ x) ^ 2 = 4 * ⟪embRL r, embRL x⟫ ^ 2 := by
      intro r _
      rw [inner_embRL]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT, norm_embRL_sq]
    ring

/-! ## 4. Even unimodular lattices of `ℚ⁸`, through `x ↦ (x : ℝ)` -/

namespace Eight

/-- `ℚ⁸ → ℝ⁸`. -/
def castQ : (Fin 8 → ℚ) →+ (Fin 8 → ℝ) := AddMonoidHom.compLeft (Rat.castHom ℝ).toAddMonoidHom (Fin 8)

theorem castQ_apply (x : Fin 8 → ℚ) (i : Fin 8) : castQ x i = (x i : ℝ) := rfl

theorem castQ_dot (x y : Fin 8 → ℚ) : castQ x ⬝ᵥ castQ y = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp [dotProduct, castQ_apply]

theorem castQ_injective : Function.Injective castQ := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [castQ_apply] at this
  exact_mod_cast this

/-- The image of `A` in `ℝ⁸`. -/
def latQ (A : AddSubgroup (Fin 8 → ℚ)) : AddSubgroup (Fin 8 → ℝ) := A.map castQ

/-- The functional `y ↦ w · y` on `ℚ⁸`. -/
def dotLQ (w : Fin 8 → ℚ) : (Fin 8 → ℚ) →ₗ[ℚ] ℚ where
  toFun y := w ⬝ᵥ y
  map_add' := dotProduct_add w
  map_smul' c y := dotProduct_smul c w y

/-- **`A` spans `ℚ⁸`**: a rational vector orthogonal to `A` lies in `A` by self-duality, so it is `0`. -/
theorem spanQ_top {A : AddSubgroup (Fin 8 → ℚ)}
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    Submodule.span ℚ (A : Set (Fin 8 → ℚ)) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ := (Submodule.span ℚ (A : Set (Fin 8 → ℚ))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : Fin 8 → ℚ := fun i => f (Pi.single i 1)
  have hfw : f = dotLQ w := by
    refine LinearMap.pi_ext fun i c => ?_
    have hc : (Pi.single i c : Fin 8 → ℚ) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [dotLQ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, w]
    rw [hc, map_smul, smul_eq_mul, mul_comm]
  have hker : ∀ y ∈ A, w ⬝ᵥ y = 0 := fun y hy => by
    have := hle (Submodule.subset_span hy)
    rw [LinearMap.mem_ker, hfw] at this
    exact this
  have hwA : w ∈ A := hdual w fun y hy => ⟨0, by rw [hker y hy]; ring⟩
  have hw0 : w = 0 := dotProduct_self_eq_zero.1 (hker w hwA)
  apply hf0
  rw [hfw, hw0]
  ext y
  simp [dotLQ]

/-- **A real vector with even products against `A` is rational.** -/
theorem ratQ_of_dot {A : AddSubgroup (Fin 8 → ℚ)}
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) (z : Fin 8 → ℝ)
    (hz : ∀ y ∈ A, ∃ q : ℚ, z ⬝ᵥ castQ y = q) : ∃ w : Fin 8 → ℚ, z = castQ w := by
  have key : ∀ v ∈ Submodule.span ℚ (A : Set (Fin 8 → ℚ)), ∃ q : ℚ, z ⬝ᵥ castQ v = q := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, dotProduct_add, ha, hb]; push_cast; ring⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨c * a, ?_⟩
      have hcx : castQ (c • x) = (c : ℝ) • castQ x := by
        funext i
        simp [castQ_apply]
      rw [hcx, dotProduct_smul, ha, smul_eq_mul]
      push_cast
      ring
  choose w hw using fun i : Fin 8 => key (Pi.single i 1) (by rw [spanQ_top hdual]; trivial)
  refine ⟨w, funext fun i => ?_⟩
  rw [castQ_apply, ← hw i]
  have : castQ (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp [castQ_apply]
    · simp [castQ_apply, h]
  rw [this, dotProduct_single, mul_one]

theorem latQ_even {A : AddSubgroup (Fin 8 → ℚ)} (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t) :
    ∀ x ∈ latQ A, ∃ z : ℤ, x ⬝ᵥ x = 4 * z := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨t, ht⟩ := heven a ha
  exact ⟨t, by rw [castQ_dot, ht]; push_cast; ring⟩

theorem latQ_dual {A : AddSubgroup (Fin 8 → ℚ)} (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    ∀ x : Fin 8 → ℝ, (∀ y ∈ latQ A, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ latQ A := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := ratQ_of_dot hdual x fun y hy => by
      obtain ⟨z, hz⟩ := hx (castQ y) ⟨y, hy, rfl⟩
      exact ⟨2 * z, by rw [hz]; push_cast; ring⟩
    refine ⟨w, hdual w fun y hy => ?_, rfl⟩
    obtain ⟨z, hz⟩ := hx (castQ y) ⟨y, hy, rfl⟩
    refine ⟨z, ?_⟩
    rw [castQ_dot] at hz
    exact_mod_cast hz
  · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨t, ht⟩ := hint a ha b hb
    exact ⟨t, by rw [castQ_dot, ht]; push_cast; ring⟩

theorem image_rootsOf8 (A : AddSubgroup (Fin 8 → ℚ)) : castQ '' rootsOf8 A = rootsOfR8 (latQ A) := by
  ext v
  constructor
  · rintro ⟨r, ⟨hr, hrr⟩, rfl⟩
    exact ⟨⟨r, hr, rfl⟩, by rw [castQ_dot, hrr]; norm_num⟩
  · rintro ⟨⟨r, hr, rfl⟩, hrr⟩
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    rw [castQ_dot] at hrr
    exact_mod_cast hrr

end Eight

/-- **The theta half at rank 8, for lattices of `ℚ⁸`.** For `A ⊂ ℚ⁸` even unimodular for `½ x · y`, the roots are 240
and `Σ_r (r · x)² = 120 (x · x)`. -/
theorem rootData8_of_evenUnimodular {A : AddSubgroup (Fin 8 → ℚ)}
    (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) : RootData8 A := by
  have hR := rootDataR8_of_evenUnimodular (Eight.latQ_even heven) (Eight.latQ_dual hint hdual)
  have himg := Eight.image_rootsOf8 A
  have hfin : (rootsOf8 A).Finite := by
    have h : (Eight.castQ '' rootsOf8 A).Finite := by rw [himg]; exact hR.finite
    exact h.of_finite_image Eight.castQ_injective.injOn
  refine ⟨hfin, ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ Eight.castQ_injective, himg]
    exact hR.card
  · intro x
    have hd := hR.design (Eight.castQ x)
    rw [finsum_mem_eq_finite_toFinset_sum _ hR.finite] at hd
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have himgF : hR.finite.toFinset = hfin.toFinset.image Eight.castQ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset, himg]
    rw [himgF, Finset.sum_image (fun r _ r' _ h => Eight.castQ_injective h)] at hd
    simp only [Eight.castQ_dot] at hd
    have hcast : ((∑ r ∈ hfin.toFinset, (r ⬝ᵥ x) ^ 2 : ℚ) : ℝ) = ((120 * (x ⬝ᵥ x) : ℚ) : ℝ) := by
      push_cast
      exact hd
    exact_mod_cast hcast

/-- **`RootData8` for the tree's `E8`** (`RH.AbsoluteShtuka.e8 = cA`, Construction A of the Hamming code): it is even
unimodular (`e8_integral`, `e8_even`, and self-dual by `RH.CodeLadder.even_unimodular_of_code` for `hamGen`). -/
theorem rootData8_e8 : RootData8 RH.AbsoluteShtuka.e8 := by
  have hcode := RH.CodeLadder.even_unimodular_of_code RH.CodeLadder.hamGen RH.CodeLadder.hamR RH.CodeLadder.ham_orth
    RH.CodeLadder.ham_R (by norm_num) RH.CodeLadder.ham_rows
  rw [RH.CodeLadder.constrA_hamGen] at hcode
  refine rootData8_of_evenUnimodular ?_ ?_ ?_
  · intro x hx y hy
    obtain ⟨z, hz⟩ := RH.AbsoluteShtuka.e8_integral x hx y hy
    rw [RH.AbsoluteShtuka.halfDot_apply] at hz
    exact ⟨z, by linarith⟩
  · intro x hx
    obtain ⟨z, hz⟩ := RH.AbsoluteShtuka.e8_even x hx
    rw [RH.AbsoluteShtuka.halfDot_apply] at hz
    exact ⟨z, by linarith⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (hcode.2.2.1 x).1 fun y hy => hx _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

end RH.WittSixteen

#print axioms RH.WittSixteen.Eight.thetaCoeff_eq_E4
#print axioms RH.WittSixteen.Eight.thetaCoeff_sigma
#print axioms RH.WittSixteen.Eight.mem_shell
#print axioms RH.WittSixteen.Eight.tsum_shell
#print axioms RH.WittSixteen.Eight.T_eq_of_norm_eq
#print axioms RH.WittSixteen.Eight.design
#print axioms RH.WittSixteen.Eight.discreteTopology_of_one_le_norm
#print axioms RH.WittSixteen.Eight.span_top_of_selfDual
#print axioms RH.WittSixteen.Eight.inner_embRL
#print axioms RH.WittSixteen.Eight.embRL_injective
#print axioms RH.WittSixteen.Eight.evenNormSq_latRR
#print axioms RH.WittSixteen.Eight.discreteTopology_latRR
#print axioms RH.WittSixteen.Eight.span_real_top_latRR
#print axioms RH.WittSixteen.Eight.isZLattice_latRR
#print axioms RH.WittSixteen.Eight.dualLattice_le_latRR
#print axioms RH.WittSixteen.Eight.dualLattice_latRR
#print axioms RH.WittSixteen.Eight.unimodular_latRR
#print axioms RH.WittSixteen.Eight.thetaShell_latRR
#print axioms RH.WittSixteen.Eight.thetaCoeff_latRR
#print axioms RH.WittSixteen.Eight.castQ_dot
#print axioms RH.WittSixteen.Eight.castQ_injective
#print axioms RH.WittSixteen.Eight.spanQ_top
#print axioms RH.WittSixteen.Eight.ratQ_of_dot
#print axioms RH.WittSixteen.Eight.latQ_even
#print axioms RH.WittSixteen.Eight.latQ_dual
#print axioms RH.WittSixteen.Eight.image_rootsOf8
#print axioms RH.WittSixteen.rLR_eight
#print axioms RH.WittSixteen.image_rootsOfR8
#print axioms RH.WittSixteen.rootDataR8_of_evenUnimodular
#print axioms RH.WittSixteen.rootData8_of_evenUnimodular
#print axioms RH.WittSixteen.rootData8_e8
