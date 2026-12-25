import Mathlib
import Vendor.Whole.Dec24.WittSixteen.ThetaSixteen
import Vendor.Whole.Dec24.WittSixteen.HarmTheta
import Vendor.Whole.Dec24.WittSixteen.ThetaRoots

/-!
# The theta half of Witt's classification in rank 16, for lattices of `ℝ¹⁶`

Tom, 2026-12-25 (the `WittRank16` job; asked for by the root side so that Witt's classification can be stated for every
even unimodular lattice of `ℝ¹⁶`, as in `RH.GlobalShtuka.IsEvenUnimodular` / `IsGenusOfLattices`). The hypotheses of
`rootDataR_of_evenUnimodular` are `IsEvenUnimodular L` unfolded: `x · x ∈ 4ℤ` on `L`, and `L` is its own dual for
`½ x · y`. This file does not import `GlobalShtuka` (see `RealRootsGenus.lean`).

* **Self-duality forces a full lattice** (`span_top_of_selfDual`): if `L` spanned a proper subspace, a nonzero `w` orthogonal
  to it would lie in the dual with all its real multiples, hence in `L`, and `t w` with `t² (w · w) = 1` has `x · x = 1`,
  not in `4ℤ`. Discreteness is from `x · x ∈ 4ℤ` (`one_le_norm_latRR`).
* **The lattice in `ℝ¹⁶`** (`embR`, `latRR`): `x ↦ x/√2` carries `L` onto a discrete, full, even, self-dual
  (`dualLattice_latRR`: the dual vector `√2 x` lies in `L` directly) and so unimodular (`unimodular_latRR`) lattice of
  `EuclideanSpace ℝ (Fin 16)`, the Sphere-Packing corpus' setting.
* **Theta** (`thetaCoeff_eq_of_evenUnimodular`): any two even unimodular lattices of `EuclideanSpace ℝ (Fin 16)` have the
  same theta series (weight 8, no cusp forms); compared with `latR (latA H2)` this gives `rLR_sixteen`:
  `#{x ∈ L : x · x = 4m} = 480 σ₇(m)` for `m ≥ 1`, the theta clause of `IsGenusOfLattices` at rank 16, and 480 roots.
* **Design** (`designR`): the harmonic theta series of weight 10 vanishes (`RH.WittSixteen.Harm.shell_sum_harm_eq_zero`),
  so `Σ_{‖v‖² = 2} ⟨v, a⟩² = 60 ‖a‖²`, which is `Σ_r (r · x)² = 120 (x · x)` (`rootDataR_of_evenUnimodular`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen

open RH.D16Rung (GoodLat latA goodLat_E H2)
open RH.PlaneJoins (rA rA_sixteen roots_480 typeII_H2)
open SPPort.SpherePacking.Dim16 SPPort.SpherePacking.Dim16.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace CongruenceSubgroup MatrixGroups

local notation "ℝ¹⁶" => EuclideanSpace ℝ (Fin 16)

/-- The roots of a lattice of `ℝ¹⁶` for the form `½ x · y`: its vectors with `x · x = 4`. -/
def rootsOfR (L : AddSubgroup (Fin 16 → ℝ)) : Set (Fin 16 → ℝ) := {r | r ∈ L ∧ r ⬝ᵥ r = 4}

/-- **What the theta series says about the roots of an even unimodular lattice of `ℝ¹⁶`**: 480 roots, and
`Σ_r (r · x)² = 120 (x · x)` for every `x`. -/
structure RootDataR (L : AddSubgroup (Fin 16 → ℝ)) : Prop where
  finite : (rootsOfR L).Finite
  card : (rootsOfR L).ncard = 480
  design : ∀ x : Fin 16 → ℝ, ∑ᶠ r ∈ rootsOfR L, (r ⬝ᵥ x) ^ 2 = 120 * (x ⬝ᵥ x)

/-! ## 1. Any two even unimodular lattices of `EuclideanSpace ℝ (Fin 16)` have the same theta series -/

/-- **The theta series of an even unimodular lattice of `ℝ¹⁶` is determined**: weight 8 has no cusp forms. -/
theorem thetaCoeff_eq_of_evenUnimodular (L₁ L₂ : Submodule ℤ ℝ¹⁶) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (hE₁ : EvenNormSq L₁) (hU₁ : Unimodular L₁) (hE₂ : EvenNormSq L₂)
    (hU₂ : Unimodular L₂) (N : ℕ) : thetaCoeff L₁ N = thetaCoeff L₂ N := by
  obtain ⟨f₁, hf₁⟩ := NiemeierRootless.thetaSeries_is_modularForm_weight8 L₁ hE₁ hU₁
  obtain ⟨f₂, hf₂⟩ := NiemeierRootless.thetaSeries_is_modularForm_weight8 L₂ hE₂ hU₂
  have h0₁ := NiemeierRootless.qExpansion_coeff_zero_thetaSeries L₁ hE₁ f₁ hf₁
  have h0₂ := NiemeierRootless.qExpansion_coeff_zero_thetaSeries L₂ hE₂ f₂ hf₂
  have hcusp : SPPort.IsCuspForm Γ(1) 8 (f₁ - f₂) := by
    rw [SPPort.IsCuspForm_iff_coeffZero_eq_zero]
    have hq := SPPort.qExpansion_sub1 f₁ f₂
    rw [ModularForm.coe_sub, hq]
    simp only [map_sub, h0₁, h0₂, sub_self]
  have hfeq : f₁ = f₂ := sub_eq_zero.1 (SPPort.IsCuspForm_weight_lt_eq_zero 8 (by norm_num) _ hcusp)
  have hc₁ := NiemeierRootless.qExpansion_coeff_thetaSeries_eq_thetaCoeff (L := L₁) hE₁ N f₁ hf₁
  have hc₂ := NiemeierRootless.qExpansion_coeff_thetaSeries_eq_thetaCoeff (L := L₂) hE₂ N f₂ hf₂
  rw [hfeq] at hc₁
  exact_mod_cast hc₁.symm.trans hc₂

/-- **The shells of every even unimodular lattice of `EuclideanSpace ℝ (Fin 16)` are those of `E8 ⊕ E8`.** -/
theorem thetaCoeff_eq_E8E8 (L₀ : Submodule ℤ ℝ¹⁶) [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : EvenNormSq L₀)
    (hU : Unimodular L₀) (N : ℕ) : thetaCoeff L₀ N = rA H2 N := by
  haveI := discreteTopology_latR goodLat_E
  haveI := isZLattice_latR goodLat_E
  rw [thetaCoeff_eq_of_evenUnimodular L₀ (latR (latA H2)) hE hU (evenNormSq_latR goodLat_E)
    (unimodular_latR goodLat_E) N]
  exact thetaCoeff_latR goodLat_E N

/-! ## 2. The design identity for an even unimodular lattice of `EuclideanSpace ℝ (Fin 16)` -/

namespace RealSide

variable (L₀ : Submodule ℤ ℝ¹⁶) [DiscreteTopology L₀] [IsZLattice ℝ L₀]

omit [IsZLattice ℝ L₀] in
/-- The vectors of norm² 2. -/
def shell : Finset ℝ¹⁶ := (finite_thetaShell L₀ 1).toFinset

omit [IsZLattice ℝ L₀] in
theorem mem_shell {v : ℝ¹⁶} : v ∈ shell L₀ ↔ v ∈ L₀ ∧ ‖v‖ ^ 2 = 2 := by
  rw [shell, Set.Finite.mem_toFinset]
  show v ∈ L₀ ∧ ‖v‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) ↔ _
  norm_num

omit [IsZLattice ℝ L₀] in
theorem tsum_shell (g : ℝ¹⁶ → ℂ) :
    (∑' z : L₀, if ‖(z : ℝ¹⁶)‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) then g z else 0) = ∑ v ∈ shell L₀, g v := by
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
def T (a : ℝ¹⁶) : ℝ := ∑ v ∈ shell L₀, ⟪v, a⟫ ^ 2

variable {L₀}

theorem T_eq_of_norm_eq (hE : EvenNormSq L₀) (hU : Unimodular L₀) {a b : ℝ¹⁶} (hab : ‖a‖ = ‖b‖) :
    T L₀ a = T L₀ b := by
  have h := Harm.shell_sum_harm_eq_zero L₀ a b hE hU hab 1
  rw [tsum_shell L₀ (fun v => ((Harm.Pw a b v : ℝ) : ℂ))] at h
  have h' : ((∑ v ∈ shell L₀, Harm.Pw a b v : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact h
  have h'' : ∑ v ∈ shell L₀, Harm.Pw a b v = 0 := by exact_mod_cast h'
  unfold T
  simp only [Harm.Pw, Finset.sum_sub_distrib] at h''
  linarith

omit [IsZLattice ℝ L₀] in
theorem T_smul (c : ℝ) (a : ℝ¹⁶) : T L₀ (c • a) = c ^ 2 * T L₀ a := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_right]
  ring

/-- **`Σ_{‖v‖² = 2} ⟨v, a⟩² = 60 ‖a‖²`** for an even unimodular lattice of `ℝ¹⁶`. -/
theorem design (hE : EvenNormSq L₀) (hU : Unimodular L₀) (a : ℝ¹⁶) : T L₀ a = 60 * ‖a‖ ^ 2 := by
  have hcard : (shell L₀).card = 480 := by
    have h := thetaCoeff_eq_E8E8 L₀ hE hU 1
    rw [roots_480.1] at h
    exact h
  have hnorm : ∀ a : ℝ¹⁶, T L₀ a = ‖a‖ ^ 2 * T L₀ e0 := by
    intro a
    have h : ‖a‖ = ‖‖a‖ • e0‖ := by
      rw [norm_smul, e0, norm_single_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
    rw [T_eq_of_norm_eq hE hU h, T_smul]
  have htr : ∑ j : Fin 16, T L₀ (EuclideanSpace.single j 1) = 2 * 480 := by
    unfold T
    rw [Finset.sum_comm]
    have : ∀ v ∈ shell L₀, ∑ j : Fin 16, ⟪v, (EuclideanSpace.single j (1 : ℝ) : ℝ¹⁶)⟫ ^ 2 = 2 := by
      intro v hv
      rw [← ((mem_shell L₀).1 hv).2, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard]
    norm_num
  have heach : ∀ j : Fin 16, T L₀ (EuclideanSpace.single j 1) = T L₀ e0 := fun j =>
    T_eq_of_norm_eq hE hU (by rw [e0, norm_single_one, norm_single_one])
  rw [Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htr
  simp only [nsmul_eq_mul] at htr
  norm_num at htr
  rw [hnorm a]
  have h60 : T L₀ e0 = 60 := by linarith
  rw [h60]
  ring

end RealSide

/-! ## 3. A self-dual lattice of `ℝ¹⁶` is full, and its image `x ↦ x/√2` -/

variable {L : AddSubgroup (Fin 16 → ℝ)}

/-- **Self-duality forces `L` to span `ℝ¹⁶`.** -/
theorem span_top_of_selfDual (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (L : Set (Fin 16 → ℝ)) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ :=
    (Submodule.span ℝ (L : Set (Fin 16 → ℝ))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : Fin 16 → ℝ := fun i => f (Pi.single i 1)
  have hfw : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin 16 → ℝ) := by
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

/-- `x ↦ x/√2`, from `ℝ¹⁶` with `½ x · y` to `EuclideanSpace ℝ (Fin 16)`. -/
def embRL : (Fin 16 → ℝ) →ₗ[ℝ] ℝ¹⁶ where
  toFun x := WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • x)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

theorem embRL_apply (x : Fin 16 → ℝ) (i : Fin 16) : (embRL x) i = (Real.sqrt 2)⁻¹ * x i := rfl

theorem inner_embRL (x y : Fin 16 → ℝ) : ⟪embRL x, embRL y⟫ = (x ⬝ᵥ y) / 2 := by
  simp only [embRL, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial,
    Pi.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (y i * x i) * sqrt_two_inv_sq

theorem norm_embRL_sq (x : Fin 16 → ℝ) : ‖embRL x‖ ^ 2 = (x ⬝ᵥ x) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_embRL]

theorem embRL_injective : Function.Injective embRL := by
  intro x y h
  funext i
  have h1 := congrArg (fun v : ℝ¹⁶ => v i) h
  simp only [embRL_apply] at h1
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))) h1

/-- The image of `L`, as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin 16)`. -/
def latRR (L : AddSubgroup (Fin 16 → ℝ)) : Submodule ℤ ℝ¹⁶ := (L.map embRL.toAddMonoidHom).toIntSubmodule

theorem mem_latRR {v : ℝ¹⁶} : v ∈ latRR L ↔ ∃ x ∈ L, embRL x = v := AddSubgroup.mem_map

theorem embRL_mem_latRR {x : Fin 16 → ℝ} (hx : x ∈ L) : embRL x ∈ latRR L := mem_latRR.2 ⟨x, hx, rfl⟩

theorem dot_self_nonnegR (x : Fin 16 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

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
    ∀ v : ℝ¹⁶, v ∈ latRR L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖ := by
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
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (latRR L : Set ℝ¹⁶) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = embRL (Real.sqrt 2 • WithLp.ofLp v) := by
    ext i
    rw [embRL_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hmem : Real.sqrt 2 • WithLp.ofLp v ∈ Submodule.span ℝ (L : Set (Fin 16 → ℝ)) := by
    rw [span_top_of_selfDual heven hdual]
    trivial
  have h2 : embRL (Real.sqrt 2 • WithLp.ofLp v) ∈ Submodule.span ℝ (embRL '' (L : Set (Fin 16 → ℝ))) := by
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem hmem
  rw [hv]
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact embRL_mem_latRR hx

theorem isZLattice_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    @IsZLattice ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) :=
  @IsZLattice.mk ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) (span_real_top_latRR heven hdual)

/-- **The image is self-dual**: for `x` in the dual of `latRR L`, `√2 x` lies in the dual of `L`, which is `L`. -/
theorem dualLattice_le_latRR (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) ≤ latRR L := by
  intro x hx
  have hx' : ∀ y ∈ latRR L, ∃ m : ℤ, ⟪x, y⟫ = m := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_one).1
      ((LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ¹⁶ : LinearMap.BilinForm ℝ ℝ¹⁶))).1 hx y hy)
    exact ⟨m, by simpa [innerₗ_apply_apply] using hm.symm⟩
  let z : Fin 16 → ℝ := Real.sqrt 2 • WithLp.ofLp x
  have hzdot : ∀ y : Fin 16 → ℝ, z ⬝ᵥ y = 2 * ⟪x, embRL y⟫ := by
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
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) = latRR L :=
  le_antisymm (dualLattice_le_latRR hdual)
    (le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latRR heven)))

theorem unimodular_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : Unimodular (latRR L) := by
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

/-! ## 4. The theorems -/

/-- **The shells of an even unimodular lattice of `ℝ¹⁶` are those of `E8 ⊕ E8`.** -/
theorem rLR_eq_E8E8 (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) (m : ℕ) :
    Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = rA H2 m := by
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  rw [← thetaCoeff_latRR heven m]
  exact thetaCoeff_eq_E8E8 _ (evenNormSq_latRR heven) (unimodular_latRR heven hdual) m

/-- **`r(m) = 480 σ₇(m)`**: for an even unimodular lattice `L` of `ℝ¹⁶` (form `½ x · y`) and every `m ≥ 1`, the number of
`x ∈ L` with `x · x = 4m` is `480 σ₇(m)`. The theta clause of `RH.GlobalShtuka.IsGenusOfLattices` at rank 16. -/
theorem rLR_sixteen (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) (m : ℕ) (hm : 1 ≤ m) :
    Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = 480 * ArithmeticFunction.sigma 7 m := by
  rw [rLR_eq_E8E8 heven hdual m, rA_sixteen typeII_H2 m hm]

theorem image_rootsOfR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) :
    embRL '' rootsOfR L = (@RealSide.shell (latRR L) (discreteTopology_latRR heven) : Set ℝ¹⁶) := by
  haveI := discreteTopology_latRR heven
  ext v
  rw [Finset.mem_coe, RealSide.mem_shell]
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

/-- **The theta half of Witt's classification in rank 16, for lattices of `ℝ¹⁶`.** For `L` even unimodular for
`½ x · y` (`RH.GlobalShtuka.IsEvenUnimodular L` unfolded), the roots are 480 and `Σ_r (r · x)² = 120 (x · x)`. -/
theorem rootDataR_of_evenUnimodular {L : AddSubgroup (Fin 16 → ℝ)}
    (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin 16 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : RootDataR L := by
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  have hfin : (rootsOfR L).Finite := by
    have h : (embRL '' rootsOfR L).Finite := by
      rw [image_rootsOfR heven]
      exact Finset.finite_toSet _
    exact h.of_finite_image embRL_injective.injOn
  refine ⟨hfin, ?_, ?_⟩
  · have h := rLR_eq_E8E8 heven hdual 1
    rw [roots_480.1] at h
    have hset : rootsOfR L = {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := by
      ext r
      simp [rootsOfR]
    rw [hset]
    exact h
  · intro x
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have himg : RealSide.shell (latRR L) = hfin.toFinset.image embRL := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Set.Finite.coe_toFinset, image_rootsOfR heven]
    have hT := RealSide.design (evenNormSq_latRR heven) (unimodular_latRR heven hdual) (embRL x)
    unfold RealSide.T at hT
    rw [himg, Finset.sum_image (fun r _ r' _ h => embRL_injective h)] at hT
    have h1 : ∀ r ∈ hfin.toFinset, (r ⬝ᵥ x) ^ 2 = 4 * ⟪embRL r, embRL x⟫ ^ 2 := by
      intro r _
      rw [inner_embRL]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT, norm_embRL_sq]
    ring

end RH.WittSixteen

#print axioms RH.WittSixteen.thetaCoeff_eq_of_evenUnimodular
#print axioms RH.WittSixteen.thetaCoeff_eq_E8E8
#print axioms RH.WittSixteen.RealSide.mem_shell
#print axioms RH.WittSixteen.RealSide.tsum_shell
#print axioms RH.WittSixteen.RealSide.T_eq_of_norm_eq
#print axioms RH.WittSixteen.RealSide.design
#print axioms RH.WittSixteen.span_top_of_selfDual
#print axioms RH.WittSixteen.inner_embRL
#print axioms RH.WittSixteen.embRL_injective
#print axioms RH.WittSixteen.evenNormSq_latRR
#print axioms RH.WittSixteen.discreteTopology_latRR
#print axioms RH.WittSixteen.span_real_top_latRR
#print axioms RH.WittSixteen.isZLattice_latRR
#print axioms RH.WittSixteen.dualLattice_le_latRR
#print axioms RH.WittSixteen.dualLattice_latRR
#print axioms RH.WittSixteen.unimodular_latRR
#print axioms RH.WittSixteen.thetaShell_latRR
#print axioms RH.WittSixteen.thetaCoeff_latRR
#print axioms RH.WittSixteen.rLR_eq_E8E8
#print axioms RH.WittSixteen.rLR_sixteen
#print axioms RH.WittSixteen.image_rootsOfR
#print axioms RH.WittSixteen.rootDataR_of_evenUnimodular
