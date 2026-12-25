import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec24.D16Rung.Reciprocity
import Vendor.Whole.Dec24.WittSixteen.SP16.QExpansionCoeff
import Vendor.Whole.Dec24.WittSixteen.SP16.DualSelf

/-!
# Every even unimodular lattice of `ℚ¹⁶` has the theta series of `E8 ⊕ E8`

Tom, 2026-12-24 (the `WittRank16` job): Witt's classification in rank 16, route A, first step.

* **The lattice in `ℝ¹⁶`** (`emb`, `latR`): `x ↦ x/√2` carries `ℚ¹⁶` with `½ x · y` into `ℝ¹⁶` with its inner product;
  for `RH.D16Rung.GoodLat A` the image `latR A` is a discrete (`discreteTopology_latR`), full (`isZLattice_latR`), even
  (`evenNormSq_latR`), self-dual (`dualLattice_latR`) and so unimodular (`unimodular_latR`) `ℤ`-lattice. Fullness is from
  self-duality: a rational vector orthogonal to `A` lies in `A`, so it is `0` (`span_rat_top`); self-duality in `ℝ¹⁶` is
  from self-duality in `ℚ¹⁶`, since a real vector with rational products against a rational spanning set is rational
  (`rat_of_dot`).
* **Theta series** (`theta_eq_E4sq`): by the rank-16 copy of the Sphere-Packing corpus' Poisson-summation argument
  (`SPPort.…Dim16….thetaSeries_is_modularForm_weight8`), the theta series of `latR A` is a modular form of weight 8 for
  `SL₂(ℤ)`; weight 8 has no cusp forms, so it is `E₄²`.
* **The shells** (`rL_eq_E8E8`, `roots_480`, `rL_sixteen`): the `q^m` coefficient is the number of `x ∈ A` with
  `½ x · x = 2m` (the generalised `qExpansion_coeff_thetaSeries_eq_thetaCoeff`), so every even unimodular lattice of
  `ℚ¹⁶` has the shell counts of `E8 ⊕ E8` (`RH.PlaneJoins.rA_sixteen`): `r(m) = 480 σ₇(m)`, in particular 480 roots.
-/

set_option autoImplicit false

namespace RH.WittSixteen

open RH.D16Rung RH.PlaneJoins RH.AbsoluteShtuka
open SPPort.SpherePacking.Dim16 SPPort.SpherePacking.Dim16.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

local notation "ℝ¹⁶" => EuclideanSpace ℝ (Fin 16)

/-! ## 1. The embedding `x ↦ x/√2` -/

/-- `x ↦ x/√2`, from `ℚ¹⁶` with `½ x · y` to `ℝ¹⁶`. -/
noncomputable def emb (x : V16) : ℝ¹⁶ := WithLp.toLp 2 (fun i => (Real.sqrt 2)⁻¹ * (x i : ℝ))

theorem emb_apply (x : V16) (i : Fin 16) : (emb x) i = (Real.sqrt 2)⁻¹ * (x i : ℝ) := rfl

theorem emb_add (x y : V16) : emb (x + y) = emb x + emb y := by
  ext i
  simp only [emb_apply, PiLp.add_apply, Pi.add_apply, Rat.cast_add]
  ring

theorem emb_zero : emb 0 = 0 := by
  ext i
  simp [emb_apply]

theorem emb_smul (q : ℚ) (x : V16) : emb (q • x) = (q : ℝ) • emb x := by
  ext i
  simp only [emb_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
  ring

/-- `emb` as an additive map. -/
noncomputable def embHom : V16 →+ ℝ¹⁶ where
  toFun := emb
  map_zero' := emb_zero
  map_add' := emb_add

theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `⟪x/√2, y/√2⟫ = ½ x · y`. -/
theorem inner_emb (x y : V16) : ⟪emb x, emb y⟫ = ((x ⬝ᵥ y : ℚ) : ℝ) / 2 := by
  simp only [emb, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Rat.cast_sum, Rat.cast_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((y i : ℝ) * (x i : ℝ)) * sqrt_two_inv_sq

theorem norm_emb_sq (x : V16) : ‖emb x‖ ^ 2 = ((x ⬝ᵥ x : ℚ) : ℝ) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb]

theorem emb_injective : Function.Injective emb := by
  intro x y h
  funext i
  have h1 := congrArg (fun v : ℝ¹⁶ => v i) h
  simp only [emb_apply] at h1
  have h2 : (x i : ℝ) = (y i : ℝ) := by
    have hs : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
    exact mul_left_cancel₀ hs h1
  exact_mod_cast h2

/-- The image of `A` in `ℝ¹⁶`, as a `ℤ`-submodule. -/
noncomputable def latR (A : AddSubgroup V16) : Submodule ℤ ℝ¹⁶ := (A.map embHom).toIntSubmodule

theorem mem_latR {A : AddSubgroup V16} {v : ℝ¹⁶} : v ∈ latR A ↔ ∃ x ∈ A, emb x = v :=
  AddSubgroup.mem_map

theorem emb_mem_latR {A : AddSubgroup V16} {x : V16} (hx : x ∈ A) : emb x ∈ latR A := mem_latR.2 ⟨x, hx, rfl⟩

/-! ## 2. `latR A` is an even unimodular lattice -/

variable {A : AddSubgroup V16}

theorem dot_self_nonneg (x : V16) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem evenNormSq_latR (hA : GoodLat A) : EvenNormSq (latR A) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_latR.1 hv
  obtain ⟨t, ht⟩ := hA.even x hx
  have ht0 : 0 ≤ t := by
    have := dot_self_nonneg x
    rw [ht] at this
    exact_mod_cast (by linarith : (0 : ℚ) ≤ t)
  refine ⟨t.toNat, ?_⟩
  rw [norm_emb_sq, ht]
  have : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht0
  rw [this]
  push_cast
  ring

theorem one_le_norm_latR (hA : GoodLat A) : ∀ v : ℝ¹⁶, v ∈ latR A → v ≠ 0 → (1 : ℝ) ≤ ‖v‖ := by
  intro v hv hv0
  obtain ⟨n, hn⟩ := evenNormSq_latR hA v hv
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hv0
    have : ‖v‖ ^ 2 = 0 := by simpa using hn
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by rw [hn]; nlinarith
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg v)).1 hsq

/-- If every nonzero vector of `L` has norm at least `1`, `L` is discrete. -/
theorem discreteTopology_of_one_le_norm (L : Submodule ℤ ℝ¹⁶)
    (hmin : ∀ v : ℝ¹⁶, v ∈ L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖) : DiscreteTopology L := by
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
  have hsub : ((z : ℝ¹⁶) - (x : ℝ¹⁶)) ∈ L := sub_mem z.property x.property
  have hsub0 : ((z : ℝ¹⁶) - (x : ℝ¹⁶)) ≠ 0 := by
    intro h0
    apply hzx
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hge : (1 : ℝ) ≤ ‖(z : ℝ¹⁶) - (x : ℝ¹⁶)‖ := hmin _ hsub hsub0
  have hge' : (1 : ℝ) ≤ dist z x := by simpa [Subtype.dist_eq, dist_eq_norm] using hge
  have hz' : dist z x < 1 := by simpa [Metric.mem_ball] using hz
  exact False.elim ((not_lt_of_ge hge') hz')

theorem discreteTopology_latR (hA : GoodLat A) : DiscreteTopology (latR A) :=
  discreteTopology_of_one_le_norm _ (one_le_norm_latR hA)

/-- The functional `y ↦ w · y`. -/
def dotL (w : V16) : V16 →ₗ[ℚ] ℚ where
  toFun y := w ⬝ᵥ y
  map_add' := dotProduct_add w
  map_smul' c y := dotProduct_smul c w y

/-- **`A` spans `ℚ¹⁶`**: a rational vector orthogonal to `A` lies in `A` by self-duality, so it is `0`. -/
theorem span_rat_top (hA : GoodLat A) : Submodule.span ℚ (A : Set V16) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ := (Submodule.span ℚ (A : Set V16)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : V16 := fun i => f (Pi.single i 1)
  have hfw : f = dotL w := by
    refine LinearMap.pi_ext fun i c => ?_
    have hc : (Pi.single i c : V16) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, w]
    rw [hc, map_smul, smul_eq_mul, mul_comm]
  have hker : ∀ y ∈ A, w ⬝ᵥ y = 0 := fun y hy => by
    have := hle (Submodule.subset_span hy)
    rw [LinearMap.mem_ker, hfw] at this
    exact this
  have hwA : w ∈ A := hA.dual w fun y hy => ⟨0, by rw [hker y hy]; ring⟩
  have hw0 : w = 0 := dotProduct_self_eq_zero.1 (hker w hwA)
  apply hf0
  rw [hfw, hw0]
  ext y
  simp [dotL]

/-- Every vector of the rational span of `A` maps into the real span of `latR A`. -/
theorem emb_mem_span (v : V16) (hv : v ∈ Submodule.span ℚ (A : Set V16)) :
    emb v ∈ Submodule.span ℝ (latR A : Set ℝ¹⁶) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (emb_mem_latR hx)
  | zero => rw [emb_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [emb_add]; exact add_mem hx hy
  | smul q x _ hx => rw [emb_smul]; exact Submodule.smul_mem _ _ hx

theorem span_real_top (hA : GoodLat A) : Submodule.span ℝ (latR A : Set ℝ¹⁶) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hsingle : ∀ i : Fin 16, EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ (latR A : Set ℝ¹⁶) := by
    intro i
    have h := emb_mem_span (A := A) (Pi.single i 1) (by rw [span_rat_top hA]; trivial)
    have he : EuclideanSpace.single i (1 : ℝ) = (Real.sqrt 2) • emb (Pi.single i 1) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [emb_apply]
      · simp [emb_apply, hj]
    rw [he]
    exact Submodule.smul_mem _ _ h
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsingle i)

theorem isZLattice_latR (hA : GoodLat A) :
    @IsZLattice ℝ _ _ _ _ (latR A) (discreteTopology_latR hA) :=
  @IsZLattice.mk ℝ _ _ _ _ (latR A) (discreteTopology_latR hA) (span_real_top hA)

/-- `z · y` for `z ∈ ℝ¹⁶`, `y ∈ ℚ¹⁶`. -/
noncomputable def rdot (z : Fin 16 → ℝ) (y : V16) : ℝ := ∑ i, z i * (y i : ℝ)

theorem rdot_add (z : Fin 16 → ℝ) (x y : V16) : rdot z (x + y) = rdot z x + rdot z y := by
  simp only [rdot, Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]

theorem rdot_smul (z : Fin 16 → ℝ) (q : ℚ) (y : V16) : rdot z (q • y) = (q : ℝ) * rdot z y := by
  simp only [rdot, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A real vector with rational products against a rational spanning set is rational.** -/
theorem rat_of_dot (hA : GoodLat A) (z : Fin 16 → ℝ) (hz : ∀ y ∈ A, ∃ q : ℚ, rdot z y = q) :
    ∃ w : V16, ∀ i, z i = (w i : ℝ) := by
  have key : ∀ v ∈ Submodule.span ℚ (A : Set V16), ∃ q : ℚ, rdot z v = q := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => exact ⟨0, by simp [rdot]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [rdot_add, ha, hb]; push_cast; ring⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [rdot_smul, ha]; push_cast; ring⟩
  choose w hw using fun i : Fin 16 => key (Pi.single i 1) (by rw [span_rat_top hA]; trivial)
  refine ⟨w, fun i => ?_⟩
  rw [← hw i]
  simp only [rdot]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem dualLattice_le_latR (hA : GoodLat A) : DualLattice (latR A) ≤ latR A := by
  intro x hx
  have hx' : ∀ y ∈ latR A, ∃ m : ℤ, ⟪x, y⟫ = m := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_one).1
      ((LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ¹⁶ : LinearMap.BilinForm ℝ ℝ¹⁶))).1 hx y hy)
    exact ⟨m, by simpa [innerₗ_apply_apply] using hm.symm⟩
  let z : Fin 16 → ℝ := fun i => Real.sqrt 2 * x i
  have hzdot : ∀ y : V16, rdot z y = 2 * ⟪x, emb y⟫ := by
    intro y
    have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num))
    have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [emb, rdot, z, dotProduct, star_trivial, WithLp.ofLp_toLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(Real.sqrt 2) * x i * (y i : ℝ)) * h2 + ((Real.sqrt 2)⁻¹ * x i * (y i : ℝ)) * h3
  obtain ⟨w, hw⟩ := rat_of_dot hA z fun y hy => by
    obtain ⟨m, hm⟩ := hx' (emb y) (emb_mem_latR hy)
    exact ⟨2 * m, by rw [hzdot, hm]; push_cast; ring⟩
  have hwA : w ∈ A := hA.dual w fun y hy => by
    obtain ⟨m, hm⟩ := hx' (emb y) (emb_mem_latR hy)
    refine ⟨m, ?_⟩
    have h1 : rdot z y = ((w ⬝ᵥ y : ℚ) : ℝ) := by
      simp only [rdot, hw, dotProduct, Rat.cast_sum, Rat.cast_mul]
    have h2 : ((w ⬝ᵥ y : ℚ) : ℝ) = ((2 * m : ℚ) : ℝ) := by
      rw [← h1, hzdot, hm]
      push_cast
      ring
    exact_mod_cast h2
  refine mem_latR.2 ⟨w, hwA, ?_⟩
  ext i
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [emb_apply, ← hw i]
  simp only [z]
  field_simp

theorem dualLattice_latR (hA : GoodLat A) : DualLattice (latR A) = latR A :=
  le_antisymm (dualLattice_le_latR hA)
    (le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latR hA)))

theorem unimodular_latR (hA : GoodLat A) : Unimodular (latR A) := by
  haveI := discreteTopology_latR hA
  haveI := isZLattice_latR hA
  have hle : latR A ≤ DualLattice (latR A) := (dualLattice_latR hA).ge
  have hcard := card_discriminantGroup_eq_covolume_sq (latR A) hle
  have htop : latticeInDual (latR A) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (mem_latticeInDual_iff _ x).2 (dualLattice_le_latR hA x.2)
  haveI : Subsingleton (DiscriminantGroup (latR A)) := by
    unfold DiscriminantGroup
    rw [htop]
    infer_instance
  rw [Nat.card_of_subsingleton (0 : DiscriminantGroup (latR A))] at hcard
  have hpos := ZLattice.covolume_pos (latR A) MeasureTheory.volume
  unfold Unimodular
  push_cast at hcard
  nlinarith

/-! ## 3. The theta series is `E₄²`, and the shells -/

theorem thetaShell_latR (N : ℕ) :
    thetaShell (latR A) N = emb '' {x | x ∈ A ∧ halfDot 16 x x = 2 * (N : ℚ)} := by
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨x, hx, rfl⟩ := mem_latR.1 hv
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [norm_emb_sq] at hn
    rw [halfDot_apply]
    have : ((x ⬝ᵥ x : ℚ) : ℝ) = ((4 * N : ℚ) : ℝ) := by push_cast; linarith
    have h' : x ⬝ᵥ x = 4 * N := by exact_mod_cast this
    rw [h']
    ring
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨emb_mem_latR hx, ?_⟩
    rw [halfDot_apply] at hn
    rw [norm_emb_sq]
    have h' : x ⬝ᵥ x = 4 * N := by linarith
    rw [h']
    push_cast
    ring

theorem thetaCoeff_latR (hA : GoodLat A) (N : ℕ) :
    @thetaCoeff (latR A) (discreteTopology_latR hA) N = rL A N := by
  haveI := discreteTopology_latR hA
  rw [thetaCoeff, ← Set.ncard_eq_toFinset_card _ (finite_thetaShell (latR A) N), thetaShell_latR,
    Set.ncard_image_of_injective _ emb_injective]
  rfl

open scoped CongruenceSubgroup MatrixGroups in
/-- **The theta series of `latR A` is a modular form of weight 8 for `SL₂(ℤ)`** (Poisson summation, the rank-16 copy of
the Sphere-Packing corpus). -/
theorem theta_isModularForm (hA : GoodLat A) :
    ∃ f : _root_.ModularForm Γ(1) (8 : ℤ), ∀ z : UpperHalfPlane,
      f z = thetaSeriesUHP (latR A) z := by
  haveI := discreteTopology_latR hA
  haveI := isZLattice_latR hA
  exact NiemeierRootless.thetaSeries_is_modularForm_weight8 (latR A) (evenNormSq_latR hA) (unimodular_latR hA)

open scoped CongruenceSubgroup MatrixGroups in
/-- **Every two even unimodular lattices of `ℚ¹⁶` have the same shell counts**: their theta series are modular forms of
weight 8 with constant term 1, and weight 8 has no cusp forms. -/
theorem rL_eq_of_goodLat {B : AddSubgroup V16} (hA : GoodLat A) (hB : GoodLat B) (N : ℕ) : rL A N = rL B N := by
  haveI := discreteTopology_latR hA
  haveI := isZLattice_latR hA
  haveI := discreteTopology_latR hB
  haveI := isZLattice_latR hB
  obtain ⟨fA, hfA⟩ := theta_isModularForm hA
  obtain ⟨fB, hfB⟩ := theta_isModularForm hB
  have h0A := NiemeierRootless.qExpansion_coeff_zero_thetaSeries (latR A) (evenNormSq_latR hA) fA hfA
  have h0B := NiemeierRootless.qExpansion_coeff_zero_thetaSeries (latR B) (evenNormSq_latR hB) fB hfB
  have hcusp : SPPort.IsCuspForm Γ(1) 8 (fA - fB) := by
    rw [SPPort.IsCuspForm_iff_coeffZero_eq_zero]
    have hq := SPPort.qExpansion_sub1 fA fB
    rw [ModularForm.coe_sub, hq]
    simp only [map_sub, h0A, h0B, sub_self]
  have hfeq : fA = fB := sub_eq_zero.1 (SPPort.IsCuspForm_weight_lt_eq_zero 8 (by norm_num) _ hcusp)
  have hcA := NiemeierRootless.qExpansion_coeff_thetaSeries_eq_thetaCoeff (L := latR A) (evenNormSq_latR hA) N fA hfA
  have hcB := NiemeierRootless.qExpansion_coeff_thetaSeries_eq_thetaCoeff (L := latR B) (evenNormSq_latR hB) N fB hfB
  rw [hfeq] at hcA
  have h : ((thetaCoeff (latR A) N : ℕ) : ℂ) = ((thetaCoeff (latR B) N : ℕ) : ℂ) := hcA.symm.trans hcB
  rw [← thetaCoeff_latR hA, ← thetaCoeff_latR hB]
  exact_mod_cast h

/-- **Every even unimodular lattice of `ℚ¹⁶` has the shells of `E8 ⊕ E8`.** -/
theorem rL_eq_E8E8 (hA : GoodLat A) (N : ℕ) : rL A N = rA H2 N :=
  rL_eq_of_goodLat hA goodLat_E N

/-- **480 roots**: every even unimodular lattice of `ℚ¹⁶` has exactly 480 vectors with `½ x · x = 2`. -/
theorem roots_480_of_goodLat (hA : GoodLat A) : rL A 1 = 480 := by
  rw [rL_eq_E8E8 hA, roots_480.1]

/-- **`r(m) = 480 σ₇(m)`** in every shell `m ≥ 1`, for every even unimodular lattice of `ℚ¹⁶`. -/
theorem rL_sixteen (hA : GoodLat A) (m : ℕ) (hm : 1 ≤ m) : rL A m = 480 * ArithmeticFunction.sigma 7 m := by
  rw [rL_eq_E8E8 hA, rA_sixteen typeII_H2 m hm]

end RH.WittSixteen

#print axioms RH.WittSixteen.emb_apply
#print axioms RH.WittSixteen.emb_add
#print axioms RH.WittSixteen.emb_zero
#print axioms RH.WittSixteen.emb_smul
#print axioms RH.WittSixteen.sqrt_two_inv_sq
#print axioms RH.WittSixteen.inner_emb
#print axioms RH.WittSixteen.norm_emb_sq
#print axioms RH.WittSixteen.emb_injective
#print axioms RH.WittSixteen.mem_latR
#print axioms RH.WittSixteen.emb_mem_latR
#print axioms RH.WittSixteen.dot_self_nonneg
#print axioms RH.WittSixteen.evenNormSq_latR
#print axioms RH.WittSixteen.one_le_norm_latR
#print axioms RH.WittSixteen.discreteTopology_of_one_le_norm
#print axioms RH.WittSixteen.discreteTopology_latR
#print axioms RH.WittSixteen.span_rat_top
#print axioms RH.WittSixteen.emb_mem_span
#print axioms RH.WittSixteen.span_real_top
#print axioms RH.WittSixteen.isZLattice_latR
#print axioms RH.WittSixteen.rdot_add
#print axioms RH.WittSixteen.rdot_smul
#print axioms RH.WittSixteen.rat_of_dot
#print axioms RH.WittSixteen.dualLattice_le_latR
#print axioms RH.WittSixteen.dualLattice_latR
#print axioms RH.WittSixteen.unimodular_latR
#print axioms RH.WittSixteen.thetaShell_latR
#print axioms RH.WittSixteen.thetaCoeff_latR
#print axioms RH.WittSixteen.theta_isModularForm
#print axioms RH.WittSixteen.rL_eq_of_goodLat
#print axioms RH.WittSixteen.rL_eq_E8E8
#print axioms RH.WittSixteen.roots_480_of_goodLat
#print axioms RH.WittSixteen.rL_sixteen
