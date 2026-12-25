import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.ThetaTransform
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.DualSelf

/-!
# The rank of an even unimodular lattice is divisible by 8

Tom, 2026-12-25. For `L ⊂ ℝⁿ` even unimodular for `½ x · y` (`RH.GlobalShtuka.IsEvenUnimodular` unfolded), `8 ∣ n`
(`rank_dvd_eight`), from the theta series alone.

* **The theta laws at every rank** (`RankEight/SPn/`, the dimension-generic copy of the Sphere-Packing corpus' Poisson
  argument): the image `x ↦ x/√2` of `L` is an even unimodular lattice of `EuclideanSpace ℝ (Fin n)` (`latRR`, as in
  `ThetaEight.lean` at `n = 8`), and its theta series has `Θ(τ + 1) = Θ(τ)`, `Θ(−1/τ) = (τ/i)^{n/2} Θ(τ)`
  (`theta_T`, `theta_S`), with `Θ(i) ≠ 0` (`theta_I_ne_zero`: a sum of positive reals with first term 1).
* **The order-3 element** (`ST_cube`): for `h` with `h(τ + 1) = h(τ)` and `h(−1/τ) = ε τ^w h(τ)` on `ℍ`, going round
  `σ(τ) = −1/(τ + 1)` three times (`σ³ = id`, and the three automorphy factors multiply to `−1`) gives
  `h = ε³ (−1)^w h`. With `h = Θ²` (`w = n`, `ε = (−i)^n`) this is `i^{3n} = 1`, so `4 ∣ n`; then with `h = Θ`
  (`w = n/2`, `ε = (−1)^{n/4}`) it is `(−1)^{n/4} = 1`, so `8 ∣ n`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen.RankN

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- If every nonzero vector of `L` has norm at least `1`, `L` is discrete. -/
theorem discreteTopology_of_one_le_norm (L : Submodule ℤ ℝⁿ)
    (hmin : ∀ v : ℝⁿ, v ∈ L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖) : DiscreteTopology L := by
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
  have hsub : ((z : ℝⁿ) - (x : ℝⁿ)) ∈ L := sub_mem z.property x.property
  have hsub0 : ((z : ℝⁿ) - (x : ℝⁿ)) ≠ 0 := by
    intro h0
    apply hzx
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hge : (1 : ℝ) ≤ ‖(z : ℝⁿ) - (x : ℝⁿ)‖ := hmin _ hsub hsub0
  have hge' : (1 : ℝ) ≤ dist z x := by simpa [Subtype.dist_eq, dist_eq_norm] using hge
  have hz' : dist z x < 1 := by simpa [Metric.mem_ball] using hz
  exact False.elim ((not_lt_of_ge hge') hz')

variable {L : AddSubgroup (Fin n → ℝ)}

/-- **Self-duality forces `L` to span `ℝⁿ`.** -/
theorem span_top_of_selfDual (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (L : Set (Fin n → ℝ)) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ :=
    (Submodule.span ℝ (L : Set (Fin n → ℝ))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : Fin n → ℝ := fun i => f (Pi.single i 1)
  have hfw : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) := by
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

/-- `x ↦ x/√2`, from `ℝⁿ` with `½ x · y` to `EuclideanSpace ℝ (Fin n)`. -/
def embRL : (Fin n → ℝ) →ₗ[ℝ] ℝⁿ where
  toFun x := WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • x)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

theorem embRL_apply (x : Fin n → ℝ) (i : Fin n) : (embRL x) i = (Real.sqrt 2)⁻¹ * x i := rfl

theorem inner_embRL (x y : Fin n → ℝ) : ⟪embRL x, embRL y⟫ = (x ⬝ᵥ y) / 2 := by
  simp only [embRL, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial,
    Pi.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (y i * x i) * sqrt_two_inv_sq

theorem norm_embRL_sq (x : Fin n → ℝ) : ‖embRL x‖ ^ 2 = (x ⬝ᵥ x) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_embRL]

theorem embRL_injective : Function.Injective (embRL (n := n)) := by
  intro x y h
  funext i
  have h1 := congrArg (fun v : ℝⁿ => v i) h
  simp only [embRL_apply] at h1
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))) h1

/-- The image of `L`, as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin n)`. -/
def latRR (L : AddSubgroup (Fin n → ℝ)) : Submodule ℤ ℝⁿ := (L.map embRL.toAddMonoidHom).toIntSubmodule

theorem mem_latRR {v : ℝⁿ} : v ∈ latRR L ↔ ∃ x ∈ L, embRL x = v := AddSubgroup.mem_map

theorem embRL_mem_latRR {x : Fin n → ℝ} (hx : x ∈ L) : embRL x ∈ latRR L := mem_latRR.2 ⟨x, hx, rfl⟩

theorem dot_self_nonnegR (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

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
    ∀ v : ℝⁿ, v ∈ latRR L → v ≠ 0 → (1 : ℝ) ≤ ‖v‖ := by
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
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    Submodule.span ℝ (latRR L : Set ℝⁿ) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = embRL (Real.sqrt 2 • WithLp.ofLp v) := by
    ext i
    rw [embRL_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hmem : Real.sqrt 2 • WithLp.ofLp v ∈ Submodule.span ℝ (L : Set (Fin n → ℝ)) := by
    rw [span_top_of_selfDual heven hdual]
    trivial
  have h2 : embRL (Real.sqrt 2 • WithLp.ofLp v) ∈ Submodule.span ℝ (embRL '' (L : Set (Fin n → ℝ))) := by
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem hmem
  rw [hv]
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact embRL_mem_latRR hx

theorem isZLattice_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    @IsZLattice ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) :=
  @IsZLattice.mk ℝ _ _ _ _ (latRR L) (discreteTopology_latRR heven) (span_real_top_latRR heven hdual)

/-- **The image is self-dual**: for `x` in the dual of `latRR L`, `√2 x` lies in the dual of `L`, which is `L`. -/
theorem dualLattice_le_latRR (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) ≤ latRR L := by
  intro x hx
  have hx' : ∀ y ∈ latRR L, ∃ m : ℤ, ⟪x, y⟫ = m := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_one).1
      ((LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝⁿ : LinearMap.BilinForm ℝ ℝⁿ))).1 hx y hy)
    exact ⟨m, by simpa [innerₗ_apply_apply] using hm.symm⟩
  let z : Fin n → ℝ := Real.sqrt 2 • WithLp.ofLp x
  have hzdot : ∀ y : Fin n → ℝ, z ⬝ᵥ y = 2 * ⟪x, embRL y⟫ := by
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
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) :
    DualLattice (latRR L) = latRR L :=
  le_antisymm (dualLattice_le_latRR hdual)
    (le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latRR heven)))

theorem unimodular_latRR (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : Unimodular (latRR L) := by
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

/-! ## The theta laws -/

section Laws

variable (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L₀] [IsZLattice ℝ L₀]

theorem theta_T (hE : EvenNormSq L₀) (τ : ℂ) : thetaSeries L₀ (τ + 1) = thetaSeries L₀ τ :=
  thetaSeries_add_one_of_even L₀ hE

theorem theta_S (hE : EvenNormSq L₀) (hU : Unimodular L₀) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries L₀ (-1 / τ) = (τ / Complex.I) ^ ((n : ℂ) / 2) * thetaSeries L₀ τ := by
  have hS := thetaSeries_transform_S (L := L₀) (τ := τ) hτ
  have hcov : ZLattice.covolume L₀ MeasureTheory.volume = 1 := by simpa [Unimodular] using hU
  have hdual : DualLattice L₀ = L₀ :=
    dualLattice_eq_of_integral_unimodular (L := L₀) (integral_of_evenNormSq (L := L₀) hE) hU
  rw [hS, hcov, hdual]
  simp

/-- **`Θ(i) ≠ 0`**: `Θ(i) = Σ e^{−π ‖x‖²}`, a sum of positive reals whose term at `0` is `1`. -/
theorem theta_I_ne_zero : thetaSeries L₀ Complex.I ≠ 0 := by
  have hterm : ∀ z : L₀, thetaTerm L₀ Complex.I z = ((Real.exp (-Real.pi * ‖(z : ℝⁿ)‖ ^ 2) : ℝ) : ℂ) := by
    intro z
    rw [thetaTerm, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsum : Summable fun z : L₀ => Real.exp (-Real.pi * ‖(z : ℝⁿ)‖ ^ 2) := by
    have h := (summable_thetaTerm (L := L₀) (τ := Complex.I) (by simp)).norm
    refine h.congr fun z => ?_
    rw [norm_thetaTerm]
    simp
  have h1 : (1 : ℝ) ≤ ∑' z : L₀, Real.exp (-Real.pi * ‖(z : ℝⁿ)‖ ^ 2) := by
    have := le_hasSum hsum.hasSum (0 : L₀) (fun j _ => (Real.exp_pos _).le)
    simpa using this
  intro h0
  rw [thetaSeries, tsum_congr hterm, ← Complex.ofReal_tsum] at h0
  have : (∑' z : L₀, Real.exp (-Real.pi * ‖(z : ℝⁿ)‖ ^ 2)) = 0 := by exact_mod_cast h0
  linarith

end Laws

/-! ## The order-3 element `σ(τ) = −1/(τ + 1)` -/

theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := neg_one_div_im_pos hτ

/-- **Three turns of `σ(τ) = −1/(τ + 1)`**: if `h(τ + 1) = h(τ)` and `h(−1/τ) = ε τ^w h(τ)` on `ℍ`, then
`h(τ) = ε³ (−1)^w h(τ)`. -/
theorem ST_cube (h : ℂ → ℂ) (w : ℕ) (ε : ℂ) (hT : ∀ τ : ℂ, h (τ + 1) = h τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → h (-1 / τ) = ε * τ ^ w * h τ) {τ : ℂ} (hτ : 0 < τ.im) :
    h τ = ε ^ 3 * (-1) ^ w * h τ := by
  have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ
  have h1 : 0 < (τ + 1).im := by simpa using hτ
  have h10 : τ + 1 ≠ 0 := fun h0 => by simp [h0] at h1
  set τ2 := -1 / (τ + 1) + 1 with hτ2
  have h2 : 0 < τ2.im := by simpa [τ2] using im_neg_inv_pos h1
  have hτ2' : τ2 = τ / (τ + 1) := by
    rw [hτ2]
    field_simp
    ring
  have h20 : τ2 ≠ 0 := by rw [hτ2']; exact div_ne_zero hτ0 h10
  set τ3 := -1 / τ2 + 1 with hτ3
  have hτ3' : τ3 = -1 / τ := by
    rw [hτ3, hτ2']
    field_simp
    ring
  have h3 : 0 < τ3.im := by simpa [τ3] using im_neg_inv_pos h2
  have hback : -1 / τ3 = τ := by
    rw [hτ3']
    field_simp
  have e1 : h (-1 / (τ + 1)) = ε * (τ + 1) ^ w * h τ := by rw [hS _ h1, hT]
  have e2 : h (-1 / τ2) = ε * τ2 ^ w * (ε * (τ + 1) ^ w * h τ) := by
    rw [hS _ h2, hτ2, hT, e1]
  have e3 : h (-1 / τ3) = ε * τ3 ^ w * (ε * τ2 ^ w * (ε * (τ + 1) ^ w * h τ)) := by
    rw [hS _ h3, hτ3, hT, e2]
  rw [hback] at e3
  have hprod : (τ + 1) * τ2 * τ3 = -1 := by
    rw [hτ2', hτ3']
    field_simp
  calc h τ = ε * τ3 ^ w * (ε * τ2 ^ w * (ε * (τ + 1) ^ w * h τ)) := e3
    _ = ε ^ 3 * ((τ + 1) * τ2 * τ3) ^ w * h τ := by rw [mul_pow, mul_pow]; ring
    _ = ε ^ 3 * (-1) ^ w * h τ := by rw [hprod]

theorem I_pow_eq_one_iff (k : ℕ) : Complex.I ^ k = 1 ↔ 4 ∣ k := by
  constructor
  · intro h
    have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    rw [hk, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul] at h
    have hr : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : k % 4
    · omega
    · have := congrArg Complex.im h
      simp at this
    · rw [Complex.I_sq] at h; norm_num at h
    · rw [pow_succ, Complex.I_sq] at h
      have := congrArg Complex.im h
      simp at this
  · rintro ⟨q, rfl⟩
    rw [pow_mul, Complex.I_pow_four, one_pow]

/-- **The rank of an even unimodular lattice of `EuclideanSpace ℝ (Fin n)` is divisible by 8.** -/
theorem dvd_eight_of_theta (L₀ : Submodule ℤ ℝⁿ) [DiscreteTopology L₀] [IsZLattice ℝ L₀] (hE : EvenNormSq L₀)
    (hU : Unimodular L₀) : 8 ∣ n := by
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have hne := theta_I_ne_zero L₀
  -- `Θ²`, weight `n`, multiplier `(−i)^n`
  have h4 : 4 ∣ n := by
    have hS2 : ∀ τ : ℂ, 0 < τ.im → thetaSeries L₀ (-1 / τ) ^ 2 =
        (-Complex.I) ^ n * τ ^ n * thetaSeries L₀ τ ^ 2 := by
      intro τ hτ
      rw [theta_S L₀ hE hU hτ, mul_pow, ← Complex.cpow_mul_nat]
      have : (n : ℂ) / 2 * ((2 : ℕ) : ℂ) = (n : ℂ) := by push_cast; ring
      rw [this, Complex.cpow_natCast, div_pow]
      have hI' : (Complex.I ^ n)⁻¹ = (-Complex.I) ^ n := by
        rw [← inv_pow, Complex.inv_I]
      rw [div_eq_mul_inv, hI']
      ring
    have hc := ST_cube (fun τ => thetaSeries L₀ τ ^ 2) n ((-Complex.I) ^ n)
      (fun τ => by show thetaSeries L₀ (τ + 1) ^ 2 = thetaSeries L₀ τ ^ 2; rw [theta_T L₀ hE]) hS2 hI
    have h0 : thetaSeries L₀ Complex.I ^ 2 ≠ 0 := pow_ne_zero _ hne
    have h1 : ((-Complex.I) ^ n) ^ 3 * (-1) ^ n = 1 := by
      have := mul_right_cancel₀ h0 (hc.symm.trans (one_mul _).symm)
      exact this
    have h2 : Complex.I ^ (3 * n) = 1 := by
      have e : ((-Complex.I) ^ n) ^ 3 * (-1) ^ n = Complex.I ^ (3 * n) := by
        rw [neg_pow, mul_pow, show ((-1 : ℂ) ^ n) ^ 3 * (Complex.I ^ n) ^ 3 * (-1) ^ n =
            (Complex.I ^ n) ^ 3 * ((-1 : ℂ) ^ n) ^ 4 by ring, ← pow_mul, ← pow_mul, mul_comm n 4, pow_mul (-1 : ℂ) 4 n,
          show ((-1 : ℂ)) ^ 4 = 1 by norm_num, one_pow, mul_one, mul_comm n 3]
      rw [← e]; exact h1
    have := (I_pow_eq_one_iff _).1 h2
    omega
  -- `Θ`, weight `n/2 = 2m`, multiplier `(−1)^m`
  obtain ⟨m, rfl⟩ := h4
  have hS1 : ∀ τ : ℂ, 0 < τ.im → thetaSeries L₀ (-1 / τ) = (-1) ^ m * τ ^ (2 * m) * thetaSeries L₀ τ := by
    intro τ hτ
    rw [theta_S L₀ hE hU hτ]
    have : ((4 * m : ℕ) : ℂ) / 2 = ((2 * m : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.cpow_natCast, div_pow]
    have hI2 : Complex.I ^ (2 * m) = (-1) ^ m := by rw [pow_mul, Complex.I_sq]
    rw [hI2]
    have hm : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by rw [← inv_pow, inv_neg, inv_one]
    rw [div_eq_mul_inv, hm]
    ring
  have hc := ST_cube (fun τ => thetaSeries L₀ τ) (2 * m) ((-1) ^ m) (fun τ => theta_T L₀ hE τ) hS1 hI
  have h1 : ((-1 : ℂ) ^ m) ^ 3 * (-1) ^ (2 * m) = 1 :=
    mul_right_cancel₀ hne (hc.symm.trans (one_mul _).symm)
  have h2 : (-1 : ℂ) ^ m = 1 := by
    have e : ((-1 : ℂ) ^ m) ^ 3 * (-1) ^ (2 * m) = (-1) ^ m := by
      rw [← pow_mul, ← pow_add]
      have : m * 3 + 2 * m = m + 2 * (2 * m) := by ring
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← e]; exact h1
  obtain ⟨j, hj⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 h2
  exact ⟨j, by omega⟩

end RH.WittSixteen.RankN

namespace RH.WittSixteen

open RankN

/-- **The rank of an even unimodular lattice of `ℝⁿ` (form `½ x · y`) is divisible by 8.** The hypotheses are
`RH.GlobalShtuka.IsEvenUnimodular L` unfolded. -/
theorem rank_dvd_eight {n : ℕ} {L : AddSubgroup (Fin n → ℝ)} (hn : 0 < n)
    (heven : ∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z)
    (hdual : ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) : 8 ∣ n := by
  have _ := hn
  haveI := discreteTopology_latRR heven
  haveI := isZLattice_latRR heven hdual
  exact dvd_eight_of_theta (latRR L) (evenNormSq_latRR heven) (unimodular_latRR heven hdual)

end RH.WittSixteen

#print axioms RH.WittSixteen.RankN.discreteTopology_of_one_le_norm
#print axioms RH.WittSixteen.RankN.span_top_of_selfDual
#print axioms RH.WittSixteen.RankN.inner_embRL
#print axioms RH.WittSixteen.RankN.embRL_injective
#print axioms RH.WittSixteen.RankN.evenNormSq_latRR
#print axioms RH.WittSixteen.RankN.discreteTopology_latRR
#print axioms RH.WittSixteen.RankN.span_real_top_latRR
#print axioms RH.WittSixteen.RankN.isZLattice_latRR
#print axioms RH.WittSixteen.RankN.dualLattice_le_latRR
#print axioms RH.WittSixteen.RankN.dualLattice_latRR
#print axioms RH.WittSixteen.RankN.unimodular_latRR
#print axioms RH.WittSixteen.RankN.theta_T
#print axioms RH.WittSixteen.RankN.theta_S
#print axioms RH.WittSixteen.RankN.theta_I_ne_zero
#print axioms RH.WittSixteen.RankN.ST_cube
#print axioms RH.WittSixteen.RankN.I_pow_eq_one_iff
#print axioms RH.WittSixteen.RankN.dvd_eight_of_theta
#print axioms RH.WittSixteen.rank_dvd_eight
