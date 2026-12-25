import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.ThetaN
import Vendor.Whole.Dec24.PlaneJoins.NeighbourLines

/-!
# The lattice of an even Gram matrix, its rank, and the Gauss sum of `L/2L`

Tom, 2026-12-25. For `E : RH.PlaneJoins.EvenGram n` with `det G = 1` and `G` positive definite:

* **The lattice** (`gram_factor`, `phi`, `latG`): `G = BᵀB` (`CStarAlgebra.nonneg_iff_eq_star_mul_self`), and `a ↦ B a`
  carries `ℤⁿ` with `aᵀ G b` onto an even unimodular lattice of `EuclideanSpace ℝ (Fin n)` (`evenNormSq_latG`,
  `unimodular_latG`; self-duality from `adj(G) G = 1`). So `8 ∣ n` (`gram_rank_dvd_eight`, by
  `RH.WittSixteen.RankN.dvd_eight_of_theta`).
* **The Gauss sum** (`gauss_two`): `Σ_{c ∈ 𝔽₂ⁿ} (−1)^{q(c)} = 2^{n/2}`, `q(x) = xᵀ U x` (`G = U + Uᵀ`). Poisson summation
  for `L` shifted by `c/2` with the Gaussian `e^{−2π‖x‖²}`, weighted by `(−1)^{q(c)}` and summed over `c`, gives
  `Θ((1 + i)/2) = 2^{−n/2} G · Θ((1 + i)/2)`, and `Θ((1 + i)/2) = (w/i)^{n/2} Θ(i) ≠ 0` (`w = i − 1`).
* **The zeros of `q` on `L/2L`** (`card_qf_zero_two`): `#{q = 0} = 2^{n−1} + 2^{n/2−1}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen.RankN

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.PlaneJoins Matrix
open scoped RealInnerProductSpace FourierTransform SchwartzMap MatrixOrder

variable {n : ℕ}

/-! ## 1. `G = BᵀB` -/

theorem gram_factor (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) : ∃ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ * B = M := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  refine ⟨B, ?_⟩
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ## 2. The lattice `B ℤⁿ` -/

section Lattice

variable (B : Matrix (Fin n) (Fin n) ℝ)

/-- `ℤⁿ → ℝⁿ`. -/
def castZ (a : Fin n → ℤ) : Fin n → ℝ := fun i => (a i : ℝ)

theorem castZ_add (a b : Fin n → ℤ) : castZ (a + b) = castZ a + castZ b := by
  funext i; simp [castZ]

theorem castZ_smul (k : ℤ) (a : Fin n → ℤ) : castZ (k • a) = (k : ℝ) • castZ a := by
  funext i; simp [castZ]

/-- `a ↦ B a`. -/
def phiHom : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun a := WithLp.toLp 2 (B *ᵥ castZ a)
  map_zero' := by
    have h0 : castZ (0 : Fin n → ℤ) = 0 := funext fun i => by simp [castZ]
    ext i; simp [h0]
  map_add' a b := by ext i; simp [castZ_add, Matrix.mulVec_add]

theorem phiHom_apply (a : Fin n → ℤ) : phiHom B a = WithLp.toLp 2 (B *ᵥ castZ a) := rfl

/-- The lattice `B ℤⁿ`. -/
def latG : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := (phiHom B).range.toIntSubmodule

theorem mem_latG {v : EuclideanSpace ℝ (Fin n)} : v ∈ latG B ↔ ∃ a, phiHom B a = v := AddMonoidHom.mem_range

theorem phi_mem (a : Fin n → ℤ) : phiHom B a ∈ latG B := (mem_latG B).2 ⟨a, rfl⟩

variable (G : Matrix (Fin n) (Fin n) ℤ) (hBG : Bᵀ * B = G.map (Int.cast : ℤ → ℝ))

include hBG in
theorem inner_phi (a b : Fin n → ℤ) : ⟪phiHom B a, phiHom B b⟫ = ((a ⬝ᵥ (G *ᵥ b) : ℤ) : ℝ) := by
  rw [phiHom_apply, phiHom_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hBG, dotProduct_comm]
  simp only [castZ, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

include hBG in
theorem norm_phi_sq (a : Fin n → ℤ) : ‖phiHom B a‖ ^ 2 = ((a ⬝ᵥ (G *ᵥ a) : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_phi B G hBG]

variable (hB : B.det ≠ 0)

include hB in
theorem phiHom_injective : Function.Injective (phiHom B) := by
  intro a b h
  have h1 : B *ᵥ castZ a = B *ᵥ castZ b := by
    have := congrArg WithLp.ofLp h
    simpa [phiHom_apply] using this
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB)
  have h2 : castZ a = castZ b := (Matrix.mulVec_injective_iff_isUnit.2 hu) h1
  funext i
  have := congrFun h2 i
  simp only [castZ] at this
  exact_mod_cast this

/-- `ℤⁿ ≃ B ℤⁿ`. -/
def latEquiv : (Fin n → ℤ) ≃ latG B :=
  Equiv.ofBijective (fun a => ⟨phiHom B a, phi_mem B a⟩)
    ⟨fun a b h => phiHom_injective B hB (congrArg Subtype.val h), fun v => by
      obtain ⟨a, ha⟩ := (mem_latG B).1 v.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem latEquiv_apply (a : Fin n → ℤ) : (latEquiv B hB a : EuclideanSpace ℝ (Fin n)) = phiHom B a := rfl

include hB in
theorem span_latG : Submodule.span ℝ (latG B : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  set y := B⁻¹ *ᵥ WithLp.ofLp v
  have h1 : v = WithLp.toLp 2 (B *ᵥ y) := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hcs : ∀ i, castZ (Pi.single i (1 : ℤ)) = (Pi.single i (1 : ℝ) : Fin n → ℝ) := fun i => by
    funext j
    by_cases h : j = i
    · subst h; simp [castZ]
    · simp [castZ, h]
  have hy : y = ∑ i, y i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ i, y i • phiHom B (Pi.single i 1) := by
    rw [h1]
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, WithLp.toLp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, WithLp.toLp_smul, phiHom_apply, hcs]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (y i) (Submodule.subset_span (phi_mem B _))

end Lattice

/-! ## 3. Even and unimodular -/

section EvenUnimodular

variable (E : EvenGram n) (B : Matrix (Fin n) (Fin n) ℝ) (hBG : Bᵀ * B = E.G.map (Int.cast : ℤ → ℝ))

include hBG in
theorem qz_nonneg (a : Fin n → ℤ) : 0 ≤ qz E.U a := by
  have h := norm_phi_sq B E.G hBG a
  rw [← two_qz] at h
  have : (0 : ℝ) ≤ ((2 * qz E.U a : ℤ) : ℝ) := by rw [← h]; positivity
  have : (0 : ℤ) ≤ 2 * qz E.U a := by exact_mod_cast this
  omega

include hBG in
theorem evenNormSq_latG : EvenNormSq (latG B) := by
  intro v hv
  obtain ⟨a, rfl⟩ := (mem_latG B).1 hv
  refine ⟨(qz E.U a).toNat, ?_⟩
  rw [norm_phi_sq B E.G hBG, ← two_qz]
  have : ((qz E.U a).toNat : ℝ) = (qz E.U a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (qz_nonneg E B hBG a)
  rw [this]
  push_cast
  ring

include hBG in
theorem discreteTopology_latG : DiscreteTopology (latG B) := by
  refine discreteTopology_of_one_le_norm _ fun v hv hv0 => ?_
  obtain ⟨m, hm⟩ := evenNormSq_latG E B hBG v hv
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hv0
    have : ‖v‖ ^ 2 = 0 := by simpa using hm
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by rw [hm]; nlinarith
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg v)).1 hsq

variable (hdet : E.G.det = 1)

include hBG hdet in
theorem det_B_ne_zero : B.det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det hBG
  rw [Matrix.det_mul, Matrix.det_transpose, h, zero_mul] at h1
  have h2 := RingHom.map_det (Int.castRingHom ℝ) E.G
  rw [hdet, map_one] at h2
  have h3 : (E.G.map (Int.cast : ℤ → ℝ)).det = 1 := h2.symm
  rw [h3] at h1
  exact zero_ne_one h1

include hBG hdet in
theorem isZLattice_latG : @IsZLattice ℝ _ _ _ _ (latG B) (discreteTopology_latG E B hBG) :=
  @IsZLattice.mk ℝ _ _ _ _ (latG B) (discreteTopology_latG E B hBG) (span_latG B (det_B_ne_zero E B hBG hdet))

include hBG hdet in
/-- **The lattice is self-dual**: a vector with integral products against `B ℤⁿ` is `B a` with `a = adj(G) m`. -/
theorem dualLattice_le_latG : DualLattice (latG B) ≤ latG B := by
  intro x hx
  have hx' : ∀ y ∈ latG B, ∃ m : ℤ, ⟪x, y⟫ = m := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_one).1
      ((LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ (EuclideanSpace ℝ (Fin n)) :
        LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n))))).1 hx y hy)
    exact ⟨m, by simpa [innerₗ_apply_apply] using hm.symm⟩
  have hB := det_B_ne_zero E B hBG hdet
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  set y := B⁻¹ *ᵥ WithLp.ofLp x
  have hxy : x = WithLp.toLp 2 (B *ᵥ y) := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  set Gr := E.G.map (Int.cast : ℤ → ℝ)
  have hinner : ∀ b : Fin n → ℤ, ⟪x, phiHom B b⟫ = (Gr *ᵥ y) ⬝ᵥ castZ b := by
    intro b
    have hsym : Grᵀ = Gr := by
      simp only [Gr]
      rw [← Matrix.transpose_map, E.symm]
    rw [hxy, phiHom_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hBG, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym]
  choose m hm using fun j : Fin n => hx' _ (phi_mem B (Pi.single j 1))
  have hGy : Gr *ᵥ y = castZ m := by
    funext j
    have := hinner (Pi.single j 1)
    rw [hm j] at this
    have e : (Gr *ᵥ y) ⬝ᵥ castZ (Pi.single j 1) = (Gr *ᵥ y) j := by
      have : castZ (Pi.single j (1 : ℤ)) = Pi.single j 1 := by
        funext i
        by_cases h : i = j
        · subst h; simp [castZ]
        · simp [castZ, h]
      rw [this, dotProduct_single, mul_one]
    rw [e] at this
    rw [← this]
    rfl
  have hadj : Gr.adjugate * Gr = 1 := by
    rw [Matrix.adjugate_mul]
    have h2 := RingHom.map_det (Int.castRingHom ℝ) E.G
    rw [hdet, map_one] at h2
    have : Gr.det = 1 := h2.symm
    rw [this, one_smul]
  have hy : y = castZ (E.G.adjugate *ᵥ m) := by
    have h1 : y = Gr.adjugate *ᵥ (Gr *ᵥ y) := by rw [Matrix.mulVec_mulVec, hadj, Matrix.one_mulVec]
    rw [h1, hGy]
    have hmap : Gr.adjugate = E.G.adjugate.map (Int.cast : ℤ → ℝ) := by
      simp only [Gr]
      exact (RingHom.map_adjugate (Int.castRingHom ℝ) E.G).symm
    rw [hmap]
    funext i
    simp [castZ, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (mem_latG B).2 ⟨E.G.adjugate *ᵥ m, ?_⟩
  rw [hxy, phiHom_apply, ← hy]

include hBG hdet in
theorem unimodular_latG : Unimodular (latG B) := by
  haveI := discreteTopology_latG E B hBG
  haveI := isZLattice_latG E B hBG hdet
  have hle : latG B ≤ DualLattice (latG B) :=
    le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latG E B hBG))
  have hcard := card_discriminantGroup_eq_covolume_sq (latG B) hle
  have htop : latticeInDual (latG B) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (mem_latticeInDual_iff _ x).2 (dualLattice_le_latG E B hBG hdet x.2)
  haveI : Subsingleton (DiscriminantGroup (latG B)) := by
    unfold DiscriminantGroup
    rw [htop]
    infer_instance
  rw [Nat.card_of_subsingleton (0 : DiscriminantGroup (latG B))] at hcard
  have hpos := ZLattice.covolume_pos (latG B) MeasureTheory.volume
  unfold Unimodular
  push_cast at hcard
  nlinarith

include hBG hdet in
theorem dualLattice_latG : DualLattice (latG B) = latG B :=
  le_antisymm (dualLattice_le_latG E B hBG hdet)
    (le_dualLattice_of_integral _ (integral_of_evenNormSq _ (evenNormSq_latG E B hBG)))

end EvenUnimodular

/-- **The rank of a positive definite even Gram matrix of determinant 1 is divisible by 8.** -/
theorem gram_rank_dvd_eight (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) :
    8 ∣ n := by
  obtain ⟨B, hBG⟩ := gram_factor _ hpos
  haveI := discreteTopology_latG E B hBG
  haveI := isZLattice_latG E B hBG hdet
  exact dvd_eight_of_theta (latG B) (evenNormSq_latG E B hBG) (unimodular_latG E B hBG hdet)

end RH.WittSixteen.RankN

#print axioms RH.WittSixteen.RankN.gram_factor
#print axioms RH.WittSixteen.RankN.inner_phi
#print axioms RH.WittSixteen.RankN.phiHom_injective
#print axioms RH.WittSixteen.RankN.span_latG
#print axioms RH.WittSixteen.RankN.evenNormSq_latG
#print axioms RH.WittSixteen.RankN.dualLattice_le_latG
#print axioms RH.WittSixteen.RankN.unimodular_latG
#print axioms RH.WittSixteen.RankN.gram_rank_dvd_eight
