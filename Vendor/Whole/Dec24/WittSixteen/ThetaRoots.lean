import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RootData
import Vendor.Whole.Dec24.WittSixteen.ThetaSixteen
import Vendor.Whole.Dec24.WittSixteen.HarmTheta

/-!
# The theta half of Witt's classification in rank 16: `GoodLat A → RootData A`

Tom, 2026-12-24 (the `WittRank16` job). For every even unimodular lattice `A ⊂ ℚ¹⁶` (`RH.D16Rung.GoodLat`):

* **480 roots** (`RH.WittSixteen.roots_480_of_goodLat`, `ThetaSixteen.lean`): the theta series is a modular form of weight
  8 for `SL₂(ℤ)` and equals that of `E8 ⊕ E8`.
* **The design identity** (`design_real`): in `latR A ⊂ ℝ¹⁶` (`x ↦ x/√2`), for every `a, b` with `‖a‖ = ‖b‖` the theta
  series with coefficient `⟨v, a⟩² − ⟨v, b⟩²` is a cusp form of weight 10, hence zero
  (`RH.WittSixteen.Harm.shell_sum_harm_eq_zero`); so `T(a) = Σ_{‖v‖² = 2} ⟨v, a⟩²` depends only on `‖a‖`, is
  `‖a‖² T(e₀)`, and the trace `Σ_j T(e_j) = Σ_v ‖v‖² = 2 · 480` gives `T(e₀) = 60`.
* Back in `ℚ¹⁶` (`⟨x/√2, y/√2⟩ = ½ x · y`): `Σ_{r · r = 4} (r · x)² = 120 (x · x)` (`rootData_of_goodLat`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen

open RH.D16Rung (GoodLat V16 latA goodLat_E goodLat_D H2)
open RH.PlaneJoins (shellL)
open RH.AbsoluteShtuka (halfDot_apply)
open RH.CodeLadder (d16Gen)
open SPPort.SpherePacking.Dim16 SPPort.SpherePacking.Dim16.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

local notation "ℝ¹⁶" => EuclideanSpace ℝ (Fin 16)

variable {A : AddSubgroup V16}

/-- The roots of `latR A` in `ℝ¹⁶`: its vectors of norm² 2. -/
def shellF (hA : GoodLat A) : Finset ℝ¹⁶ :=
  (@finite_thetaShell (latR A) (discreteTopology_latR hA) 1).toFinset

theorem mem_shellF (hA : GoodLat A) {v : ℝ¹⁶} : v ∈ shellF hA ↔ v ∈ latR A ∧ ‖v‖ ^ 2 = 2 := by
  rw [shellF, Set.Finite.mem_toFinset]
  show v ∈ latR A ∧ ‖v‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) ↔ _
  norm_num

theorem card_shellF (hA : GoodLat A) : (shellF hA).card = 480 := by
  have h := thetaCoeff_latR hA 1
  rw [roots_480_of_goodLat hA] at h
  exact h

/-- The shell sum over `latR A` as a finite sum. -/
theorem tsum_shell_eq (hA : GoodLat A) (g : ℝ¹⁶ → ℂ) :
    (∑' z : latR A, if ‖(z : ℝ¹⁶)‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) then g z else 0) = ∑ v ∈ shellF hA, g v := by
  classical
  let F' : Finset (latR A) := (shellF hA).subtype (· ∈ latR A)
  rw [tsum_eq_sum (s := F')]
  · rw [← Finset.sum_subtype_of_mem (f := g) (p := (· ∈ latR A)) (fun v hv => ((mem_shellF hA).1 hv).1)]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := ((mem_shellF hA).1 (Finset.mem_subtype.1 hz)).2
    rw [if_pos (by rw [hz']; norm_num)]
  · intro z hz
    rw [if_neg]
    intro h
    apply hz
    exact Finset.mem_subtype.2 ((mem_shellF hA).2 ⟨z.2, by rw [h]; norm_num⟩)

/-- `T(a) = Σ_{‖v‖² = 2} ⟨v, a⟩²`. -/
def T (hA : GoodLat A) (a : ℝ¹⁶) : ℝ := ∑ v ∈ shellF hA, ⟪v, a⟫ ^ 2

/-- **`T(a) = T(b)` when `‖a‖ = ‖b‖`**: the harmonic theta series of weight 10 vanishes. -/
theorem T_eq_of_norm_eq (hA : GoodLat A) {a b : ℝ¹⁶} (hab : ‖a‖ = ‖b‖) : T hA a = T hA b := by
  haveI := discreteTopology_latR hA
  haveI := isZLattice_latR hA
  have h := Harm.shell_sum_harm_eq_zero (latR A) a b (evenNormSq_latR hA) (unimodular_latR hA) hab 1
  rw [tsum_shell_eq hA (fun v => ((Harm.Pw a b v : ℝ) : ℂ))] at h
  have h' : ((∑ v ∈ shellF hA, Harm.Pw a b v : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact h
  have h'' : ∑ v ∈ shellF hA, Harm.Pw a b v = 0 := by exact_mod_cast h'
  unfold T
  simp only [Harm.Pw, Finset.sum_sub_distrib] at h''
  linarith

theorem T_smul (hA : GoodLat A) (c : ℝ) (a : ℝ¹⁶) : T hA (c • a) = c ^ 2 * T hA a := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_right]
  ring

/-- `e₀ = (1, 0, …, 0)`. -/
def e0 : ℝ¹⁶ := EuclideanSpace.single 0 1

theorem norm_single_one (j : Fin 16) : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ¹⁶)‖ = 1 := by
  simp

theorem T_eq_norm_sq (hA : GoodLat A) (a : ℝ¹⁶) : T hA a = ‖a‖ ^ 2 * T hA e0 := by
  have h : ‖a‖ = ‖‖a‖ • e0‖ := by
    rw [norm_smul, e0, norm_single_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
  rw [T_eq_of_norm_eq hA h, T_smul]

theorem T_e0 (hA : GoodLat A) : T hA e0 = 60 := by
  have htr : ∑ j : Fin 16, T hA (EuclideanSpace.single j 1) = 2 * 480 := by
    unfold T
    rw [Finset.sum_comm]
    have : ∀ v ∈ shellF hA, ∑ j : Fin 16, ⟪v, (EuclideanSpace.single j (1 : ℝ) : ℝ¹⁶)⟫ ^ 2 = 2 := by
      intro v hv
      rw [← ((mem_shellF hA).1 hv).2, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_shellF]
    norm_num
  have heach : ∀ j : Fin 16, T hA (EuclideanSpace.single j 1) = T hA e0 := fun j =>
    T_eq_of_norm_eq hA (by rw [e0, norm_single_one, norm_single_one])
  rw [Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htr
  simp only [nsmul_eq_mul] at htr
  norm_num at htr
  linarith

/-- **The design identity in `ℝ¹⁶`**: `Σ_{‖v‖² = 2} ⟨v, a⟩² = 60 ‖a‖²`. -/
theorem design_real (hA : GoodLat A) (a : ℝ¹⁶) : T hA a = 60 * ‖a‖ ^ 2 := by
  rw [T_eq_norm_sq, T_e0]
  ring

/-! ## Back to `ℚ¹⁶` -/

theorem image_rootsOf (hA : GoodLat A) : emb '' rootsOf A = (shellF hA : Set ℝ¹⁶) := by
  ext v
  rw [Finset.mem_coe, mem_shellF]
  constructor
  · rintro ⟨r, ⟨hr, hrr⟩, rfl⟩
    refine ⟨emb_mem_latR hr, ?_⟩
    rw [norm_emb_sq, hrr]
    norm_num
  · rintro ⟨hv, hn⟩
    obtain ⟨r, hr, rfl⟩ := mem_latR.1 hv
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    rw [norm_emb_sq] at hn
    have : ((r ⬝ᵥ r : ℚ) : ℝ) = ((4 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem rootsOf_finite (hA : GoodLat A) : (rootsOf A).Finite := by
  have h : (emb '' rootsOf A).Finite := by rw [image_rootsOf hA]; exact (shellF hA).finite_toSet
  exact h.of_finite_image emb_injective.injOn

theorem rootsOf_eq_shellL : rootsOf A = shellL A 1 := by
  ext r
  simp only [rootsOf, shellL, Set.mem_setOf_eq, halfDot_apply]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, by rw [h]; norm_num⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, by push_cast at h; linarith⟩

/-- **The theta half of Witt's classification in rank 16.** For every even unimodular lattice `A` of `ℚ¹⁶` (form
`½ x · y`), the roots (`r · r = 4`) are 480 and satisfy `Σ_r (r · x)² = 120 (x · x)` for every `x`. -/
theorem rootData_of_goodLat (hA : GoodLat A) : RootData A where
  finite := rootsOf_finite hA
  card := by
    rw [rootsOf_eq_shellL]
    exact roots_480_of_goodLat hA
  design := by
    intro x
    have hfin := rootsOf_finite hA
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have himg : (shellF hA) = hfin.toFinset.image emb := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Set.Finite.coe_toFinset, image_rootsOf hA]
    have hT := design_real hA (emb x)
    unfold T at hT
    rw [himg, Finset.sum_image (fun r _ r' _ h => emb_injective h)] at hT
    have hcast : ((∑ r ∈ hfin.toFinset, (r ⬝ᵥ x) ^ 2 : ℚ) : ℝ) = ((120 * (x ⬝ᵥ x) : ℚ) : ℝ) := by
      push_cast
      have h1 : ∀ r ∈ hfin.toFinset, (((r ⬝ᵥ x : ℚ) : ℝ)) ^ 2 = 4 * ⟪emb r, emb x⟫ ^ 2 := by
        intro r _
        rw [inner_emb]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT, norm_emb_sq]
      ring
    exact_mod_cast hcast

/-- `RootData` for `E8 ⊕ E8`. -/
theorem rootData_E8E8 : RootData (latA H2) := rootData_of_goodLat goodLat_E

/-- `RootData` for `D16⁺`. -/
theorem rootData_D16 : RootData (latA d16Gen) := rootData_of_goodLat goodLat_D

end RH.WittSixteen

#print axioms RH.WittSixteen.mem_shellF
#print axioms RH.WittSixteen.card_shellF
#print axioms RH.WittSixteen.tsum_shell_eq
#print axioms RH.WittSixteen.T_eq_of_norm_eq
#print axioms RH.WittSixteen.T_eq_norm_sq
#print axioms RH.WittSixteen.T_e0
#print axioms RH.WittSixteen.design_real
#print axioms RH.WittSixteen.image_rootsOf
#print axioms RH.WittSixteen.rootsOf_finite
#print axioms RH.WittSixteen.rootsOf_eq_shellL
#print axioms RH.WittSixteen.rootData_of_goodLat
#print axioms RH.WittSixteen.rootData_E8E8
#print axioms RH.WittSixteen.rootData_D16
