import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Theta24
import Vendor.Whole.Dec24.NiemeierClasses.HarmTheta24

/-!
# The design identity for the roots of every even unimodular lattice of `ℚ²⁴`

Tom, 2026-12-24 (the Niemeier job, part (B)). The rank-24 copy of `RH.WittSixteen`'s `ThetaRoots`: for `GoodLatN A`,
`A ⊂ ℚ²⁴`, the theta series of `latR A` with coefficient `⟨v, a⟩² − ⟨v, b⟩²` (`‖a‖ = ‖b‖`) is a cusp form of weight 14,
hence zero (`RH.NiemeierClasses.Harm.shell_sum_harm_eq_zero`, through `cusp14_eq_zero`); so
`T(a) = Σ_{‖v‖² = 2} ⟨v, a⟩² = (N/12) ‖a‖²` for the `N` roots (`design_real`), and in `ℚ²⁴`
**`Σ_{r · r = 4} (r · x)² = (N/6) (x · x)`** (`design_of_goodLat`). This is Venkov's identity: the roots form a spherical
2-design. Consequences (`roots_span`): if `N > 0`, a vector orthogonal to every root is `0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses

open RH.D16Rung
open RH.PlaneJoins (shellL rR rL)
open RH.AbsoluteShtuka (halfDot_apply)
open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

variable {A : AddSubgroup V24}

/-- The roots of `A ⊂ ℚ²⁴`: `r · r = 4`. -/
def rootsOf24 (A : AddSubgroup V24) : Set V24 := {r | r ∈ A ∧ r ⬝ᵥ r = 4}

/-- The roots of `latR A` in `ℝ²⁴`: its vectors of norm² 2. -/
def shellF (hA : GoodLatN A) : Finset ℝ²⁴ :=
  (@finite_thetaShell (latR A) (discreteTopology_latR hA) 1).toFinset

theorem mem_shellF (hA : GoodLatN A) {v : ℝ²⁴} : v ∈ shellF hA ↔ v ∈ latR A ∧ ‖v‖ ^ 2 = 2 := by
  rw [shellF, Set.Finite.mem_toFinset]
  show v ∈ latR A ∧ ‖v‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) ↔ _
  norm_num

theorem card_shellF (hA : GoodLatN A) : (shellF hA).card = rL A 1 := by
  haveI := discreteTopology_latR hA
  rw [← rR_latR, rR, shellF, Set.ncard_eq_toFinset_card _ (finite_thetaShell (latR A) 1)]

/-- The shell sum over `latR A` as a finite sum. -/
theorem tsum_shell_eq (hA : GoodLatN A) (g : ℝ²⁴ → ℂ) :
    (∑' z : latR A, if ‖(z : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * ((1 : ℕ) : ℝ) then g z else 0) = ∑ v ∈ shellF hA, g v := by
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
def T (hA : GoodLatN A) (a : ℝ²⁴) : ℝ := ∑ v ∈ shellF hA, ⟪v, a⟫ ^ 2

/-- **`T(a) = T(b)` when `‖a‖ = ‖b‖`**: the harmonic theta series of weight 14 vanishes. -/
theorem T_eq_of_norm_eq (hA : GoodLatN A) {a b : ℝ²⁴} (hab : ‖a‖ = ‖b‖) : T hA a = T hA b := by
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

theorem T_smul (hA : GoodLatN A) (c : ℝ) (a : ℝ²⁴) : T hA (c • a) = c ^ 2 * T hA a := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_right]
  ring

/-- `e₀ = (1, 0, …, 0)`. -/
def e0 : ℝ²⁴ := EuclideanSpace.single 0 1

theorem norm_single_one (j : Fin 24) : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²⁴)‖ = 1 := by
  simp

theorem T_eq_norm_sq (hA : GoodLatN A) (a : ℝ²⁴) : T hA a = ‖a‖ ^ 2 * T hA e0 := by
  have h : ‖a‖ = ‖‖a‖ • e0‖ := by
    rw [norm_smul, e0, norm_single_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
  rw [T_eq_of_norm_eq hA h, T_smul]

theorem T_e0 (hA : GoodLatN A) : T hA e0 = (rL A 1 : ℝ) / 12 := by
  have htr : ∑ j : Fin 24, T hA (EuclideanSpace.single j 1) = 2 * (rL A 1 : ℝ) := by
    unfold T
    rw [Finset.sum_comm]
    have : ∀ v ∈ shellF hA, ∑ j : Fin 24, ⟪v, (EuclideanSpace.single j (1 : ℝ) : ℝ²⁴)⟫ ^ 2 = 2 := by
      intro v hv
      rw [← ((mem_shellF hA).1 hv).2, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_shellF]
    rw [nsmul_eq_mul]
    ring
  have heach : ∀ j : Fin 24, T hA (EuclideanSpace.single j 1) = T hA e0 := fun j =>
    T_eq_of_norm_eq hA (by rw [e0, norm_single_one, norm_single_one])
  rw [Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htr
  simp only [nsmul_eq_mul] at htr
  norm_num at htr
  linarith

/-- **The design identity in `ℝ²⁴`**: `Σ_{‖v‖² = 2} ⟨v, a⟩² = (N/12) ‖a‖²`. -/
theorem design_real (hA : GoodLatN A) (a : ℝ²⁴) : T hA a = (rL A 1 : ℝ) / 12 * ‖a‖ ^ 2 := by
  rw [T_eq_norm_sq, T_e0]
  ring

/-! ## Back to `ℚ²⁴` -/

theorem image_rootsOf (hA : GoodLatN A) : emb '' rootsOf24 A = (shellF hA : Set ℝ²⁴) := by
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

theorem rootsOf_finite (hA : GoodLatN A) : (rootsOf24 A).Finite := by
  have h : (emb '' rootsOf24 A).Finite := by rw [image_rootsOf hA]; exact (shellF hA).finite_toSet
  exact h.of_finite_image emb_injective.injOn

theorem rootsOf_eq_shellL : rootsOf24 A = shellL A 1 := by
  ext r
  simp only [rootsOf24, shellL, Set.mem_setOf_eq, halfDot_apply]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, by rw [h]; norm_num⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, by push_cast at h; linarith⟩

/-- **Venkov's design identity in `ℚ²⁴`.** For every even unimodular lattice `A` of `ℚ²⁴` (form `½ x · y`) with `N`
roots (`r · r = 4`), `Σ_r (r · x)² = (N/6) (x · x)` for every `x ∈ ℚ²⁴`. -/
theorem design_of_goodLat (hA : GoodLatN A) (x : V24) :
    ∑ᶠ r ∈ rootsOf24 A, (r ⬝ᵥ x) ^ 2 = (rL A 1 : ℚ) / 6 * (x ⬝ᵥ x) := by
  have hfin := rootsOf_finite hA
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have himg : (shellF hA) = hfin.toFinset.image emb := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Set.Finite.coe_toFinset, image_rootsOf hA]
  have hT := design_real hA (emb x)
  unfold T at hT
  rw [himg, Finset.sum_image (fun r _ r' _ h => emb_injective h)] at hT
  have hcast : ((∑ r ∈ hfin.toFinset, (r ⬝ᵥ x) ^ 2 : ℚ) : ℝ) = (((rL A 1 : ℚ) / 6 * (x ⬝ᵥ x) : ℚ) : ℝ) := by
    push_cast
    have h1 : ∀ r ∈ hfin.toFinset, (((r ⬝ᵥ x : ℚ) : ℝ)) ^ 2 = 4 * ⟪emb r, emb x⟫ ^ 2 := by
      intro r _
      rw [inner_emb]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT, norm_emb_sq]
    ring
  exact_mod_cast hcast

/-- `rootsOf24 A` is the shell `½ x · x = 2` of `RH.PlaneJoins`, so its size is `rL A 1`. -/
theorem ncard_rootsOf24 : (rootsOf24 A).ncard = rL A 1 := by
  rw [rL]
  congr 1
  ext r
  simp only [rootsOf24, shellL, Set.mem_setOf_eq, halfDot_apply]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, by rw [h]; norm_num⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, by push_cast at h; linarith⟩

/-- **The roots are empty or span**: if `A` has a root, a vector orthogonal to every root is `0`. -/
theorem roots_span (hA : GoodLatN A) (hN : 0 < rL A 1) {x : V24} (hx : ∀ r ∈ rootsOf24 A, r ⬝ᵥ x = 0) :
    x = 0 := by
  have h := design_of_goodLat hA x
  have h0 : ∑ᶠ r ∈ rootsOf24 A, (r ⬝ᵥ x) ^ 2 = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [hx r hr]; ring
  rw [h0] at h
  have hN' : (0 : ℚ) < (rL A 1 : ℚ) / 6 := by positivity
  have hxx : x ⬝ᵥ x = 0 := by
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · linarith
    · exact h1
  exact dotProduct_self_eq_zero.1 hxx

end RH.NiemeierClasses
#print axioms RH.NiemeierClasses.mem_shellF
#print axioms RH.NiemeierClasses.card_shellF
#print axioms RH.NiemeierClasses.tsum_shell_eq
#print axioms RH.NiemeierClasses.T_eq_of_norm_eq
#print axioms RH.NiemeierClasses.T_smul
#print axioms RH.NiemeierClasses.norm_single_one
#print axioms RH.NiemeierClasses.T_eq_norm_sq
#print axioms RH.NiemeierClasses.T_e0
#print axioms RH.NiemeierClasses.design_real
#print axioms RH.NiemeierClasses.image_rootsOf
#print axioms RH.NiemeierClasses.rootsOf_finite
#print axioms RH.NiemeierClasses.rootsOf_eq_shellL
#print axioms RH.NiemeierClasses.design_of_goodLat
#print axioms RH.NiemeierClasses.ncard_rootsOf24
#print axioms RH.NiemeierClasses.roots_span
