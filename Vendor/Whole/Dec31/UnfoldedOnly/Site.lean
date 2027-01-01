import Vendor.Whole.Dec31.UnfoldedOnly.Far
import Vendor.Whole.Dec31.UnfoldedLimit.Glue

/-!
# Functions read with one point in the table

Fourth file of the second half of Root II on the unfolded lattice. `tg j U` is the function that is `U` when the point `j` is in the table, and that a common relabelling does not change; `U` vanishes unless the point `j` is in a compact part `K` of the open table.

* `tg_of_mem`, `tg_near`, `tg_near_zero`. **`inv_tg`**: it is of class `C²`, with the bounds of `U`. `gden_tg`, `lapH_tg`: its gradient and its Laplacian are those of `U`, carried along.
* `Inv.cm`: what a multiplication costs the Hamiltonian: `∑ (−y²Δφ) u − 2 ∑ ∇φ·∇u`. **`frm_mul`**: `frm (w, φu) = frm (φw, u) + ⟪w, cm u⟫`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {N : ℕ} {j : Fin (N + 1)} {U : Cf N → ℝ} {K : Set ℍ}

/-! ## 1. Carrying a function along -/

/-- No relabelling but `1` carries the gauge to meet itself. -/
theorem gset_nr (j : Fin (N + 1)) : ∀ (g : W) (z : Cf N), z ∈ gset j → g • z ∈ gset j → g = 1 := fun _ _ h hg => smul_mem_gset h hg

open Classical in
/-- **The function that is `U` when the point `j` is in the table**, the same after a common relabelling. -/
def tg (j : Fin (N + 1)) (U : Cf N → ℝ) (z : Cf N) : ℝ := if h : ∃ g : W, g • z ∈ gset j then U (Classical.choose h • z) else 0

theorem tg_of_mem {g : W} {z : Cf N} (hg : g • z ∈ gset j) : tg j U z = U (g • z) := by
  have he : ∃ g : W, g • z ∈ gset j := ⟨g, hg⟩
  rw [tg, dif_pos he, glue_uniq (gset_nr j) hg (Classical.choose_spec he)]

theorem tg_of_not {z : Cf N} (h : ¬∃ g : W, g • z ∈ gset j) : tg j U z = 0 := by rw [tg, dif_neg h]

theorem tg_inv (g : W) (z : Cf N) : tg j U (g • z) = tg j U z := by
  by_cases h : ∃ a : W, a • z ∈ gset j
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • z ∈ gset j := by rwa [mul_smul, inv_smul_smul]
    rw [tg_of_mem ha, tg_of_mem h1, mul_smul, inv_smul_smul]
  · rw [tg_of_not h, tg_of_not]
    rintro ⟨a, ha⟩
    exact h ⟨a * g, by rwa [mul_smul]⟩

theorem tg_near {g : W} {z : Cf N} (hg : g • z ∈ gset j) : tg j U =ᶠ[𝓝 z] fun w => U (g • w) := by
  filter_upwards [((isOpen_gset j).preimage (continuous_const_smul g)).mem_nhds hg] with w hw using tg_of_mem hw

/-- Near a configuration only finitely many relabellings carry the point `j` into `K`. -/
theorem site_near (hK : IsCompact K) (j : Fin (N + 1)) (z : Cf N) (h : ∀ g : W, g • z j ∉ K) : ∀ᶠ w in 𝓝 z, ∀ g : W, g • w j ∉ K := by
  have hK' : IsCompact {w : Fin 1 → ℍ | w 0 ∈ K} := by
    have : {w : Fin 1 → ℍ | w 0 ∈ K} = (Homeomorph.funUnique (Fin 1) ℍ) ⁻¹' K := rfl
    rw [this]; exact (Homeomorph.funUnique (Fin 1) ℍ).isCompact_preimage.2 hK
  have h1 := finite_near hK' (0 : Fin 1) (fun _ => z j) (fun _ => True) fun g _ hg => h g hg
  have hc : Tendsto (fun w : Cf N => (fun _ : Fin 1 => w j)) (𝓝 z) (𝓝 fun _ => z j) := (continuous_pi fun _ => continuous_apply j).tendsto z
  filter_upwards [hc.eventually h1] with w hw g hg
  exact hw g trivial hg

theorem tg_near_zero (hK : IsCompact K) (h0 : ∀ z, z j ∉ K → U z = 0) {z : Cf N} (h : ∀ g : W, g • z j ∉ K) : tg j U =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [site_near hK j z h] with w hw
  by_cases h1 : ∃ g : W, g • w ∈ gset j
  · obtain ⟨g, hg⟩ := h1
    rw [tg_of_mem hg, h0 _ (hw g)]
  · exact tg_of_not h1

theorem tg_nearC {g : W} {z : Cf N} (hg : g • z ∈ gset j) : (fun z => (tg j U z : ℂ)) =ᶠ[𝓝 z] fun w => (U (g • w) : ℂ) := (tg_near (U := U) hg).mono fun _ hw => congrArg (fun x : ℝ => (x : ℂ)) hw

theorem tg_near_zeroC (hK : IsCompact K) (h0 : ∀ z, z j ∉ K → U z = 0) {z : Cf N} (h : ∀ g : W, g • z j ∉ K) : (fun z => (tg j U z : ℂ)) =ᶠ[𝓝 z] fun _ => 0 :=
  (tg_near_zero hK h0 h).mono fun _ hw => (congrArg (fun x : ℝ => (x : ℂ)) hw).trans Complex.ofReal_zero

theorem tg_cases (hKt : K ⊆ tile) (z : Cf N) : (∃ g : W, g • z ∈ gset j) ∨ ∀ g : W, g • z j ∉ K := by
  by_cases h : ∃ g : W, g • z j ∈ K
  · obtain ⟨g, hg⟩ := h
    exact Or.inl ⟨g, hKt hg⟩
  · exact Or.inr fun g hg => h ⟨g, hg⟩

/-- The same for the complex function. -/
theorem c2_tg (hK : IsCompact K) (hKt : K ⊆ tile) (h0 : ∀ z, z j ∉ K → U z = 0) (hU : C2N fun z => (U z : ℂ)) : C2N fun z => (tg j U z : ℂ) := by
  intro ζ hζ
  obtain ⟨z, rfl⟩ := upN_cases hζ
  refine ContDiffAt.contDiffWithinAt ?_
  rcases tg_cases (j := j) hKt z with ⟨g, hg⟩ | h
  · exact ((hU.smul g).contDiffAt (isOpen_upN.mem_nhds hζ)).congr_of_eventuallyEq (exN_eventually (tg_nearC hg))
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (exN_eventually (tg_near_zeroC hK h0 h))

/-- The gradient, carried along. -/
theorem gden_tg (hU : C2N fun z => (U z : ℂ)) {g : W} {z : Cf N} (hg : g • z ∈ gset j) (i : Fin (N + 1)) :
    gden i (fun z => (tg j U z : ℂ)) z = gden i (fun z => (U z : ℂ)) (g • z) := by
  have h1 : (fun z => (tg j U z : ℂ)) =ᶠ[𝓝 z] fun w => (U (g • w) : ℂ) := tg_nearC hg
  rw [gden, DD_congr h1, DD_congr h1]
  exact gden_smul hU g i z

theorem lapH_const0 (i : Fin (N + 1)) (z : Cf N) : lapH i (fun _ : Cf N => (0 : ℂ)) z = 0 := by
  have h2 := lapH_const_mul (UnfoldedLimit.c2_zero (M := N + 1)) 0 i z
  simpa using h2

theorem lapH_congr {F G : Cf N → ℂ} (hF : C2N F) (hG : C2N G) {z : Cf N} (h : F =ᶠ[𝓝 z] G) (i : Fin (N + 1)) : lapH i F z = lapH i G z := by
  have h1 : ∀ v, DD v i F =ᶠ[𝓝 z] DD v i G := fun v => h.eventuallyEq_nhds.mono fun w hw => DD_congr hw v i
  rw [lapH_eq hF, lapH_eq hG, DD_congr (h1 1), DD_congr (h1 Complex.I), (h1 Complex.I).self_of_nhds]

/-- The Laplacian, carried along. -/
theorem lapH_tg (hK : IsCompact K) (hKt : K ⊆ tile) (h0 : ∀ z, z j ∉ K → U z = 0) (hU : C2N fun z => (U z : ℂ)) {g : W} {z : Cf N} (hg : g • z ∈ gset j) (i : Fin (N + 1)) :
    lapH i (fun z => (tg j U z : ℂ)) z = lapH i (fun z => (U z : ℂ)) (g • z) := by
  have h1 : (fun z => (tg j U z : ℂ)) =ᶠ[𝓝 z] fun w => (U (g • w) : ℂ) := tg_nearC hg
  rw [lapH_congr (c2_tg hK hKt h0 hU) (hU.smul g) h1]
  exact lapH_smul hU g i z

/-- **A function read with one point in the table is one that a common relabelling does not change, with its bounds.** -/
theorem inv_tg (hK : IsCompact K) (hKt : K ⊆ tile) (h0 : ∀ z, z j ∉ K → U z = 0) (hU : C2N fun z => (U z : ℂ)) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, |U z| ≤ B) (hg : ∀ i z, gden i (fun z => (U z : ℂ)) z ≤ B ^ 2) : Inv (tg j U) B where
  smooth := c2_tg hK hKt h0 hU
  inv := tg_inv
  bd z := by
    by_cases h : ∃ g : W, g • z ∈ gset j
    · obtain ⟨g, hg⟩ := h
      rw [tg_of_mem hg]; exact hb _
    · rw [tg_of_not h, abs_zero]; exact hB
  grad i b z := by
    have h1 : gden i (fun z => (tg j U z : ℂ)) z ≤ B ^ 2 := by
      rcases tg_cases (j := j) hKt z with ⟨g, h⟩ | h
      · rw [gden_tg hU h]; exact hg _ _
      · have h1 : (fun z => (tg j U z : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := tg_near_zeroC hK h0 h
        rw [gden, DD_congr h1, DD_congr h1, DD_const, DD_const, norm_zero]; nlinarith [sq_nonneg B]
    refine le_of_sq_le_sq (le_trans ?_ h1) hB
    rw [gden]
    cases b
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)

/-! ## 2. What a multiplication costs the Hamiltonian -/

variable {φ : Cf N → ℝ} {B : ℝ}

/-- The Laplacian of the function at a point as a continuous function. -/
def Inv.lp (h : Inv φ B) (i : Fin (N + 1)) : C(Cf N, ℂ) := ⟨lapH i fun z => (φ z : ℂ), continuous_lapH h.smooth i⟩

/-- **What a multiplication costs the Hamiltonian.** -/
def Inv.cm (h : Inv φ B) {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') : QU N 1 →L[ℂ] HU N :=
  ∑ i, (bmul (h.lp i) B' (h' i) ∘L embU N 1 - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) ∘L gradU i b)

theorem lapH_mul (h : Inv φ B) {F : Cf N → ℂ} (hF : C2N F) (i : Fin (N + 1)) (z : Cf N) :
    lapH i (fun z => (φ z : ℂ) * F z) z = (φ z : ℂ) * lapH i F z + lapH i (fun z => (φ z : ℂ)) z * F z -
      2 * (DD 1 i (fun z => (φ z : ℂ)) z * DD 1 i F z + DD Complex.I i (fun z => (φ z : ℂ)) z * DD Complex.I i F z) := by
  have e : ∀ v, DD v i (fun z => (φ z : ℂ) * F z) = fun z => DD v i (fun z => (φ z : ℂ)) z * F z + (φ z : ℂ) * DD v i F z := fun v => funext fun z => DD_mul h.smooth.c1 hF.c1 v i z
  have k1 : ∀ v, C1N fun z => DD v i (fun z => (φ z : ℂ)) z * F z := fun v => (c1_DD h.smooth v i).mul hF.c1
  have k2 : ∀ v, C1N fun z => (φ z : ℂ) * DD v i F z := fun v => C1N.mul h.smooth.c1 (c1_DD hF v i)
  have e2 : ∀ v, DD v i (DD v i fun z => (φ z : ℂ) * F z) z = DD v i (DD v i fun z => (φ z : ℂ)) z * F z + 2 * (DD v i (fun z => (φ z : ℂ)) z * DD v i F z) + (φ z : ℂ) * DD v i (DD v i F) z := fun v => by
    rw [e, DD_add (k1 v) (k2 v), DD_mul (c1_DD h.smooth v i) hF.c1, DD_mul h.smooth.c1 (c1_DD hF v i)]
    ring
  have hm : C2N fun z => (φ z : ℂ) * F z := ContDiffOn.mul h.smooth hF
  rw [lapH_eq hm, lapH_eq hF, lapH_eq h.smooth, e2, e2, e]
  ring

/-- The form against a function of the core. -/
theorem frm_core (ε : ℝ) (w : QU N 1) (F : CoreU (N + 1)) : frm ε w (toQU 1 F) = ⟪embU N 1 w, hvU ε F⟫_ℂ := by
  have h1 := inner_MM ε w (toQU 1 F)
  rw [inner_pert, inner_toQU zero_le_one, inner_coupB_toQU, embU_toQU] at h1
  rw [hvU_affine ε F]
  simp only [inner_add_right, inner_sub_right, inner_smul_right] at h1 ⊢
  push_cast at h1
  linear_combination -h1

/-- **The form of a product.** -/
theorem frm_mul (h : Inv φ B) {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') (ε : ℝ) (w u : QU N 1) :
    frm ε w (h.mulQ u) = frm ε (h.mulQ w) u + ⟪embU N 1 w, h.cm h' u⟫_ℂ := by
  have cfr : ∀ w : QU N 1, Continuous fun u : QU N 1 => frm ε w u := fun w => by
    unfold frm
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => continuous_const.inner (gradU i b).continuous).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.inner (gapC N i).continuous))
  refine (dense_toQU (N := N) 1).induction_on (p := fun u => frm ε w (h.mulQ u) = frm ε (h.mulQ w) u + ⟪embU N 1 w, h.cm h' u⟫_ℂ) u
    (isClosed_eq ((cfr w).comp h.mulQ.continuous) ((cfr _).add (continuous_const.inner (h.cm h').continuous))) fun F => ?_
  rw [h.mulQ_toQU, frm_core ε, frm_core ε, h.mulQ_none, bmul_symm _ _ h.fn_real, ← inner_add_right]
  congr 1
  refine Lp.ext ?_
  have hF : IsCoreU F.1 := F.2
  have e0 : h.cm h' (toQU 1 F) = ∑ i, (bmul (h.lp i) B' (h' i) (stU F) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (cvU 1 (Sum.inl (some (i, b))) F)) := by
    rw [Inv.cm, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_apply, smul_apply, sum_apply]
    rfl
  have e1 : ((∑ i, (bmul (h.lp i) B' (h' i) (stU F) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (cvU 1 (Sum.inl (some (i, b))) F)) : HU N) : Cf N → ℂ) =ᵐ[muU N]
      fun z => ∑ i, (lapH i (fun z => (φ z : ℂ)) z * F.1 z - 2 * (DD 1 i (fun z => (φ z : ℂ)) z * DD 1 i F.1 z + DD Complex.I i (fun z => (φ z : ℂ)) z * DD Complex.I i F.1 z)) := by
    have k : ∀ i, ((bmul (h.lp i) B' (h' i) (stU F) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (cvU 1 (Sum.inl (some (i, b))) F) : HU N) : Cf N → ℂ) =ᵐ[muU N]
        fun z => lapH i (fun z => (φ z : ℂ)) z * F.1 z - 2 * (DD 1 i (fun z => (φ z : ℂ)) z * DD 1 i F.1 z + DD Complex.I i (fun z => (φ z : ℂ)) z * DD Complex.I i F.1 z) := fun i => by
      rw [Fintype.sum_bool]
      filter_upwards [Lp.coeFn_sub (bmul (h.lp i) B' (h' i) (stU F)) ((2 : ℂ) • (bmul (h.gr i true) B (h.grad i true) (cvU 1 (Sum.inl (some (i, true))) F) + bmul (h.gr i false) B (h.grad i false) (cvU 1 (Sum.inl (some (i, false))) F))),
        Lp.coeFn_smul (2 : ℂ) (bmul (h.gr i true) B (h.grad i true) (cvU 1 (Sum.inl (some (i, true))) F) + bmul (h.gr i false) B (h.grad i false) (cvU 1 (Sum.inl (some (i, false))) F)),
        Lp.coeFn_add (bmul (h.gr i true) B (h.grad i true) (cvU 1 (Sum.inl (some (i, true))) F)) (bmul (h.gr i false) B (h.grad i false) (cvU 1 (Sum.inl (some (i, false))) F)),
        bmul_ae (h.lp i) (h' i) (stU F), bmul_ae (h.gr i true) (h.grad i true) (cvU 1 (Sum.inl (some (i, true))) F), bmul_ae (h.gr i false) (h.grad i false) (cvU 1 (Sum.inl (some (i, false))) F),
        stU_ae F, cvU_ae 1 (Sum.inl (some (i, true))) F, cvU_ae 1 (Sum.inl (some (i, false))) F] with z a1 a2 a3 a4 a5 a6 a7 a8 a9
      rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Pi.add_apply, a4, a5, a6, a7, a8, a9]
      rfl
    have hs := Lp.coeFn_finsetSum (μ := muU N) (p := 2) Finset.univ fun i => (bmul (h.lp i) B' (h' i) (stU F) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (cvU 1 (Sum.inl (some (i, b))) F) : HU N)
    filter_upwards [hs, ae_all_iff.2 k] with z a b
    rw [a, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => b i
  rw [e0]
  filter_upwards [hvU_ae ε (h.mulC F), Lp.coeFn_add (bmul h.fn B h.fn_le (hvU ε F)) (∑ i, (bmul (h.lp i) B' (h' i) (stU F) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (cvU 1 (Sum.inl (some (i, b))) F))),
    bmul_ae h.fn h.fn_le (hvU ε F), hvU_ae ε F, e1] with z a b c d e
  rw [a, b, Pi.add_apply, c, d, e]
  show hamH ε (fun z => (φ z : ℂ) * F.1 z) z = (φ z : ℂ) * hamH ε F.1 z + _
  simp only [hamH, lapH_mul h hF.smooth, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.inv_tg
#print axioms RH.GravityLaw.UnfoldedOnly.lapH_tg
#print axioms RH.GravityLaw.UnfoldedOnly.frm_mul
