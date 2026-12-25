import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice
import Vendor.Whole.Dec24.GravityLaw.FormFlow.Exists
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow

/-!
# The lattice whose points are in the half-plane has an evolution

`UnfoldedLattice.lean` defines the evolutions of the lattice whose points are in `ℍ` (`IsUnfoldedFlow`) and leaves open whether there is one: the proof for the
table lattice (`Root/LatticeFlow.lean`, `exists_latticeFlow`) uses a Hilbert basis of eigenvectors, and this lattice has none at coupling `0` (`no_ground_state`).
Here the lattice is put in the form of `FormFlow/Basic.lean`, data of a form that depends on the time with no basis asked, and `FormFlow/Exists.lean` gives the
evolution.

* **`exists_unfoldedFlow`**: for couplings `g`, `c` whose `eps` is positive and of class `C¹` and whose `rate` is continuous there is an evolution with
  `IsUnfoldedFlow`. **`exists_unfoldedGowdyFlow`**: in particular for `gRen Z ħ`, `cCl ħ`, the couplings of the quantised Gowdy wave map with any renormalisation
  `Z > 0`, on any number of points. `exists_unfoldedClassicalFlow`: for the classical couplings `gCl ħ`, `cCl ħ`, those of the cover law `unfolded_cover`.

* **The coupling on one form domain.** For every coupling `ε > 0` the form domain is that of coupling `1`. `coupB`: the operator on `QU N 1` with
  `⟪u, coupB v⟫ = ∑_i ⟪d(z_i, z_{i+1}) u, d(z_i, z_{i+1}) v⟫`; `coupB_symm`, `re_coupB`, `coup_le` (`0 ≤ coupB ≤ 1`). The form at coupling `ε` is
  `⟪u, (1 + (ε − 1) coupB) u⟫ − ‖u‖²_H`, and **`coer_coupB`**: `min 1 ε ‖u‖² ≤ ⟪u, (1 + (ε − 1) coupB) u⟫`.
* **The core.** `inner_coupB_toQU`: on a function `F` of the core `coupB F` is given by the state `coupling · F = hvU 1 F − hvU 0 F`. `hvU_affine`: the
  differential expression `hamH ε F` is `hamH 0 F + ε (hamH 1 F − hamH 0 F)`.
* **The lowest energy is continuous in the coupling.** `energyU_toQU`: on the core the energy at coupling `ε` is `e0 F + ε c1 F`. `botU_eq_core`: `botU` is the
  infimum over the unit vectors of the core. `botU_mono`, `botU_le_mul`: for `0 < ε₁ ≤ ε₂`, `botU ε₁ ≤ botU ε₂ ≤ (ε₂/ε₁) botU ε₁`. **`continuousOn_botU`**:
  `botU N` is continuous on `ε > 0`.
* **The data.** `unfoldedSys`: for couplings `g`, `c` whose `eps` is positive and of class `C¹` and whose `rate` is continuous, the lattice of `n + 1` points as
  an `FSys (QU n 1) (HU n)`, with coupling `eps − 1`, rate `rate` and shift `botU ∘ eps`. **`flow_of_hasFlow`**: an evolution of these data
  (`FSys.HasFlow`) is an evolution of the lattice (`IsUnfoldedFlow`).

What is not here: a proof of `UnfoldedLimitClause` or of `DecouplesU`; the evolution at a time where `eps = 0`; that the evolution is the only one with
`IsUnfoldedFlow`; whether the lattice has a lowest state at a positive coupling.

On the proof path: the lattice on which a solution whose neighbouring points have a wall between them can be followed has an evolution at every finite number of
points, as the table lattice has (`exists_gowdyFlow`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedFlow

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
  RH.GravityLaw.UnfoldedLattice RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. The components at different couplings -/

/-- The derivatives of a function of the core do not depend on the coupling. -/
theorem cvU_grad (ε : ℝ) (p : Fin (N + 1) × Bool) (F : CoreU (N + 1)) :
    cvU ε (Sum.inl (some p)) F = cvU 0 (Sum.inl (some p)) F := rfl

/-- The component `√ε d(z_i, z_{i+1}) F` is `√ε` times that of coupling `1`. -/
theorem cvU_inr (ε : ℝ) (i : Fin (N + 1)) (F : CoreU (N + 1)) :
    cvU ε (Sum.inr i) F = ((√ε : ℝ) : ℂ) • cvU 1 (Sum.inr i) F := by
  refine Lp.ext ?_
  filter_upwards [cvU_ae ε (Sum.inr i) F, cvU_ae 1 (Sum.inr i) F, Lp.coeFn_smul ((√ε : ℝ) : ℂ) (cvU 1 (Sum.inr i) F)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  simp only [compU, Real.sqrt_one, one_mul, smul_eq_mul]
  push_cast
  ring

theorem cvU_inr_zero (i : Fin (N + 1)) (F : CoreU (N + 1)) : cvU 0 (Sum.inr i) F = 0 := by
  rw [cvU_inr, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]

theorem norm_cvU_inr {ε : ℝ} (hε : 0 ≤ ε) (i : Fin (N + 1)) (F : CoreU (N + 1)) :
    ‖cvU ε (Sum.inr i) F‖ ^ 2 = ε * ‖cvU 1 (Sum.inr i) F‖ ^ 2 := by
  rw [cvU_inr, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hε]

/-- **The differential expression is affine in the coupling.** -/
theorem hvU_affine (ε : ℝ) (F : CoreU (N + 1)) : hvU ε F = hvU 0 F + (ε : ℂ) • (hvU 1 F - hvU 0 F) := by
  refine Lp.ext ?_
  filter_upwards [hvU_ae ε F, hvU_ae 0 F, hvU_ae 1 F, Lp.coeFn_add (hvU 0 F) ((ε : ℂ) • (hvU 1 F - hvU 0 F)),
    Lp.coeFn_smul (ε : ℂ) (hvU 1 F - hvU 0 F), Lp.coeFn_sub (hvU 1 F) (hvU 0 F)] with z h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h6, Pi.sub_apply, h2, h3]
  simp only [hamH, smul_eq_mul]
  push_cast
  ring

/-! ## 2. The coupling as an operator on the form domain of coupling `1` -/

/-- The component `d(z_i, z_{i+1}) u` of a vector of the form domain of coupling `1`. -/
def gapC (N : ℕ) (i : Fin (N + 1)) : QU N 1 →L[ℂ] HU N :=
  (PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inr i) : GSU N →L[ℂ] HU N) ∘L (QU N 1).subtypeL

theorem gapC_apply (i : Fin (N + 1)) (u : QU N 1) : gapC N i u = (u : GSU N) (Sum.inr i) := rfl

/-- **The coupling as an operator on the form domain**: `⟪u, coupB v⟫ = ∑_i ⟪d(z_i, z_{i+1}) u, d(z_i, z_{i+1}) v⟫`. -/
def coupB (N : ℕ) : QU N 1 →L[ℂ] QU N 1 := ∑ i, ContinuousLinearMap.adjoint (gapC N i) ∘L gapC N i

theorem inner_coupB (u v : QU N 1) : ⟪u, coupB N v⟫_ℂ = ∑ i, ⟪gapC N i u, gapC N i v⟫_ℂ := by
  have h : coupB N v = ∑ i, ContinuousLinearMap.adjoint (gapC N i) (gapC N i v) := by
    show (∑ i, ContinuousLinearMap.adjoint (gapC N i) ∘L gapC N i) v = _
    rw [sum_apply]
    rfl
  rw [h, inner_sum]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_right (gapC N i) u (gapC N i v)

theorem coupB_symm (u v : QU N 1) : ⟪coupB N u, v⟫_ℂ = ⟪u, coupB N v⟫_ℂ := by
  have h1 : ⟪coupB N u, v⟫_ℂ = conj ⟪v, coupB N u⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) (coupB N u) v).symm
  rw [h1, inner_coupB, inner_coupB, map_sum]
  exact Finset.sum_congr rfl fun i _ => inner_conj_symm (𝕜 := ℂ) (gapC N i u) (gapC N i v)

theorem re_coupB (u : QU N 1) : (⟪u, coupB N u⟫_ℂ).re = ∑ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2 := by
  rw [inner_coupB, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (gapC N i u)

theorem coup_nonneg (u : QU N 1) : 0 ≤ ∑ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity

/-- The coupling is at most the norm of the form domain of coupling `1`. -/
theorem coup_le (u : QU N 1) : ∑ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_QU, energyU]
  have h1 : 0 ≤ ‖embU N 1 u‖ ^ 2 := by positivity
  have h2 : 0 ≤ ∑ i, (‖(u : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- **The form of every coupling `ε > 0` bounds the norm of the form domain of coupling `1`.** -/
theorem coer_coupB (ε : ℝ) (u : QU N 1) : min 1 ε * ‖u‖ ^ 2 ≤ (⟪u, pert (coupB N) (ε - 1) u⟫_ℂ).re := by
  rw [re_inner_pert, re_coupB]
  have h1 := coup_le u
  have h0 := coup_nonneg u
  rcases le_total 1 ε with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- On the core the coupling is the integral of `coupling · K̄ F`. -/
theorem coup_core (K F : CoreU (N + 1)) :
    ∑ i, ⟪cvU 1 (Sum.inr i) K, cvU 1 (Sum.inr i) F⟫_ℂ = ⟪stU K, hvU 1 F - hvU 0 F⟫_ℂ := by
  have h1 := inner_grU (N := N) zero_le_one K F
  have h0 := inner_grU (N := N) (le_refl (0 : ℝ)) K F
  rw [inner_GSU] at h1 h0
  have a1 : ⟪stU K, stU F⟫_ℂ + ∑ i, (⟪cvU 0 (Sum.inl (some (i, true))) K, cvU 0 (Sum.inl (some (i, true))) F⟫_ℂ +
      ⟪cvU 0 (Sum.inl (some (i, false))) K, cvU 0 (Sum.inl (some (i, false))) F⟫_ℂ) +
        ∑ i, ⟪cvU 1 (Sum.inr i) K, cvU 1 (Sum.inr i) F⟫_ℂ = ⟪stU K, stU F + hvU 1 F⟫_ℂ := h1
  have a0 : ⟪stU K, stU F⟫_ℂ + ∑ i, (⟪cvU 0 (Sum.inl (some (i, true))) K, cvU 0 (Sum.inl (some (i, true))) F⟫_ℂ +
      ⟪cvU 0 (Sum.inl (some (i, false))) K, cvU 0 (Sum.inl (some (i, false))) F⟫_ℂ) +
        ∑ i, ⟪cvU 0 (Sum.inr i) K, cvU 0 (Sum.inr i) F⟫_ℂ = ⟪stU K, stU F + hvU 0 F⟫_ℂ := h0
  have e : ∑ i, ⟪cvU 0 (Sum.inr i) K, cvU 0 (Sum.inr i) F⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [cvU_inr_zero, inner_zero_left]
  rw [e, add_zero] at a0
  rw [inner_add_right] at a1 a0
  rw [inner_sub_right]
  linear_combination a1 - a0

/-- **On a function of the core the coupling is given by a state**: `coupling · F = hamH 1 F − hamH 0 F`. -/
theorem inner_coupB_toQU (v : QU N 1) (F : CoreU (N + 1)) : ⟪v, coupB N (toQU 1 F)⟫_ℂ = ⟪embU N 1 v, hvU 1 F - hvU 0 F⟫_ℂ := by
  rw [inner_coupB]
  refine QU_induction (ε := 1)
    (P := fun u : GSU N => ∑ i, ⟪u (Sum.inr i), cvU 1 (Sum.inr i) F⟫_ℂ = ⟪u (Sum.inl none), hvU 1 F - hvU 0 F⟫_ℂ) ?_ (fun K => coup_core K F) v
  exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_compU _).inner continuous_const)
    ((continuous_compU _).inner continuous_const)

/-! ## 3. The lowest energy is continuous in the coupling -/

/-- The energy of a function of the core without the coupling. -/
def e0 (F : CoreU (N + 1)) : ℝ :=
  ∑ i, (‖cvU 0 (Sum.inl (some (i, true))) F‖ ^ 2 + ‖cvU 0 (Sum.inl (some (i, false))) F‖ ^ 2)

/-- The coupling of a function of the core: `∫ coupling |F|²`. -/
def c1 (F : CoreU (N + 1)) : ℝ := ∑ i, ‖cvU 1 (Sum.inr i) F‖ ^ 2

theorem e0_nonneg (F : CoreU (N + 1)) : 0 ≤ e0 F := Finset.sum_nonneg fun i _ => by positivity

theorem c1_nonneg (F : CoreU (N + 1)) : 0 ≤ c1 F := Finset.sum_nonneg fun i _ => by positivity

/-- **On the core the energy is affine in the coupling.** -/
theorem energyU_toQU {ε : ℝ} (hε : 0 ≤ ε) (F : CoreU (N + 1)) : energyU ε (toQU ε F) = e0 F + ε * c1 F := by
  have h1 : ∑ i, ‖((toQU ε F : QU N ε) : GSU N) (Sum.inr i)‖ ^ 2 = ε * c1 F := by
    rw [c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => norm_cvU_inr hε i F
  rw [energyU, h1]
  rfl

/-- The energies of the unit vectors of the core at the coupling `ε`. -/
def coreSet (N : ℕ) (ε : ℝ) : Set ℝ := {e | ∃ F : CoreU (N + 1), ‖stU F‖ = 1 ∧ energyU ε (toQU ε F) = e}

/-- The energies of the unit vectors of the form domain: the set of which `botU` is the infimum. -/
def formSet (N : ℕ) (ε : ℝ) : Set ℝ := {e | ∃ u : QU N ε, ‖embU N ε u‖ = 1 ∧ energyU ε u = e}

theorem botU_def (ε : ℝ) : botU N ε = sInf (formSet N ε) := rfl

theorem coreSet_subset (ε : ℝ) : coreSet N ε ⊆ formSet N ε := by
  rintro _ ⟨F, h1, rfl⟩
  exact ⟨toQU ε F, h1, rfl⟩

theorem bddBelow_formSet (ε : ℝ) : BddBelow (formSet N ε) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact energyU_nonneg u⟩

theorem bddBelow_coreSet (ε : ℝ) : BddBelow (coreSet N ε) := (bddBelow_formSet ε).mono (coreSet_subset ε)

/-- The core is dense in the form domain. -/
theorem dense_toQU (ε : ℝ) : DenseRange (toQU (N := N) ε) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hu : (u : GSU N) ∈ closure ((LinearMap.range (grU (N := N) ε) : Submodule ℂ (GSU N)) : Set (GSU N)) := u.2
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := Metric.mem_closure_iff.1 hu δ hδ
  exact ⟨toQU ε F, ⟨F, rfl⟩, hF⟩

theorem energyU_eq_sub {ε : ℝ} (u : QU N ε) : energyU ε u = ‖u‖ ^ 2 - ‖embU N ε u‖ ^ 2 := by
  rw [norm_QU]; ring

/-- A unit vector of the form domain has a unit vector of the core with energy as near as one likes. -/
theorem core_near {ε : ℝ} (u : QU N ε) (hu : ‖embU N ε u‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : CoreU (N + 1), ‖stU F‖ = 1 ∧ energyU ε (toQU ε F) ≤ energyU ε u + η := by
  have hc : ContinuousAt (fun a : QU N ε => (‖a‖ ^ 2 - ‖embU N ε a‖ ^ 2) / ‖embU N ε a‖ ^ 2) u :=
    ((continuous_norm.pow 2).sub ((embU N ε).continuous.norm.pow 2)).continuousAt.div
      ((embU N ε).continuous.norm.pow 2).continuousAt (by rw [hu]; norm_num)
  have hv : (‖u‖ ^ 2 - ‖embU N ε u‖ ^ 2) / ‖embU N ε u‖ ^ 2 = energyU ε u := by
    rw [← energyU_eq_sub, hu]; norm_num
  have h1 : ∀ᶠ a : QU N ε in 𝓝 u, (‖a‖ ^ 2 - ‖embU N ε a‖ ^ 2) / ‖embU N ε a‖ ^ 2 < energyU ε u + η := by
    refine hc.eventually (gt_mem_nhds ?_)
    show (‖u‖ ^ 2 - ‖embU N ε u‖ ^ 2) / ‖embU N ε u‖ ^ 2 < energyU ε u + η
    rw [hv]; linarith
  have h2 : ∀ᶠ a : QU N ε in 𝓝 u, 0 < ‖embU N ε a‖ :=
    ((embU N ε).continuous.norm.continuousAt (x := u)).eventually
      (lt_mem_nhds (by show (0 : ℝ) < ‖embU N ε u‖; rw [hu]; exact one_pos))
  obtain ⟨s, hs, ho, hus⟩ := mem_nhds_iff.1 (h1.and h2)
  obtain ⟨F, hF⟩ := (dense_toQU ε).exists_mem_open ho ⟨u, hus⟩
  obtain ⟨h3, h4⟩ := hs hF
  have h4' : 0 < ‖stU F‖ := h4
  refine ⟨((‖stU F‖⁻¹ : ℝ) : ℂ) • F, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h4'.ne']
  · rw [map_smul, energyU_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow, inv_mul_eq_div]
    rw [← energyU_eq_sub] at h3
    exact h3.le

/-- **The lowest energy is the infimum over the unit vectors of the core.** -/
theorem botU_eq_core (ε : ℝ) : botU N ε = sInf (coreSet N ε) := by
  rw [botU_def]
  rcases (formSet N ε).eq_empty_or_nonempty with he | hne
  · have hsub := coreSet_subset (N := N) ε
    rw [he] at hsub
    rw [he, subset_empty_iff.1 hsub]
  · obtain ⟨_, u, hu, rfl⟩ := hne
    obtain ⟨F, hF, -⟩ := core_near u hu one_pos
    have hcn : (coreSet N ε).Nonempty := ⟨_, F, hF, rfl⟩
    refine le_antisymm (csInf_le_csInf (bddBelow_formSet ε) hcn (coreSet_subset ε)) ?_
    refine le_csInf ⟨_, u, hu, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨G, hG, hG'⟩ := core_near v hv hη
    exact (csInf_le (bddBelow_coreSet ε) ⟨G, hG, rfl⟩).trans hG'

theorem botU_nonneg (ε : ℝ) : 0 ≤ botU N ε :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact energyU_nonneg u)

/-- The unit vectors of the core do not depend on the coupling. -/
theorem coreSet_nonempty_iff (ε ε' : ℝ) : (coreSet N ε).Nonempty ↔ (coreSet N ε').Nonempty :=
  ⟨fun ⟨_, F, hF, _⟩ => ⟨_, F, hF, rfl⟩, fun ⟨_, F, hF, _⟩ => ⟨_, F, hF, rfl⟩⟩

/-- **The lowest energy does not decrease with the coupling.** -/
theorem botU_mono {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) : botU N ε₁ ≤ botU N ε₂ := by
  rw [botU_eq_core, botU_eq_core]
  rcases (coreSet N ε₂).eq_empty_or_nonempty with he | hne
  · have he' : coreSet N ε₁ = ∅ := by
      by_contra hc
      exact (((coreSet_nonempty_iff ε₁ ε₂).1 (nonempty_iff_ne_empty.2 hc)).ne_empty) he
    rw [he, he']
  · refine le_csInf hne ?_
    rintro _ ⟨F, hF, rfl⟩
    refine (csInf_le (bddBelow_coreSet ε₁) ⟨F, hF, rfl⟩).trans ?_
    rw [energyU_toQU h1, energyU_toQU (h1.trans h)]
    nlinarith [c1_nonneg F]

/-- **The lowest energy grows at most in proportion to the coupling.** -/
theorem botU_le_mul {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h : ε₁ ≤ ε₂) : botU N ε₂ ≤ ε₂ / ε₁ * botU N ε₁ := by
  have hq : 1 ≤ ε₂ / ε₁ := (one_le_div h1).2 h
  rw [botU_eq_core, botU_eq_core]
  rcases (coreSet N ε₁).eq_empty_or_nonempty with he | hne
  · have he' : coreSet N ε₂ = ∅ := by
      by_contra hc
      exact (((coreSet_nonempty_iff ε₂ ε₁).1 (nonempty_iff_ne_empty.2 hc)).ne_empty) he
    rw [he, he', Real.sInf_empty, mul_zero]
  · rw [← div_le_iff₀' (by positivity)]
    refine le_csInf hne ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [div_le_iff₀' (by positivity)]
    refine (csInf_le (bddBelow_coreSet ε₂) ⟨F, hF, rfl⟩).trans ?_
    rw [energyU_toQU h1.le, energyU_toQU (h1.le.trans h), mul_add, ← mul_assoc, div_mul_cancel₀ _ h1.ne']
    nlinarith [e0_nonneg F]

/-- **The lowest energy of the unfolded lattice is continuous in the coupling**, for positive couplings. -/
theorem continuousOn_botU : ContinuousOn (botU N) (Ioi 0) := by
  intro ε₀ (h0 : 0 < ε₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hb := botU_nonneg (N := N) ε₀
  have hlo : Tendsto (fun ε : ℝ => min 1 (ε / ε₀) * botU N ε₀) (𝓝 ε₀) (𝓝 (botU N ε₀)) := by
    have h : ContinuousAt (fun ε : ℝ => min 1 (ε / ε₀) * botU N ε₀) ε₀ := by fun_prop
    have e : min 1 (ε₀ / ε₀) * botU N ε₀ = botU N ε₀ := by rw [div_self h0.ne', min_self, one_mul]
    simpa [ContinuousAt, e] using h
  have hhi : Tendsto (fun ε : ℝ => max 1 (ε / ε₀) * botU N ε₀) (𝓝 ε₀) (𝓝 (botU N ε₀)) := by
    have h : ContinuousAt (fun ε : ℝ => max 1 (ε / ε₀) * botU N ε₀) ε₀ := by fun_prop
    have e : max 1 (ε₀ / ε₀) * botU N ε₀ = botU N ε₀ := by rw [div_self h0.ne', max_self, one_mul]
    simpa [ContinuousAt, e] using h
  have hpos : ∀ᶠ ε : ℝ in 𝓝 ε₀, 0 < ε := lt_mem_nhds h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hpos] with ε hε
    rcases le_total ε₀ ε with h | h
    · rw [min_eq_left ((one_le_div h0).2 h), one_mul]
      exact botU_mono h0.le h
    · rw [min_eq_right ((div_le_one h0).2 h)]
      have h2 := botU_le_mul (N := N) hε h
      rw [div_mul_eq_mul_div, le_div_iff₀ hε] at h2
      rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      linarith
  · filter_upwards [hpos] with ε hε
    rcases le_total ε₀ ε with h | h
    · rw [max_eq_right ((one_le_div h0).2 h)]
      exact botU_le_mul h0 h
    · rw [max_eq_left ((div_le_one h0).2 h), one_mul]
      exact botU_mono hε.le h

/-! ## 4. The lattice as a form that depends on the time -/

section flow

variable (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ)

/-- **The unfolded lattice of `n + 1` points as a form that depends on the time**, on the form domain of coupling `1`: the coupling `eps − 1` of the
operator `coupB`, the rate `rate`, the shift `botU ∘ eps`. The coupling `eps` of the lattice is asked to be positive: at `eps = 0` the form domain
is another. -/
def unfoldedSys (ε' : ℝ → ℝ) (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hp : ∀ τ, 0 < eps g n τ)
    (hr : Continuous (rate L g c n)) : FSys (QU n 1) (HU n) where
  j := formU n 1
  B := coupB n
  symB := coupB_symm
  ε := fun τ => eps g n τ - 1
  ε' := ε'
  μ := fun τ => min 1 (eps g n τ)
  r := rate L g c n
  l := fun τ => botU n (eps g n τ)
  dε := fun τ => (hd τ).sub_const 1
  cε' := hc
  cμ := continuous_const.min (continuous_iff_continuousAt.2 fun τ => (hd τ).continuousAt)
  pμ := fun τ => lt_min one_pos (hp τ)
  coer := fun τ u => coer_coupB (eps g n τ) u
  cr := hr
  cl := continuousOn_botU.comp_continuous (continuous_iff_continuousAt.2 fun τ => (hd τ).continuousAt) hp

variable {L g c n}

/-- **An evolution of the data is an evolution of the lattice.** -/
theorem flow_of_hasFlow {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hp : ∀ τ, 0 < eps g n τ)
    (hr : Continuous (rate L g c n)) (h : (unfoldedSys L g c n ε' hd hc hp hr).HasFlow) : ∃ V, IsUnfoldedFlow L g c n V := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  refine ⟨V, h1, h2, h3, fun σ x F τ => ?_⟩
  obtain ⟨hdom, e⟩ := hamU_core (eps_nonneg g n τ) F
  refine ⟨hdom, ?_⟩
  have h5 := h4 (toQU 1 F) (stU F + hvU 1 F) (hvU 1 F - hvU 0 F) (fun v => inner_toQU zero_le_one v F)
    (fun v => inner_coupB_toQU v F) σ x τ
  have e2 : (unfoldedSys L g c n ε' hd hc hp hr).gv (stU F) (stU F + hvU 1 F) (hvU 1 F - hvU 0 F) τ =
      hvU (eps g n τ) F - ((botU n (eps g n τ) : ℝ) : ℂ) • stU F := by
    rw [hvU_affine (eps g n τ) F]
    show stU F + hvU 1 F + ((eps g n τ - 1 : ℝ) : ℂ) • (hvU 1 F - hvU 0 F) - ((1 + botU n (eps g n τ) : ℝ) : ℂ) • stU F = _
    push_cast
    module
  have h6 : HasDerivAt (fun t => ⟪stU F, V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) : ℂ) *
      ⟪(unfoldedSys L g c n ε' hd hc hp hr).gv (stU F) (stU F + hvU 1 F) (hvU 1 F - hvU 0 F) τ, V τ σ x⟫_ℂ) τ := h5
  refine h6.congr_deriv ?_
  rw [e2, e, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  ring

/-- **The unfolded lattice with couplings that depend on the time has a unitary evolution**, for couplings whose `eps` is positive and of class `C¹` and
whose `rate` is continuous: the statement `exists_latticeFlow` of the table lattice, for the lattice whose points are in the half-plane. -/
theorem exists_unfoldedFlow (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ) {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε')
    (hp : ∀ τ, 0 < eps g n τ) (hr : Continuous (rate L g c n)) : ∃ V, IsUnfoldedFlow L g c n V :=
  flow_of_hasFlow hd hc hp hr (FSys.exists_flow _)

/-- **The quantised Gowdy wave map on the unfolded lattice has a unitary evolution**, on any number of points and for every renormalisation `Z > 0`. -/
theorem exists_unfoldedGowdyFlow {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) :
    ∃ V, IsUnfoldedFlow L (gRen Z ħ) (cCl ħ) n V := by
  have e : eps (gRen Z ħ) n = fun τ => Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2 := funext fun τ => gRen_eps n hn.le τ
  refine exists_unfoldedFlow L (gRen Z ħ) (cCl ħ) n (ε' := fun τ => -2 * Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) (fun τ => ?_) (by fun_prop)
    (fun τ => ?_) ?_
  · rw [e]
    exact ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp; ring)
  · rw [gRen_eps n hn.le τ]
    positivity
  · rw [funext (gRen_rate n hn hL)]
    exact continuous_const

/-- **With the classical couplings**, those of the cover law `unfolded_cover`, the unfolded lattice has a unitary evolution. -/
theorem exists_unfoldedClassicalFlow {ħ L : ℝ} (n : ℕ) (hħ : 0 < ħ) (hL : 0 < L) : ∃ V, IsUnfoldedFlow L (gCl ħ) (cCl ħ) n V := by
  have e : gCl ħ = gRen (fun _ _ => 1) ħ := by
    funext m τ
    simp [gCl, gRen]
  rw [e]
  exact exists_unfoldedGowdyFlow n (by simpa using hħ) hL

end flow

end RH.GravityLaw.UnfoldedFlow
