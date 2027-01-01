import Vendor.Whole.Dec31.UnfoldedOnly.Snap

/-!
# Functions read with one point near a wall

First file on universes that lie on a wall. In `UnfoldedOnly/Site.lean` a function is read with one point in the open table, where no relabelling but `1` returns. Near a wall the reflection `σ` returns too. A function that is even (or odd) under `σ` can still be read there.

* `Wl c σ D`: a region `D` that meets its copies only under `1` and the reflection `σ z = 2c − z̄`.
* `xt`: the function that is `U` when the point `j` is in `D`, carried along with the sign `ε`. `c2_xt`, `xt_near`, `gden_xt`, `lapH_xt`.
* **`xt_int`**: the integral over all configurations is twice the integral over one copy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

/-- **A region near one wall**: only `1` and the reflection `σ` carry it to meet itself. -/
structure Wl (c : ℝ) (σ : W) (D : Set ℍ) : Prop where
  op : IsOpen D
  cpt : ∃ K, IsCompact K ∧ D ⊆ K
  refl : ∀ z : ℍ, ((σ • z : ℍ) : ℂ) = 2 * c - conj (z : ℂ)
  stab : ∀ z ∈ D, σ • z ∈ D
  only : ∀ (g : W) (z : ℍ), z ∈ D → g • z ∈ D → g = 1 ∨ g = σ

/-- A sign of the relabellings. -/
structure Sg (ε : W → ℝ) : Prop where
  mul : ∀ g h, ε (g * h) = ε g * ε h
  sq : ∀ g, ε g * ε g = 1

theorem sg_one : Sg fun _ => 1 := ⟨fun _ _ => by norm_num, fun _ => by norm_num⟩

theorem sg_chi : Sg chi := ⟨chi_mul, fun g => by exact_mod_cast chi_sq' g⟩

theorem Sg.norm {ε : W → ℝ} (h : Sg ε) (g : W) : ‖(ε g : ℂ)‖ = 1 := by
  have h1 := h.sq g
  have h2 : |ε g| * |ε g| = 1 := by rw [← abs_mul, h1, abs_one]
  rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (ε g)]

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ} (w : Wl c σ D) {ε : W → ℝ} (hε : Sg ε) {j : Fin (N + 1)} {U : Cf N → ℂ} {K : Set ℍ}

/-- `σ` is not `1`: it turns the half plane over. -/
theorem Wl.ne (w : Wl c σ D) : σ ≠ 1 := fun h => by
  have h1 := congrArg Complex.re (w.refl ⟨⟨c + 1, 1⟩, one_pos⟩)
  rw [h, one_smul] at h1
  simp at h1; linarith

/-- The places of the point `j` near the wall. -/
def dset (D : Set ℍ) (j : Fin (N + 1)) : Set (Cf N) := {z | z j ∈ D}

theorem isOpen_dset (w : Wl c σ D) (j : Fin (N + 1)) : IsOpen (dset D j) := w.op.preimage (continuous_apply j)

open Classical in
/-- **The function that is `U` when the point `j` is near the wall**, carried along with the sign `ε`. -/
def xt (D : Set ℍ) (ε : W → ℝ) (j : Fin (N + 1)) (U : Cf N → ℂ) (z : Cf N) : ℂ := if h : ∃ g : W, g • z ∈ dset D j then (ε (Classical.choose h) : ℂ) * U (Classical.choose h • z) else 0

/-- What is needed of `U`: it follows `σ` with the sign. -/
def Ev (σ : W) (D : Set ℍ) (ε : W → ℝ) (j : Fin (N + 1)) (U : Cf N → ℂ) : Prop := ∀ z ∈ dset D j, U (σ • z) = (ε σ : ℂ) * U z

theorem xt_not {z : Cf N} (h : ¬∃ g : W, g • z ∈ dset D j) : xt D ε j U z = 0 := by rw [xt, dif_neg h]

include w in
theorem two_copies {g h : W} {z : Cf N} (hg : g • z ∈ dset D j) (hh : h • z ∈ dset D j) : h = g ∨ h = σ * g := by
  have h1 : (h * g⁻¹) • (g • z j) ∈ D := by rw [smul_smul, inv_mul_cancel_right]; exact hh
  rcases w.only (h * g⁻¹) (g • z j) hg h1 with e | e
  · exact Or.inl (mul_inv_eq_one.1 e)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.1 e)

section basic
variable (hU : Ev σ D ε j U)
include w hε hU

theorem xt_of {g : W} {z : Cf N} (hg : g • z ∈ dset D j) : xt D ε j U z = (ε g : ℂ) * U (g • z) := by
  have he : ∃ g : W, g • z ∈ dset D j := ⟨g, hg⟩
  rw [xt, dif_pos he]
  rcases two_copies w hg (Classical.choose_spec he) with e | e
  · rw [e]
  · rw [e, mul_smul, hU _ hg, hε.mul, Complex.ofReal_mul]
    have : (ε σ : ℂ) * ε σ = 1 := by exact_mod_cast hε.sq σ
    linear_combination ((ε g : ℂ) * U (g • z)) * this

theorem xt_odd (g : W) (z : Cf N) : xt D ε j U (g • z) = (ε g : ℂ) * xt D ε j U z := by
  by_cases h : ∃ a : W, a • z ∈ dset D j
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • z ∈ dset D j := by rwa [mul_smul, inv_smul_smul]
    rw [xt_of w hε hU ha, xt_of w hε hU h1, mul_smul, inv_smul_smul]
    have h2 : (ε a : ℂ) = ε (a * g⁻¹) * ε g := by rw [← Complex.ofReal_mul, ← hε.mul, inv_mul_cancel_right]
    have h3 : (ε g : ℂ) * ε g = 1 := by exact_mod_cast hε.sq g
    rw [h2]; linear_combination (-(ε (a * g⁻¹) : ℂ) * U (a • z)) * h3
  · rw [xt_not h, xt_not, mul_zero]
    rintro ⟨a, ha⟩
    exact h ⟨a * g, by rwa [mul_smul]⟩

theorem xt_near {g : W} {z : Cf N} (hg : g • z ∈ dset D j) : xt D ε j U =ᶠ[𝓝 z] fun v => (ε g : ℂ) * U (g • v) := by
  filter_upwards [((isOpen_dset w j).preimage (continuous_const_smul g)).mem_nhds hg] with v hv using xt_of w hε hU hv

theorem xt_near_zero (hK : IsCompact K) (h0 : ∀ z, z j ∉ K → U z = 0) {z : Cf N} (h : ∀ g : W, g • z j ∉ K) : xt D ε j U =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [site_near hK j z h] with v hv
  by_cases h1 : ∃ g : W, g • v ∈ dset D j
  · obtain ⟨g, hg⟩ := h1
    rw [xt_of w hε hU hg, h0 _ (hv g), mul_zero]
  · exact xt_not h1

end basic

theorem xt_cases (hKD : K ⊆ D) (z : Cf N) : (∃ g : W, g • z ∈ dset D j) ∨ ∀ g : W, g • z j ∉ K := by
  by_cases h : ∃ g : W, g • z j ∈ K
  · obtain ⟨g, hg⟩ := h; exact Or.inl ⟨g, hKD hg⟩
  · exact Or.inr fun g hg => h ⟨g, hg⟩

section smooth
variable (hU : Ev σ D ε j U) (hK : IsCompact K) (hKD : K ⊆ D) (h0 : ∀ z, z j ∉ K → U z = 0)
include w hε hU hK hKD h0

theorem continuous_xt (cU : Continuous U) : Continuous (xt D ε j U) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases xt_cases (j := j) hKD z with ⟨g, hg⟩ | h
  · exact ((continuous_const.mul (cU.comp (continuous_const_smul g))).continuousAt).congr (xt_near w hε hU hg).symm
  · exact continuousAt_const.congr (xt_near_zero w hε hU hK h0 h).symm

theorem c2_xt (cU : C2N U) : C2N (xt D ε j U) := by
  intro ζ hζ
  obtain ⟨z, rfl⟩ := upN_cases hζ
  refine ContDiffAt.contDiffWithinAt ?_
  rcases xt_cases (j := j) hKD z with ⟨g, hg⟩ | h
  · exact (((cU.smul g).const_mul (ε g : ℂ)).contDiffAt (isOpen_upN.mem_nhds hζ)).congr_of_eventuallyEq (exN_eventually (xt_near w hε hU hg))
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (exN_eventually (xt_near_zero w hε hU hK h0 h))

/-- The square of the gradient, carried along. -/
theorem gden_xt (cU : C2N U) (i : Fin (N + 1)) (z : Cf N) : (∀ g : W, g • z ∈ dset D j → gden i (xt D ε j U) z = gden i U (g • z)) ∧ ((∀ g : W, g • z j ∉ K) → gden i (xt D ε j U) z = 0) := by
  constructor
  · intro g hg
    have h1 := xt_near w hε hU hg
    rw [gden, DD_congr h1, DD_congr h1, DD_smul _ (cU.smul g).c1, DD_smul _ (cU.smul g).c1, norm_mul, norm_mul, hε.norm, one_mul, one_mul]
    exact gden_smul cU g i z
  · intro h
    have h1 := xt_near_zero w hε hU hK h0 h
    rw [gden, DD_congr h1, DD_congr h1, DD_const, DD_const]; simp

/-- The Laplacian, carried along. -/
theorem lapH_xt (cU : C2N U) (i : Fin (N + 1)) (z : Cf N) : (∀ g : W, g • z ∈ dset D j → lapH i (xt D ε j U) z = (ε g : ℂ) * lapH i U (g • z)) ∧ ((∀ g : W, g • z j ∉ K) → lapH i (xt D ε j U) z = 0) := by
  have hc := c2_xt w hε hU hK hKD h0 cU
  constructor
  · intro g hg
    rw [lapH_congr hc ((cU.smul g).const_mul (ε g : ℂ)) (xt_near w hε hU hg), lapH_const_mul (cU.smul g), lapH_smul cU g i z]
  · intro h
    rw [lapH_congr hc UnfoldedLimit.c2_zero (xt_near_zero w hε hU hK h0 h), lapH_const0]

end smooth

/-! ## The integral -/

open Classical in
include w in
/-- **Unfolding near a wall**: every configuration is counted twice. -/
theorem xt_int {f h : Cf N → ℝ} (hf : Continuous f) (hh : Continuous h) (f0 : ∀ z, 0 ≤ f z) (h0 : ∀ z, 0 ≤ h z) (hs : ∀ z, z ∉ dset D j → f z = 0)
    (h1 : ∀ z (g : W), g • z ∈ dset D j → h z = f (g • z)) (h2 : ∀ z, (¬∃ g : W, g • z ∈ dset D j) → h z = 0) : ∫ z, f z ∂volN (N + 1) = 2 * ∫ z, h z ∂muU N := by
  have key : ∫⁻ z, ENNReal.ofReal (f z) ∂volN (N + 1) = 2 * ∫⁻ z, ENNReal.ofReal (h z) ∂muU N := by
    rw [(isFundamentalDomain_gset (M := N + 1) 0).lintegral_eq_tsum'' fun z => ENNReal.ofReal (f z),
      ← lintegral_tsum (f := fun (g : W) z => ENNReal.ofReal (f (g • z))) fun g => ((hf.comp (continuous_const_smul g)).measurable.ennreal_ofReal).aemeasurable,
      ← lintegral_const_mul _ hh.measurable.ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    by_cases hz : ∃ g : W, g • z ∈ dset D j
    · obtain ⟨g, hg⟩ := hz
      have hg2 : (σ * g) • z ∈ dset D j := by rw [mul_smul]; exact w.stab _ hg
      have hne : g ≠ σ * g := fun e => w.ne (by have := congrArg (· * g⁻¹) e; simpa using this.symm)
      rw [tsum_eq_sum (s := {g, σ * g}) fun g' hg' => ?_, Finset.sum_pair hne, ← h1 z g hg, ← h1 z _ hg2, two_mul]
      rw [hs, ENNReal.ofReal_zero]
      intro h3
      rcases two_copies w hg h3 with e | e <;> simp [e] at hg'
    · rw [h2 z hz, ENNReal.ofReal_zero, mul_zero]
      refine ENNReal.tsum_eq_zero.2 fun g => ?_
      rw [hs _ fun h => hz ⟨g, h⟩, ENNReal.ofReal_zero]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f0) hf.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hh.aestronglyMeasurable, key, ENNReal.toReal_mul]
  simp

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.xt_int
#print axioms RH.GravityLaw.OnTheWall.lapH_xt
