import Vendor.Whole.Jan01.OnTheWall.Moved

/-!
# Observables near a wall, and the field of the motion

Fourth file on universes that lie on a wall. `rt ψ` is a function of one point that is `ψ` near the wall and that no relabelling changes; `ψ` is even under the reflection.

* `inv_rt`: as a function of the point `j` of a configuration it is an `Inv`, with bounds that do not depend on the number of points.
* `exists_cut`: even cut-offs. `lg = η log|z − c|`, `rat = η |z − c|²/y²`.
* **`field_eq`**: the derivative along the motion is `rat` times the product with the gradient of `lg`. On the wall `rat = 1`: there the field of the motion is the gradient of an observable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff Manifold

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

open Classical in
/-- **The observable of one point** that is `ψ` near the wall. -/
def rt (D : Set ℍ) (ψ : ℂ → ℝ) (ζ : ℍ) : ℝ := if h : ∃ g : W, g • ζ ∈ D then ψ (Classical.choose h • ζ : ℍ) else 0

section one
variable (w : Wl c σ D) {ψ : ℂ → ℝ} {K : Set ℍ} (hψ : SiteW σ D ψ K)

theorem rt_not {ζ : ℍ} (h : ¬∃ g : W, g • ζ ∈ D) : rt D ψ ζ = 0 := by rw [rt, dif_neg h]

include w hψ

theorem rt_of {g : W} {ζ : ℍ} (hg : g • ζ ∈ D) : rt D ψ ζ = ψ (g • ζ : ℍ) := by
  have he : ∃ g : W, g • ζ ∈ D := ⟨g, hg⟩
  rw [rt, dif_pos he]
  rcases two_copies (N := 0) (j := 0) (z := fun _ => ζ) w hg (Classical.choose_spec he) with e | e
  · rw [e]
  · rw [e, mul_smul, hψ.even]

theorem rt_inv (g : W) (ζ : ℍ) : rt D ψ (g • ζ) = rt D ψ ζ := by
  by_cases h : ∃ a : W, a • ζ ∈ D
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • ζ ∈ D := by rwa [mul_smul, inv_smul_smul]
    rw [rt_of w hψ ha, rt_of w hψ h1, mul_smul, inv_smul_smul]
  · rw [rt_not h, rt_not]
    rintro ⟨a, ha⟩
    exact h ⟨a * g, by rwa [mul_smul]⟩

theorem xt_rt (j : Fin (N + 1)) : xt D (fun _ => 1) j (fun z => (siteU ψ j z : ℂ)) = fun z => (rt D ψ (z j) : ℂ) := by
  funext z
  by_cases h : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := h
    rw [xt_of w sg_one (fun z _ => by simp only [siteU]; rw [show (σ • z) j = σ • z j from rfl, hψ.even]; simp) hg, rt_of w hψ hg]
    simp [siteU]
  · rw [xt_not h, rt_not (D := D) (ψ := ψ) (ζ := z j) (fun ⟨g, hg⟩ => h ⟨g, hg⟩), Complex.ofReal_zero]

theorem ev_site (j : Fin (N + 1)) : Ev σ D (fun _ => 1) j (fun z => (siteU ψ j z : ℂ)) := fun z _ => by
  simp only [siteU]; rw [show (σ • z) j = σ • z j from rfl, hψ.even]; simp

theorem off_site (j : Fin (N + 1)) (z : Cf N) (hz : z j ∉ K) : (siteU ψ j z : ℂ) = 0 := by rw [siteU, hψ.off _ hz, Complex.ofReal_zero]

omit w in
theorem SiteW.bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, |ψ z| ≤ B := by
  obtain ⟨B, hB⟩ := hψ.cpt.exists_bound_of_continuousOn (f := fun z : ℍ => ψ z) (hψ.smooth.continuous.comp UpperHalfPlane.continuous_coe).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hB z hz).trans (le_max_left _ _)
  · rw [hψ.off z hz, abs_zero]; exact le_max_right _ _

omit w hψ in
/-- Bounds of a smooth function that vanishes off a compact set of the half plane, with its first two derivatives. -/
theorem dS_bound {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℍ} (hK : IsCompact K) (h0 : ∀ z : ℍ, z ∉ K → f z = 0) (v : ℂ) : (∀ z : ℍ, z ∉ K → dS f v z = 0) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, |dS f v z| ≤ B := by
  have off : ∀ z : ℍ, z ∉ K → dS f v z = 0 := fun z hz => by
    have h : f =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
      have h1 : (UpperHalfPlane.coe '' Kᶜ) ∈ 𝓝 (z : ℂ) := (isOpenEmbedding_coe.isOpenMap _ hK.isClosed.isOpen_compl).mem_nhds ⟨z, hz, rfl⟩
      filter_upwards [h1] with _ ⟨w, hw, e⟩
      rw [← e]; exact h0 w hw
    rw [dS, h.fderiv_eq]; simp
  refine ⟨off, ?_⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℍ => dS f v z) ((dS_smooth hf v).continuous.comp UpperHalfPlane.continuous_coe).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hB z hz).trans (le_max_left _ _)
  · rw [off z hz, abs_zero]; exact le_max_right _ _

theorem continuous_rt : Continuous (rt D ψ) := by
  have h := continuous_xt (N := 0) (j := 0) w sg_one (ev_site w hψ 0) hψ.cpt hψ.sub (off_site w hψ 0) (c2_site hψ.smooth 0).c1.continuous
  rw [xt_rt w hψ] at h
  exact (Complex.continuous_re.comp (h.comp (continuous_pi fun _ => continuous_id : Continuous fun ζ : ℍ => fun _ : Fin (0 + 1) => ζ))).congr fun ζ => Complex.ofReal_re _

theorem rt_bd {B : ℝ} (hB : 0 ≤ B) (h : ∀ z : ℍ, |ψ z| ≤ B) (ζ : ℍ) : |rt D ψ ζ| ≤ B := by
  by_cases h1 : ∃ g : W, g • ζ ∈ D
  · obtain ⟨g, hg⟩ := h1; rw [rt_of w hψ hg]; exact h _
  · rw [rt_not h1, abs_zero]; exact hB

/-- **One bound for every point and every number of points.** -/
theorem inv_rt : ∃ B B' : ℝ, 0 ≤ B ∧ 0 ≤ B' ∧ ∀ (N : ℕ) (j : Fin (N + 1)), ∃ h : Inv (fun z : Cf N => rt D ψ (z j)) B, ∀ i z, ‖h.lp i z‖ ≤ B' := by
  obtain ⟨b0, p0, h0⟩ := hψ.bound
  obtain ⟨o1, b1, p1, h1⟩ := dS_bound hψ.smooth hψ.cpt hψ.off 1
  obtain ⟨o2, b2, p2, h2⟩ := dS_bound hψ.smooth hψ.cpt hψ.off Complex.I
  obtain ⟨-, b3, p3, h3⟩ := dS_bound (dS_smooth hψ.smooth 1) hψ.cpt o1 1
  obtain ⟨-, b4, p4, h4⟩ := dS_bound (dS_smooth hψ.smooth Complex.I) hψ.cpt o2 Complex.I
  refine ⟨b0 + b1 + b2, b3 + b4 + b2, by positivity, by positivity, fun N j => ?_⟩
  have hE := ev_site (N := N) w hψ j
  have hO := off_site (N := N) w hψ j
  have cU := c2_site (N := N) hψ.smooth j
  have e := xt_rt (N := N) w hψ j
  have c2 := c2_xt w sg_one hE hψ.cpt hψ.sub hO cU
  have hg := gden_xt w sg_one hE hψ.cpt hψ.sub hO cU
  have hl := lapH_xt w sg_one hE hψ.cpt hψ.sub hO cU
  rw [e] at c2 hg hl
  have gb : ∀ i z, gden i (fun z => (rt D ψ (z j) : ℂ)) z ≤ (b0 + b1 + b2) ^ 2 := fun i z => by
    rcases xt_cases (j := j) hψ.sub z with ⟨g, h⟩ | h
    · rw [(hg i z).1 g h, gden, DD_site hψ.smooth, DD_site hψ.smooth]
      by_cases hi : i = j
      · rw [if_pos hi, if_pos hi, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have a := pow_le_pow_left₀ (abs_nonneg _) (h1 ((g • z) j)) 2
        have b := pow_le_pow_left₀ (abs_nonneg _) (h2 ((g • z) j)) 2
        nlinarith [mul_nonneg p0 p1, mul_nonneg p0 p2, mul_nonneg p1 p2, sq_nonneg b0]
      · rw [if_neg hi, if_neg hi, norm_zero, zero_pow two_ne_zero, add_zero]; positivity
    · rw [(hg i z).2 h]; positivity
  refine ⟨⟨c2, fun g z => rt_inv w hψ g (z j), fun z => (rt_bd w hψ p0 h0 _).trans (by linarith), fun i b z => ?_⟩, fun i z => ?_⟩
  · refine le_of_sq_le_sq (le_trans ?_ (gb i z)) (by positivity)
    rw [gden]
    cases b
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  · show ‖lapH i (fun z => (rt D ψ (z j) : ℂ)) z‖ ≤ _
    rcases xt_cases (j := j) hψ.sub z with ⟨g, h⟩ | h
    · rw [(hl i z).1 g h, norm_mul, lapH_site hψ.smooth]
      simp only [Complex.ofReal_one, norm_one, one_mul]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h3 _) (h4 _))) (h2 _))
      · rw [norm_zero]; positivity
    · rw [(hl i z).2 h, norm_zero]; positivity

end one

/-! ## Cut-offs -/

/-- An even cut-off that is `1` near `K₀`. -/
structure CutW (σ : W) (D : Set ℍ) (χ : ℂ → ℝ) (K : Set ℍ) (U : Set ℂ) : Prop where
  site : SiteW σ D χ K
  nonneg : ∀ z, 0 ≤ χ z
  le_one : ∀ z, χ z ≤ 1
  op : IsOpen U
  one : ∀ z ∈ U, χ z = 1
  supp : tsupport χ ⊆ UpperHalfPlane.coe '' K

theorem exists_cut (w : Wl c σ D) {K₀ : Set ℍ} (hK : IsCompact K₀) (hKD : K₀ ⊆ D) : ∃ χ K U, CutW σ D χ K U ∧ UpperHalfPlane.coe '' K₀ ⊆ U := by
  obtain ⟨K₁, h1⟩ : ∃ K₁ : Set ℂ, K₁ = UpperHalfPlane.coe '' (K₀ ∪ (fun z => σ • z) '' K₀) := ⟨_, rfl⟩
  have c1 : IsCompact K₁ := by rw [h1]; exact (hK.union (hK.image (continuous_const_smul σ))).image UpperHalfPlane.continuous_coe
  have oD : IsOpen (UpperHalfPlane.coe '' D) := isOpenEmbedding_coe.isOpenMap _ w.op
  have s1 : K₁ ⊆ UpperHalfPlane.coe '' D := by
    rw [h1]; refine image_mono (union_subset hKD ?_)
    rintro _ ⟨z, hz, rfl⟩; exact w.stab z (hKD hz)
  obtain ⟨K', hK', h2, h3⟩ := exists_compact_between c1 oD s1
  obtain ⟨K'', hK'', h4, h5⟩ := exists_compact_between hK' oD h3
  obtain ⟨f, hf1, hr, hz, ho⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ) (s := (interior K'')ᶜ) (t := K') isOpen_interior.isClosed_compl hK'.isClosed (disjoint_compl_left_iff_subset.2 h4)
  have hf : ContDiff ℝ ∞ f := hf1.contDiff
  have f01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => hr ⟨z, rfl⟩
  -- the reflection in the plane
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun z : ℂ => 2 * (c : ℂ) - conj z := ⟨_, rfl⟩
  have sR : ContDiff ℝ ∞ R := by rw [hR]; exact contDiff_const.sub Complex.conjCLE.contDiff
  have RR : ∀ z, R (R z) = z := fun z => by rw [hR]; exact Complex.ext (by simp) (by simp)
  have Rσ : ∀ z : ℍ, ((σ • z : ℍ) : ℂ) = R z := fun z => by rw [hR]; exact w.refl z
  obtain ⟨K, hKd⟩ : ∃ K : Set ℍ, K = UpperHalfPlane.coe ⁻¹' K'' := ⟨_, rfl⟩
  have eK : UpperHalfPlane.coe '' K = K'' := by
    rw [hKd, image_preimage_eq_inter_range, inter_eq_left]
    intro z hz; obtain ⟨v, -, e⟩ := h5 hz; exact ⟨v, e⟩
  have off : ∀ z : ℂ, z ∉ K'' → f z = 0 := fun z hz' => (hz z).1 fun h => hz' (interior_subset h)
  have KD : K ⊆ D := fun z hz => by
    have : (z : ℂ) ∈ UpperHalfPlane.coe '' K := ⟨z, hz, rfl⟩
    rw [eK] at this
    obtain ⟨v, hv, e⟩ := h5 this
    rwa [UpperHalfPlane.ext e] at hv
  refine ⟨fun z => f z * f (R z), K, interior K' ∩ R ⁻¹' interior K', ⟨⟨hf.mul (hf.comp sR), ?_, KD, fun z hz => ?_, fun z => ?_⟩, fun z => mul_nonneg (f01 _).1 (f01 _).1, fun z => mul_le_one₀ (f01 _).2 (f01 _).1 (f01 _).2,
    isOpen_interior.inter (isOpen_interior.preimage sR.continuous), fun z hz => ?_, ?_⟩, ?_⟩
  · rw [isEmbedding_coe.isInducing.isCompact_iff, eK]; exact hK''
  · show f z * f (R z) = 0
    rw [off z fun h => hz (by rw [hKd]; exact h), zero_mul]
  · show f _ * f _ = f _ * f _
    rw [Rσ, RR, mul_comm]
  · show f z * f (R z) = 1
    rw [(ho z).1 (interior_subset hz.1), (ho _).1 (interior_subset hz.2), one_mul]
  · rw [eK]
    refine closure_minimal (fun z hz => ?_) hK''.isClosed
    by_contra h; exact hz (by show f z * f (R z) = 0; rw [off z h, zero_mul])
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨h2 (by rw [h1]; exact ⟨z, Or.inl hz, rfl⟩), ?_⟩
    show R z ∈ interior K'
    rw [← Rσ]; exact h2 (by rw [h1]; exact ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩)

/-- A smooth function of the half plane times a cut-off is a site function. -/
theorem CutW.mul {η : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (h : CutW σ D η K U) {p : ℂ → ℝ} (hp : ∀ z : ℍ, ContDiffAt ℝ ∞ p z) (he : ∀ z : ℍ, p ((σ • z : ℍ) : ℂ) = p z) : SiteW σ D (fun z => η z * p z) K := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h.site.cpt, h.site.sub, fun z hz => by rw [h.site.off z hz, zero_mul], fun z => by rw [h.site.even, he]⟩
  by_cases hz : z ∈ tsupport η
  · obtain ⟨v, -, rfl⟩ := h.supp hz
    exact h.site.smooth.contDiffAt.mul (hp v)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- The square of the distance from `c`. -/
def nc (c : ℝ) (z : ℂ) : ℝ := (z.re - c) ^ 2 + z.im ^ 2

theorem nc_pos (c : ℝ) (z : ℍ) : 0 < nc c z := by have := z.im_pos; have h : (z : ℂ).im = z.im := rfl; rw [nc, h]; positivity

theorem nc_smooth (c : ℝ) : ContDiff ℝ ∞ (nc c) := ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- `log |z − c|`. -/
def lgp (c : ℝ) (z : ℂ) : ℝ := 1 / 2 * Real.log (nc c z)

/-- `|z − c|²/y²`. -/
def rtp (c : ℝ) (z : ℂ) : ℝ := nc c z / z.im ^ 2

theorem nc_ev (w : Wl c σ D) (z : ℍ) : nc c ((σ • z : ℍ) : ℂ) = nc c z ∧ ((σ • z : ℍ) : ℂ).im = (z : ℂ).im := by
  rw [w.refl, nc, nc]
  constructor
  · simp; ring
  · simp

/-- `η log|z − c|` and `η |z − c|²/y²` are site functions. -/
theorem site_lg (w : Wl c σ D) {η : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (h : CutW σ D η K U) : SiteW σ D (fun z => η z * lgp c z) K :=
  h.mul (fun z => contDiffAt_const.mul ((nc_smooth c).contDiffAt.log (nc_pos c z).ne')) fun z => by rw [lgp, lgp, (nc_ev w z).1]

theorem site_rt (w : Wl c σ D) {η : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (h : CutW σ D η K U) : SiteW σ D (fun z => η z * rtp c z) K :=
  h.mul (fun z => (nc_smooth c).contDiffAt.div (Complex.imCLM.contDiff.contDiffAt.pow 2) (pow_ne_zero 2 z.im_pos.ne')) fun z => by rw [rtp, rtp, (nc_ev w z).1, (nc_ev w z).2]

/-- The gradient of `log|z − c|` times `|z − c|²/y²` is the field of the motion. -/
theorem grad_lg {η : ℂ → ℝ} {K : Set ℍ} {U : Set ℂ} (h : CutW σ D η K U) {z : ℍ} (hz : (z : ℂ) ∈ U) :
    (η z * rtp c z) * dS (fun z => η z * lgp c z) 1 z = ((z : ℂ) - c).re / (z : ℂ).im ∧ (η z * rtp c z) * dS (fun z => η z * lgp c z) Complex.I z = ((z : ℂ) - c).im / (z : ℂ).im := by
  have hy : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  have hn := (nc_pos c z).ne'
  have e : (fun z => η z * lgp c z) =ᶠ[𝓝 (z : ℂ)] lgp c := by
    filter_upwards [h.op.mem_nhds hz] with v hv; rw [h.one v hv, one_mul]
  have d1 : HasFDerivAt (nc c) ((2 * ((z : ℂ).re - c)) • Complex.reCLM + (2 * (z : ℂ).im) • Complex.imCLM) (z : ℂ) := by
    have a := ((Complex.reCLM.hasFDerivAt (x := (z : ℂ))).sub_const c).pow 2
    have b := (Complex.imCLM.hasFDerivAt (x := (z : ℂ))).pow 2
    refine (a.add b).congr_fderiv ?_
    ext v <;> simp
  have d2 := (d1.log hn).const_mul (1 / 2 : ℝ)
  have d3 : fderiv ℝ (fun z => η z * lgp c z) (z : ℂ) = _ := e.fderiv_eq.trans d2.fderiv
  rw [dS, dS, d3, h.one _ hz, one_mul, rtp]
  constructor
  · simp; field_simp
  · simp; field_simp

/-! ## The field of the motion -/

section field

variable (w : Wl c σ D) {χ η : ℂ → ℝ} {K K₂ : Set ℍ} {U₂ : Set ℂ} (hχ : SiteW σ D χ K) (hη : CutW σ D η K₂ U₂) (hKU : UpperHalfPlane.coe '' K ⊆ U₂) (j : Fin (N + 1)) {B : ℝ} (hf : Inv (fun z : Cf N => rt D (fun z => η z * lgp c z) (z j)) B)

/-- The components of the field of the motion. -/
def fc (c : ℝ) (η : ℂ → ℝ) (j : Fin (N + 1)) (cr : Continuous (rt D fun z => η z * rtp c z)) (hf : Inv (fun z : Cf N => rt D (fun z => η z * lgp c z) (z j)) B) (b : Bool) : C(Cf N, ℂ) :=
  ⟨fun z => (rt D (fun z => η z * rtp c z) (z j) : ℂ) * hf.gr j b z, (Complex.continuous_ofReal.comp (cr.comp (continuous_apply j))).mul (hf.gr j b).continuous⟩

include w hχ hη hKU

/-- **The derivative along the motion is the product with the components of the field.** -/
theorem field_eq (cr : Continuous (rt D fun z => η z * rtp c z)) (F : CoreU (N + 1)) (z : Cf N) :
    xt D chi j (kV c χ j F.1) z = ∑ b, fc c η j cr hf b z * DD (dir b) j (xt D chi j (VF χ j F.1)) z := by
  have hV := c2_VW w hχ j F
  have eV : Ev σ D chi j (VF χ j F.1) := fun z _ => VW_ev w hχ j F z
  have e1 : ∑ b, fc c η j cr hf b z * DD (dir b) j (xt D chi j (VF χ j F.1)) z = (rt D (fun z => η z * rtp c z) (z j) : ℂ) * pol j (fun z : Cf N => (rt D (fun z => η z * lgp c z) (z j) : ℂ)) (xt D chi j (VF χ j F.1)) z := by
    rw [pol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * hf.gr j b z * _ = _
    rw [show conj (DD (dir b) j (fun z : Cf N => (rt D (fun z => η z * lgp c z) (z j) : ℂ)) z) = hf.gr j b z from hf.gr_real j b z]; ring
  rw [e1]
  have sl := site_lg w hη
  have se := site_rt w hη
  by_cases hg : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := hg
    obtain ⟨v, hv⟩ : ∃ v, v = g • z := ⟨_, rfl⟩
    rw [xt_of w sg_chi (fun z _ => kV_ev w hχ j F z) hg]
    have n1 := xt_near w sg_one (ev_site w sl j) hg
    rw [xt_rt w sl] at n1
    have n2 := xt_near w sg_chi eV hg
    have e2 : pol j (fun z : Cf N => (rt D (fun z => η z * lgp c z) (z j) : ℂ)) (xt D chi j (VF χ j F.1)) z = pol j (fun z : Cf N => (siteU (fun z => η z * lgp c z) j z : ℂ)) (fun v => (chi g : ℂ) * VF χ j F.1 v) v := by
      rw [hv, ← pol_smul j (c2_site sl.smooth j) (hV.const_mul _) g z, pol, pol]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [DD_congr n1, DD_congr n2]; simp
    have hgj : g • z j ∈ D := hg
    have hvj : v j = g • z j := by rw [hv]; rfl
    rw [e2, rt_of w se hgj, ← hvj, ← hv, pol]
    simp only [DD_smul _ hV.c1, DD_site sl.smooth, if_true, Complex.conj_ofReal]
    by_cases hK : v j ∈ K
    · obtain ⟨g1, g2⟩ := grad_lg (c := c) hη (hKU ⟨_, hK, rfl⟩)
      have hy : ((v j : ℍ) : ℂ).im ≠ 0 := (v j).im_pos.ne'
      have k1 : kV c χ j F.1 v = ((((v j : ℂ) - c).re / (v j : ℂ).im : ℝ) : ℂ) * DD 1 j (VF χ j F.1) v + ((((v j : ℂ) - c).im / (v j : ℂ).im : ℝ) : ℂ) * DD Complex.I j (VF χ j F.1) v := by
        have s1 : (Pi.single j ((v j : ℂ) - c) : Fin (N + 1) → ℂ) = ((v j : ℂ) - c).re • (Pi.single j (1 : ℂ) : Fin (N + 1) → ℂ) + ((v j : ℂ) - c).im • (Pi.single j Complex.I : Fin (N + 1) → ℂ) := by
          rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
          congr 1
          exact Complex.ext (by simp) (by simp)
        have hy' : ((v j).im : ℂ) ≠ 0 := by exact_mod_cast (v j).im_pos.ne'
        rw [kV, kf, s1, map_add, map_smul, map_smul, DD, DD, Complex.real_smul, Complex.real_smul, show ((v j : ℍ) : ℂ).im = (v j).im from rfl]
        push_cast
        field_simp
      rw [k1, ← g1, ← g2, Fintype.sum_bool]
      simp only [dir, if_true, Bool.false_eq_true, if_false]
      push_cast; ring
    · have z0 : VF χ j F.1 =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [(hχ.cpt.isClosed.isOpen_compl.preimage (continuous_apply j)).mem_nhds (show v ∈ (fun p : Cf N => p j) ⁻¹' Kᶜ from hK)] with x hx using VW_off w hχ j F x hx
      have k0 : kV c χ j F.1 v = 0 := by
        rw [kV, kf, (exN_eventually (H := fun _ => 0) z0).fderiv_eq]
        have : exN (fun _ : Cf N => (0 : ℂ)) = fun _ => 0 := rfl
        rw [this]; simp
      simp [k0, DD_congr z0, DD_const]
  · rw [xt_not hg, rt_not (D := D) (ψ := fun z => η z * rtp c z) (ζ := z j) fun ⟨g, h⟩ => hg ⟨g, h⟩, Complex.ofReal_zero, zero_mul]

end field

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.inv_rt
#print axioms RH.GravityLaw.OnTheWall.exists_cut
#print axioms RH.GravityLaw.OnTheWall.field_eq
