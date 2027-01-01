import Vendor.Whole.Jan01.CuspBridge.Twist
import Vendor.Whole.Jan01.CuspBridge.TwistCont
import Vendor.Whole.Jan01.CuspBridge.CuspTransfer

/-!
# The cusp bridge, part B4: OpenAI's global representation built from a gln cuspidal representation

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For every number field `F`, `C : Completions F`, gln `π : CuspidalRep F` and `A : Atlas C π.n` with `A.Sound`, with no
hypothesis:
* **The vectors in `L²`.** The twisted, descended vectors `ff π A hA φ hφ : A.Space → ℂ` (`Twist.lean`, with the twist
  `tw π A hA` of `twist_invariant`) are continuous (`continuous_ff`), bounded (`norm_ff_le`), hence in
  `Lp ℂ 2 A.space` (`memLp_ff`, from `Sound.finite` and `Sound.quotientBorel`): `gen π A hA φ hφ`.
* **The space.** `space π A hA`: the closure in `Lp ℂ 2 A.space` of the span of the `gen`.
* **The action.** `rho0 g w = (‖g‖^(i t))⁻¹ • (w ∘ (g⁻¹ • ·))` on `Lp ℂ 2 A.space` (`Sound.invariant`); it is a homomorphism
  (`rho0_one`, `rho0_mul`), isometric (`norm_rho0`), sends `gen φ` to `gen (φ(· glEquiv g))` (`rho0_gen`), hence preserves the
  space (`rho0_mem`); its orbits are continuous (`continuous_rho0_gen` by dominated convergence against the finite measure
  `A.space`, then `continuous_rho0_of_mem` on the closure by approximation and isometry).
* `globalRep π A hA : Global C π.n`, OpenAI's Hilbert representation.
* **The `Cusp` fields.** `globalRep_unitary`; the first clause of `spectral` with `T` the inclusion and the twist `tw`
  (`spectral_equivariant`); `A.Cuspidal` for every vector of the span (`cuspidal_span`, from `cuspidal_of_isCuspForm` in
  `CuspTransfer.lean` and `Sound.regular`).
* `cusp_of_irred`: `A.Cusp (globalRep π A hA)` from two inputs, irreducibility of `globalRep` and cuspidality of the vectors
  of the closure.

Not proved here: irreducibility (waits on Gelfand–Piatetski-Shapiro), and cuspidality on the closure of the span. The second
needs `∫ w(project (u g)) dP(u)` to depend continuously on `w ∈ L²(A.space)` for `A.haar`-almost every `g`, which needs
`A.space` tied to `A.haar` (M1 in the plan): `Atlas.Sound` alone does not give it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {C : Completions F}

/-! ## 0. Generalities -/

/-- Dominated convergence in `L²`, for uniformly bounded representatives converging pointwise. -/
lemma tendsto_Lp_of_bounded {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (u : ι → Lp ℂ 2 μ) (u₀ : Lp ℂ 2 μ)
    (Fu : ι → X → ℂ) (F₀ : X → ℂ) (hu : ∀ i, u i =ᵐ[μ] Fu i) (hu₀ : u₀ =ᵐ[μ] F₀)
    (hmeas : ∀ i, AEStronglyMeasurable (Fu i) μ) (hmeas₀ : AEStronglyMeasurable F₀ μ)
    (B : ℝ) (hb : ∀ i x, ‖Fu i x‖ ≤ B) (hb₀ : ∀ x, ‖F₀ x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun i => Fu i x) l (𝓝 (F₀ x))) : Tendsto u l (𝓝 u₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ i, ‖u i - u₀‖ ^ 2 = RCLike.re (∫ x, ⟪Fu i x - F₀ x, Fu i x - F₀ x⟫_ℂ ∂μ) := by
    intro i
    rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u i) u₀, hu i, hu₀] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hint : Tendsto (fun i => ∫ x, ⟪Fu i x - F₀ x, Fu i x - F₀ x⟫_ℂ ∂μ) l (𝓝 (∫ _ : X, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * B) * (2 * B))
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · exact ((hmeas i).sub hmeas₀).inner ((hmeas i).sub hmeas₀)
    · have h : ‖Fu i x - F₀ x‖ ≤ 2 * B := by
        calc ‖Fu i x - F₀ x‖ ≤ ‖Fu i x‖ + ‖F₀ x‖ := norm_sub_le _ _
          _ ≤ 2 * B := by linarith [hb i x, hb₀ x]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul h h (norm_nonneg _) (by linarith [norm_nonneg (F₀ x), hb₀ x]))
    · have h0 : Tendsto (fun i => Fu i x - F₀ x) l (𝓝 0) := by
        simpa using (hlim x).sub (tendsto_const_nhds (x := F₀ x))
      convert h0.inner h0 using 2
      simp
  rw [integral_zero] at hint
  have hsq' : Tendsto (fun i => ‖u i - u₀‖ ^ 2) l (𝓝 0) := by
    have h3 := (Complex.continuous_re.tendsto _).comp hint
    rw [Complex.zero_re] at h3
    refine h3.congr fun i => ?_
    rw [hsq]
    rfl
  have := hsq'.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

lemma norm_cpow_I_mul {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖(a : ℂ) ^ (Complex.I * t)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

lemma cpow_I_mul_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : (a : ℂ) ^ (Complex.I * t) ≠ 0 := by
  intro h; have := norm_cpow_I_mul ha t; rw [h, norm_zero] at this; exact zero_ne_one this

lemma continuous_MGL_inv {n : ℕ} : Continuous fun g : MGL n (Adeles C) => g⁻¹ :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv, by simpa using Units.continuous_val⟩

/-! ## 1. The vectors -/

section Vectors

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)
include hA

/-- OpenAI's twist exponent for `π`. -/
def tw : ℝ := (twist_invariant π A hA).choose

lemma tw_spec : ∀ φ ∈ π.vectors, ∀ h ∈ A.center, ∀ g, twist A (tw π A hA) φ (h * g) = twist A (tw π A hA) φ g :=
  (twist_invariant π A hA).choose_spec

/-- The twisted vector `φ`, descended to OpenAI's quotient. -/
def ff (φ : G F π.n → ℂ) (hφ : φ ∈ π.vectors) : A.Space → ℂ :=
  descend A (twist A (tw π A hA) φ) (tw_spec π A hA φ hφ)

variable {π A hA}

lemma ff_project {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (g : MGL π.n (Adeles C)) :
    ff π A hA φ hφ (A.project g) = twist A (tw π A hA) φ g :=
  descend_project A _ _ g

lemma continuous_twist {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (t : ℝ) : Continuous (twist A t φ) := by
  refine Continuous.mul ?_ ((isCuspForm_of_mem π hφ).cont.comp (glEquiv C π.n).continuous)
  exact (Complex.continuous_ofReal.comp (continuous_norm A hA)).cpow continuous_const
    fun g => Complex.ofReal_mem_slitPlane.2 (anorm_pos A hA g)

lemma continuous_ff {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : Continuous (ff π A hA φ hφ) :=
  Continuous.quotient_lift ((continuous_twist (hA := hA) hφ _).comp continuous_MGL_inv) _

lemma norm_twist_le {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B) (t : ℝ)
    (g : MGL π.n (Adeles C)) : ‖twist A t φ g‖ ≤ B := by
  rw [twist, norm_mul, norm_cpow_I_mul (anorm_pos A hA g), one_mul]
  exact hB _

lemma norm_ff_le {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) {B : ℝ} (hB : ∀ g, ‖φ g‖ ≤ B) (x : A.Space) :
    ‖ff π A hA φ hφ x‖ ≤ B := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    have hk : (k : A.Space) = A.project k⁻¹ := by rw [Atlas.project, inv_inv]
    rw [hk, ff_project]
    exact norm_twist_le (hA := hA) hφ hB _ _

lemma measurable_of_continuous {f : A.Space → ℂ} (hf : Continuous f) : Measurable f := by
  haveI := hA.quotientBorel
  exact hf.measurable

lemma memLp_ff {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : MemLp (ff π A hA φ hφ) 2 A.space := by
  haveI := hA.finite
  obtain ⟨B, hB⟩ := (isCuspForm_of_mem π hφ).bdd
  exact MemLp.of_bound (measurable_of_continuous (hA := hA) (continuous_ff hφ)).aestronglyMeasurable B
    (ae_of_all _ (norm_ff_le hφ hB))

variable (π A hA)

/-- The vector `φ` in `L²(A.space)`. -/
def gen (φ : G F π.n → ℂ) (hφ : φ ∈ π.vectors) : Lp ℂ 2 A.space := (memLp_ff (hA := hA) hφ).toLp _

/-- The span of the vectors. -/
def spanV : Submodule ℂ (Lp ℂ 2 A.space) :=
  Submodule.span ℂ (Set.range fun p : {φ // φ ∈ π.vectors} => gen π A hA p.1 p.2)

/-- **The space of OpenAI's representation: the closure of the span.** -/
def space : Submodule ℂ (Lp ℂ 2 A.space) := (spanV π A hA).topologicalClosure

lemma gen_mem_span {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : gen π A hA φ hφ ∈ spanV π A hA :=
  Submodule.subset_span ⟨⟨φ, hφ⟩, rfl⟩

lemma span_le_space : spanV π A hA ≤ space π A hA := Submodule.le_topologicalClosure _

end Vectors

/-! ## 2. The action -/

section Action

variable {n : ℕ} (A : Atlas C n) (hA : A.Sound) (t : ℝ)
include hA

/-- Left translation by `g⁻¹` on `L²(A.space)`. -/
def transl (g : MGL n (Adeles C)) : Lp ℂ 2 A.space →ₗᵢ[ℂ] Lp ℂ 2 A.space :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : A.Space => g⁻¹ • x) (hA.invariant g⁻¹)

/-- **The action**, `w ↦ (‖g‖^(i t))⁻¹ • w(g⁻¹ • ·)`. -/
def rho0 (g : MGL n (Adeles C)) : Lp ℂ 2 A.space →L[ℂ] Lp ℂ 2 A.space :=
  ((A.norm g : ℂ) ^ (Complex.I * t))⁻¹ • (transl A hA g).toContinuousLinearMap

lemma coeFn_transl (g : MGL n (Adeles C)) (w : Lp ℂ 2 A.space) :
    transl A hA g w =ᵐ[A.space] fun x => w (g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving w (hA.invariant g⁻¹)

lemma coeFn_rho0 (g : MGL n (Adeles C)) (w : Lp ℂ 2 A.space) :
    rho0 A hA t g w =ᵐ[A.space] fun x => ((A.norm g : ℂ) ^ (Complex.I * t))⁻¹ * w (g⁻¹ • x) := by
  have h : rho0 A hA t g w = ((A.norm g : ℂ) ^ (Complex.I * t))⁻¹ • transl A hA g w := rfl
  rw [h]
  filter_upwards [Lp.coeFn_smul (((A.norm g : ℂ) ^ (Complex.I * t))⁻¹) (transl A hA g w),
    coeFn_transl A hA g w] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

lemma norm_rho0 (g : MGL n (Adeles C)) (w : Lp ℂ 2 A.space) : ‖rho0 A hA t g w‖ = ‖w‖ := by
  change ‖((A.norm g : ℂ) ^ (Complex.I * t))⁻¹ • transl A hA g w‖ = ‖w‖
  rw [norm_smul, norm_inv, norm_cpow_I_mul (anorm_pos A hA g), inv_one, one_mul, LinearIsometry.norm_map]

lemma rho0_one : rho0 A hA t 1 = 1 := by
  ext1 w
  refine Lp.ext ?_
  filter_upwards [coeFn_rho0 A hA t 1 w] with x h
  rw [h, anorm_one A hA, Complex.ofReal_one, Complex.one_cpow, inv_one, one_mul, inv_one, one_smul]
  rfl

lemma rho0_mul (g h : MGL n (Adeles C)) : rho0 A hA t (g * h) = rho0 A hA t g * rho0 A hA t h := by
  ext1 w
  refine Lp.ext ?_
  have hq := (hA.invariant g⁻¹).quasiMeasurePreserving
  filter_upwards [coeFn_rho0 A hA t (g * h) w, coeFn_rho0 A hA t g (rho0 A hA t h w),
    hq.ae_eq_comp (coeFn_rho0 A hA t h w)] with x h1 h2 h3
  change _ = (rho0 A hA t g (rho0 A hA t h w)) x
  rw [h1, h2]
  have h3' : (rho0 A hA t h w) (g⁻¹ • x) = ((A.norm h : ℂ) ^ (Complex.I * t))⁻¹ * w (h⁻¹ • g⁻¹ • x) := h3
  rw [h3', anorm_mul A hA, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (anorm_pos A hA g).le (anorm_pos A hA h).le, mul_inv, mul_inv_rev, mul_smul]
  ring

end Action

section Rep

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)
include hA

lemma ff_translate {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (g : MGL π.n (Adeles C)) (x : A.Space) :
    (A.norm g : ℂ) ^ (Complex.I * tw π A hA) * ff π A hA (fun k => φ (k * glEquiv C π.n g)) (translate_mem π hφ _) x =
      ff π A hA φ hφ (g⁻¹ • x) := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    have hk : (k : A.Space) = A.project k⁻¹ := by rw [Atlas.project, inv_inv]
    rw [hk, smul_project, ff_project, ff_project, twist_translate A hA]

/-- **The action sends the vector `φ` to its right translate.** -/
theorem rho0_gen {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (g : MGL π.n (Adeles C)) :
    rho0 A hA (tw π A hA) g (gen π A hA φ hφ) =
      gen π A hA (fun k => φ (k * glEquiv C π.n g)) (translate_mem π hφ _) := by
  refine Lp.ext ?_
  have hq := (hA.invariant g⁻¹).quasiMeasurePreserving
  filter_upwards [coeFn_rho0 A hA (tw π A hA) g (gen π A hA φ hφ),
    hq.ae_eq_comp (MemLp.coeFn_toLp (memLp_ff (hA := hA) hφ)),
    MemLp.coeFn_toLp (memLp_ff (hA := hA) (translate_mem π hφ (glEquiv C π.n g)))] with x h1 h2 h3
  rw [h1]
  change _ * (gen π A hA φ hφ) (g⁻¹ • x) = (gen π A hA _ _) x
  have h2' : (gen π A hA φ hφ) (g⁻¹ • x) = ff π A hA φ hφ (g⁻¹ • x) := h2
  have h3' : (gen π A hA (fun k => φ (k * glEquiv C π.n g)) (translate_mem π hφ _)) x =
      ff π A hA (fun k => φ (k * glEquiv C π.n g)) (translate_mem π hφ _) x := h3
  rw [h2', h3', ← ff_translate π A hA hφ g x, ← mul_assoc,
    inv_mul_cancel₀ (cpow_I_mul_ne_zero (anorm_pos A hA g) _), one_mul]

lemma rho0_span_le (g : MGL π.n (Adeles C)) :
    spanV π A hA ≤ (spanV π A hA).comap (rho0 A hA (tw π A hA) g : Lp ℂ 2 A.space →ₗ[ℂ] Lp ℂ 2 A.space) := by
  rw [spanV, Submodule.span_le]
  rintro _ ⟨⟨φ, hφ⟩, rfl⟩
  change rho0 A hA (tw π A hA) g (gen π A hA φ hφ) ∈ spanV π A hA
  rw [rho0_gen]
  exact gen_mem_span π A hA _

/-- **The action preserves the space.** -/
theorem rho0_mem (g : MGL π.n (Adeles C)) {w : Lp ℂ 2 A.space} (hw : w ∈ space π A hA) :
    rho0 A hA (tw π A hA) g w ∈ space π A hA := by
  have hle : space π A hA ≤ (space π A hA).comap (rho0 A hA (tw π A hA) g : Lp ℂ 2 A.space →ₗ[ℂ] Lp ℂ 2 A.space) := by
    refine Submodule.topologicalClosure_minimal _ ((rho0_span_le π A hA g).trans ?_) ?_
    · exact Submodule.comap_mono (span_le_space π A hA)
    · exact (Submodule.isClosed_topologicalClosure _).preimage (rho0 A hA (tw π A hA) g).continuous
  exact hle hw

/-- Orbits of the vectors are continuous: dominated convergence against the finite measure `A.space`. -/
theorem continuous_rho0_gen {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    Continuous fun g => rho0 A hA (tw π A hA) g (gen π A hA φ hφ) := by
  haveI := hA.finite
  haveI := secondCountable_MGL (n := π.n) C
  obtain ⟨B, hB⟩ := (isCuspForm_of_mem π hφ).bdd
  set Fu : MGL π.n (Adeles C) → A.Space → ℂ :=
    fun g x => ((A.norm g : ℂ) ^ (Complex.I * tw π A hA))⁻¹ * ff π A hA φ hφ (g⁻¹ • x) with hFu
  have hgen : ∀ g, rho0 A hA (tw π A hA) g (gen π A hA φ hφ) =ᵐ[A.space] Fu g := by
    intro g
    have hq := (hA.invariant g⁻¹).quasiMeasurePreserving
    filter_upwards [coeFn_rho0 A hA (tw π A hA) g (gen π A hA φ hφ),
      hq.ae_eq_comp (MemLp.coeFn_toLp (memLp_ff (hA := hA) hφ))] with x h1 h2
    rw [h1]
    have h2' : (gen π A hA φ hφ) (g⁻¹ • x) = ff π A hA φ hφ (g⁻¹ • x) := h2
    rw [h2']
  have hcontN : Continuous fun g : MGL π.n (Adeles C) => ((A.norm g : ℂ) ^ (Complex.I * tw π A hA))⁻¹ :=
    ((Complex.continuous_ofReal.comp (continuous_norm A hA)).cpow continuous_const
      fun g => Complex.ofReal_mem_slitPlane.2 (anorm_pos A hA g)).inv₀
      fun g => cpow_I_mul_ne_zero (anorm_pos A hA g) _
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  refine tendsto_Lp_of_bounded _ _ Fu (Fu g₀) hgen (hgen g₀) (fun g => ?_) ?_ B (fun g x => ?_) (fun x => ?_)
    (fun x => ?_)
  · exact (measurable_of_continuous (hA := hA)
      (continuous_const.mul ((continuous_ff hφ).comp (continuous_const_smul _)))).aestronglyMeasurable
  · exact (measurable_of_continuous (hA := hA)
      (continuous_const.mul ((continuous_ff hφ).comp (continuous_const_smul _)))).aestronglyMeasurable
  · rw [hFu]; simp only
    rw [norm_mul, norm_inv, norm_cpow_I_mul (anorm_pos A hA g), inv_one, one_mul]
    exact norm_ff_le hφ hB _
  · rw [hFu]; simp only
    rw [norm_mul, norm_inv, norm_cpow_I_mul (anorm_pos A hA g₀), inv_one, one_mul]
    exact norm_ff_le hφ hB _
  · have hc : Continuous fun g : MGL π.n (Adeles C) => Fu g x :=
      hcontN.mul ((continuous_ff hφ).comp (continuous_MGL_inv.smul continuous_const))
    exact hc.continuousAt

lemma continuous_rho0_span {w : Lp ℂ 2 A.space} (hw : w ∈ spanV π A hA) :
    Continuous fun g => rho0 A hA (tw π A hA) g w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := hx
    exact continuous_rho0_gen π A hA hφ
  | zero => simpa using continuous_const
  | add x y _ _ hx hy => exact (hx.add hy).congr fun g => (map_add _ _ _).symm
  | smul c x _ hx => exact (hx.const_smul c).congr fun g => by rw [Pi.smul_apply, map_smul]

/-- **Orbits are continuous on the whole space**, by approximation from the span and isometry. -/
theorem continuous_rho0_of_mem {w : Lp ℂ 2 A.space} (hw : w ∈ space π A hA) :
    Continuous fun g => rho0 A hA (tw π A hA) g w := by
  have hcl : w ∈ closure (spanV π A hA : Set (Lp ℂ 2 A.space)) := by
    rwa [← Submodule.topologicalClosure_coe]
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hcl (ε / 3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 ((continuous_rho0_span π A hA hw').tendsto g₀) (ε / 3) (by linarith)]
    with g hg
  have hiso : ∀ g, dist (rho0 A hA (tw π A hA) g w) (rho0 A hA (tw π A hA) g w') = dist w w' := fun g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_rho0]
  calc dist (rho0 A hA (tw π A hA) g w) (rho0 A hA (tw π A hA) g₀ w)
      ≤ dist (rho0 A hA (tw π A hA) g w) (rho0 A hA (tw π A hA) g w') +
        dist (rho0 A hA (tw π A hA) g w') (rho0 A hA (tw π A hA) g₀ w') +
        dist (rho0 A hA (tw π A hA) g₀ w') (rho0 A hA (tw π A hA) g₀ w) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [hiso, dist_comm (rho0 A hA (tw π A hA) g₀ w'), hiso]
        gcongr
    _ = ε := by ring

/-- The action restricted to the space. -/
def rhoH (g : MGL π.n (Adeles C)) : space π A hA →L[ℂ] space π A hA :=
  ((rho0 A hA (tw π A hA) g).comp (space π A hA).subtypeL).codRestrict (space π A hA)
    fun v => rho0_mem π A hA g v.2

lemma rhoH_apply (g : MGL π.n (Adeles C)) (v : space π A hA) :
    ((rhoH π A hA g v : space π A hA) : Lp ℂ 2 A.space) = rho0 A hA (tw π A hA) g v := rfl

lemma rhoH_one : rhoH π A hA 1 = 1 :=
  ContinuousLinearMap.ext fun v => Subtype.ext (by
    rw [rhoH_apply, rho0_one, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply])

lemma rhoH_mul (g h : MGL π.n (Adeles C)) : rhoH π A hA (g * h) = rhoH π A hA g * rhoH π A hA h :=
  ContinuousLinearMap.ext fun v => Subtype.ext (by
    rw [rhoH_apply, rho0_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, rhoH_apply,
      rhoH_apply])

/-- **OpenAI's global representation built from the gln cuspidal representation `π`.** -/
def globalRep : Global C π.n where
  V := space π A hA
  complete := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  ρ :=
    { toFun := rhoH π A hA
      map_one' := rhoH_one π A hA
      map_mul' := rhoH_mul π A hA }
  continuous_ρ v := (continuous_rho0_of_mem π A hA v.2).subtype_mk _


/-! ## 3. The `Cusp` fields -/

/-- **Unitary.** -/
theorem globalRep_unitary : (globalRep π A hA).Unitary := fun g v => by
  change ‖rho0 A hA (tw π A hA) g ((show space π A hA from v) : Lp ℂ 2 A.space)‖ =
    ‖((show space π A hA from v) : Lp ℂ 2 A.space)‖
  exact norm_rho0 A hA _ g _

/-- The inclusion of the space into `L²(A.space)`. -/
def incl : globalRep π A hA →ₗᵢ[ℂ] Lp ℂ 2 A.space := (space π A hA).subtypeₗᵢ

/-- **The first clause of `spectral`**, with `T` the inclusion and OpenAI's twist `tw`. -/
theorem spectral_equivariant (g : MGL π.n (Adeles C)) (v : globalRep π A hA) :
    incl π A hA (((A.norm g : ℂ) ^ (Complex.I * (tw π A hA : ℝ))) • (globalRep π A hA).ρ g v)
      =ᵐ[A.space] fun x => incl π A hA v (g⁻¹ • x) := by
  have h : incl π A hA (((A.norm g : ℂ) ^ (Complex.I * (tw π A hA : ℝ))) • (globalRep π A hA).ρ g v) =
      transl A hA g ((show space π A hA from v) : Lp ℂ 2 A.space) := by
    change ((A.norm g : ℂ) ^ (Complex.I * (tw π A hA : ℝ))) • rho0 A hA (tw π A hA) g ((show space π A hA from v) : Lp ℂ 2 A.space) = _
    change _ • (((A.norm g : ℂ) ^ (Complex.I * (tw π A hA : ℝ)))⁻¹ • transl A hA g ((show space π A hA from v) : Lp ℂ 2 A.space)) = _
    rw [smul_smul, mul_inv_cancel₀ (cpow_I_mul_ne_zero (anorm_pos A hA g) _), one_smul]
  rw [h]
  exact coeFn_transl A hA g _

/-- `A.Cuspidal` passes along `=ᵐ` between measurable functions and classes (`Sound.regular`). -/
lemma cuspidal_iff (w : Lp ℂ 2 A.space) {f : A.Space → ℂ} (hf : Measurable f) (e : w =ᵐ[A.space] f) :
    A.Cuspidal f ↔ A.Cuspidal w := (hA.regular w f hf e).1

lemma exists_measurable_rep (w : Lp ℂ 2 A.space) : ∃ f : A.Space → ℂ, Measurable f ∧ w =ᵐ[A.space] f := by
  haveI := hA.quotientBorel
  exact ⟨(Lp.aestronglyMeasurable w).mk w, (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable w).ae_eq_mk⟩

lemma cuspidal_gen {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : A.Cuspidal (gen π A hA φ hφ) := by
  refine (cuspidal_iff π A hA _ (measurable_of_continuous (hA := hA) (continuous_ff hφ))
    (MemLp.coeFn_toLp (memLp_ff (hA := hA) hφ))).1 ?_
  exact cuspidal_of_isCuspForm A hA (isCuspForm_of_mem π hφ) (Complex.I * tw π A hA) _
    fun g => ff_project hφ g

lemma cuspidal_zero : A.Cuspidal ⇑(0 : Lp ℂ 2 A.space) := by
  refine (cuspidal_iff π A hA _ (f := fun _ => (0 : ℂ)) measurable_const (Lp.coeFn_zero _ _ _)).1 ?_
  intro l r h _ _
  exact ae_of_all _ fun g => integral_zero _ _

lemma cuspidal_add {w₁ w₂ : Lp ℂ 2 A.space} (h₁ : A.Cuspidal w₁) (h₂ : A.Cuspidal w₂) :
    A.Cuspidal ⇑(w₁ + w₂) := by
  obtain ⟨f₁, hm₁, e₁⟩ := exists_measurable_rep π A hA w₁
  obtain ⟨f₂, hm₂, e₂⟩ := exists_measurable_rep π A hA w₂
  have c₁ := (cuspidal_iff π A hA _ hm₁ e₁).2 h₁
  have c₂ := (cuspidal_iff π A hA _ hm₂ e₂).2 h₂
  refine (cuspidal_iff π A hA _ (hm₁.add hm₂) ?_).1 ?_
  · filter_upwards [Lp.coeFn_add w₁ w₂, e₁, e₂] with x h h1 h2
    rw [h, Pi.add_apply, h1, h2]; rfl
  · intro l r h hl hr
    filter_upwards [c₁ l r h hl hr, c₂ l r h hl hr, ((hA.regular w₁ f₁ hm₁ e₁).2 l r h),
      ((hA.regular w₂ f₂ hm₂ e₂).2 l r h)] with g i₁ i₂ j₁ j₂
    change ∫ u, (f₁ (A.project (u.val * g)) + f₂ (A.project (u.val * g))) ∂A.period l r h = 0
    rw [integral_add j₁ j₂, i₁, i₂, add_zero]

lemma cuspidal_smul (c : ℂ) {w : Lp ℂ 2 A.space} (hw : A.Cuspidal w) : A.Cuspidal ⇑(c • w) := by
  obtain ⟨f, hm, e⟩ := exists_measurable_rep π A hA w
  have c₁ := (cuspidal_iff π A hA _ hm e).2 hw
  refine (cuspidal_iff π A hA _ (hm.const_mul c) ?_).1 ?_
  · filter_upwards [Lp.coeFn_smul c w, e] with x h h1
    rw [h, Pi.smul_apply, h1, smul_eq_mul]
  · intro l r h hl hr
    filter_upwards [c₁ l r h hl hr] with g i
    change ∫ u, c * f (A.project (u.val * g)) ∂A.period l r h = 0
    rw [integral_const_mul, i, mul_zero]

/-- **Every vector of the span is `A.Cuspidal`.** -/
theorem cuspidal_span {w : Lp ℂ 2 A.space} (hw : w ∈ spanV π A hA) : A.Cuspidal w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := hx
    exact cuspidal_gen π A hA hφ
  | zero => exact cuspidal_zero π A hA
  | add x y _ _ hx hy => exact cuspidal_add π A hA hx hy
  | smul c x _ hx => exact cuspidal_smul π A hA c hx

/-- **B4, assembled: `globalRep` is OpenAI's `Atlas.Cusp`, given irreducibility and cuspidality on the closure.** -/
theorem cusp_of_irred (hirr : (globalRep π A hA).Irred)
    (hcusp : ∀ v : globalRep π A hA, A.Cuspidal (incl π A hA v)) : A.Cusp (globalRep π A hA) where
  unitary := globalRep_unitary π A hA
  irred := hirr
  spectral := ⟨tw π A hA, incl π A hA, fun g v => spectral_equivariant π A hA g v, hcusp⟩

end Rep

end RH.CuspBridge

#print axioms RH.CuspBridge.tendsto_Lp_of_bounded
#print axioms RH.CuspBridge.memLp_ff
#print axioms RH.CuspBridge.rho0_mul
#print axioms RH.CuspBridge.rho0_gen
#print axioms RH.CuspBridge.rho0_mem
#print axioms RH.CuspBridge.continuous_rho0_gen
#print axioms RH.CuspBridge.continuous_rho0_of_mem
#print axioms RH.CuspBridge.globalRep
#print axioms RH.CuspBridge.globalRep_unitary
#print axioms RH.CuspBridge.spectral_equivariant
#print axioms RH.CuspBridge.cuspidal_span
#print axioms RH.CuspBridge.cusp_of_irred
