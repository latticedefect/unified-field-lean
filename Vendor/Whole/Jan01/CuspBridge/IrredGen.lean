import Vendor.Whole.Jan01.CuspBridge.Global
import Vendor.Whole.Jan01.CuspBridge.WeilGln

/-!
# The cusp bridge, B4 irreducibility (T5): gln's `generated` is closure in `L²(A.space)`

Tom, 2027-01-01: "we have it, build it, connect it" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

gln's `generated φ` asks, for every invariant probability measure `μ` on `X = G F n ⧸ RationalTimesCentre F n`, that `ψ` be
approximated in `∫ ‖w(y.out⁻¹) − ψ(y.out⁻¹)‖² dμ` by right translates `w` of `φ`. Here this is turned into closure in
`L²(A.space)` on OpenAI's quotient, for every number field `F`, `C : Completions F`, `A : Atlas C n` with `A.Sound`, `0 < n`:

* `TI A hA t`: the continuous bounded functions on `G F n` whose twist `‖·‖^{it} ψ(glEquiv ·)` is invariant under OpenAI's
  centre, a submodule; `genL A hA t : TI →ₗ Lp ℂ 2 A.space` descends and twists (`Global.gen` for every such `ψ`, not only
  for vectors of a representation; `genL_eq_gen`).
* `Cent c`: the left `GL_n(F)`-invariant functions with central character `c`, a submodule.
* **`integral_sq_eq`**: for `ψ₁, ψ₂ ∈ TI ∩ Cent c` with `‖c‖ = 1` and every gln-invariant `μ`,
  `∫ ‖ψ₁(y.out⁻¹) − ψ₂(y.out⁻¹)‖² dμ = (A.space univ)⁻¹ ‖genL ψ₁ − genL ψ₂‖²`, from `WeilGln.isInvariant_eq_pushforward`
  (the twist has modulus one, and `‖ψ₁ − ψ₂‖` is invariant under `RationalTimesCentre` by `norm_sub_invariant`).
* For `π : CuspidalRep F`, `φ ∈ π.vectors`, `Tφ = span {gen (φ(· h))}`:
  **`mem_closure_of_generated`**: `ψ ∈ generated φ`, `ψ ∈ π.vectors` ⇒ `gen ψ ∈ closure Tφ`;
  **`generated_of_mem_closure`**: a gln cusp form `Φ ∈ TI` with the central character of `φ` and `genL Φ ∈ closure Tφ` is in
  `generated φ`, hence (`generates`) in `π.vectors`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.Irred

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.CuspBridge RH.CuspBridge.WeilGln
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {C : Completions F}

/-! ## 0. `L²` norms as integrals -/

lemma norm_sq_eq_integral {X : Type} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (u a)

/-! ## 1. Twist-invariant functions and their vectors -/

section TI

variable {n : ℕ} (A : Atlas C n) (hA : A.Sound) (t : ℝ)

lemma twist_add (ψ₁ ψ₂ : G F n → ℂ) (g : MGL n (Adeles C)) :
    twist A t (ψ₁ + ψ₂) g = twist A t ψ₁ g + twist A t ψ₂ g := by
  simp only [twist, Pi.add_apply, mul_add]

lemma twist_smul (c : ℂ) (ψ : G F n → ℂ) (g : MGL n (Adeles C)) :
    twist A t (c • ψ) g = c * twist A t ψ g := by
  simp only [twist, Pi.smul_apply, smul_eq_mul]
  ring

/-- Continuous bounded functions whose twist is invariant under OpenAI's centre. -/
def TI : Submodule ℂ (G F n → ℂ) where
  carrier := {ψ | Continuous ψ ∧ (∃ B, ∀ g, ‖ψ g‖ ≤ B) ∧ ∀ h ∈ A.center, ∀ g, twist A t ψ (h * g) = twist A t ψ g}
  zero_mem' := ⟨continuous_const, ⟨0, fun g => by simp⟩, fun h _ g => by simp [twist]⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨c₁, ⟨B₁, hB₁⟩, h₁⟩ ⟨c₂, ⟨B₂, hB₂⟩, h₂⟩
    refine ⟨c₁.add c₂, ⟨B₁ + B₂, fun g => (norm_add_le _ _).trans (add_le_add (hB₁ g) (hB₂ g))⟩,
      fun h hh g => ?_⟩
    rw [twist_add, twist_add, h₁ h hh, h₂ h hh]
  smul_mem' := by
    rintro c ψ ⟨hc, ⟨B, hB⟩, h₁⟩
    refine ⟨hc.const_smul c, ⟨‖c‖ * B, fun g => ?_⟩, fun h hh g => ?_⟩
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB g) (norm_nonneg _)
    · rw [twist_smul, twist_smul, h₁ h hh]

variable {A t}

/-- The descended twisted function. -/
def ffT (ψ : TI A t) : A.Space → ℂ := descend A (twist A t ψ) ψ.2.2.2

lemma ffT_mk (ψ : TI A t) (k : MGL n (Adeles C)) :
    ffT ψ (k : A.Space) = twist A t ψ k⁻¹ := rfl

include hA

variable {hA}

lemma continuous_twistT (ψ : TI A t) : Continuous (twist A t ψ) := by
  refine Continuous.mul ?_ (ψ.2.1.comp (glEquiv C n).continuous)
  exact (Complex.continuous_ofReal.comp (continuous_norm A hA)).cpow continuous_const
    fun g => Complex.ofReal_mem_slitPlane.2 (anorm_pos A hA g)

lemma continuous_ffT (ψ : TI A t) : Continuous (ffT ψ) :=
  Continuous.quotient_lift ((continuous_twistT (hA := hA) ψ).comp continuous_MGL_inv) _

lemma norm_ffT_le (ψ : TI A t) {B : ℝ} (hB : ∀ g, ‖(ψ : G F n → ℂ) g‖ ≤ B) (x : A.Space) : ‖ffT ψ x‖ ≤ B := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [ffT_mk, twist, norm_mul, norm_cpow_I_mul (anorm_pos A hA _), one_mul]
    exact hB _

lemma memLp_ffT (ψ : TI A t) : MemLp (ffT ψ) 2 A.space := by
  haveI := hA.finite
  obtain ⟨B, hB⟩ := ψ.2.2.1
  haveI := hA.quotientBorel
  exact MemLp.of_bound (continuous_ffT (hA := hA) ψ).measurable.aestronglyMeasurable B
    (ae_of_all _ (norm_ffT_le (hA := hA) ψ hB))

variable (A hA t)

/-- **The vector of a twist-invariant function**, linearly. -/
def genL : TI A t →ₗ[ℂ] Lp ℂ 2 A.space where
  toFun ψ := (memLp_ffT (hA := hA) ψ).toLp _
  map_add' ψ₁ ψ₂ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ffT (hA := hA) (ψ₁ + ψ₂)),
      Lp.coeFn_add ((memLp_ffT (hA := hA) ψ₁).toLp _) ((memLp_ffT (hA := hA) ψ₂).toLp _),
      MemLp.coeFn_toLp (memLp_ffT (hA := hA) ψ₁), MemLp.coeFn_toLp (memLp_ffT (hA := hA) ψ₂)] with x h h' h1 h2
    rw [h, h', Pi.add_apply, h1, h2]
    induction x using QuotientGroup.induction_on with
    | H k => exact twist_add A t _ _ _
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ffT (hA := hA) (c • ψ)),
      Lp.coeFn_smul c ((memLp_ffT (hA := hA) ψ).toLp _), MemLp.coeFn_toLp (memLp_ffT (hA := hA) ψ)] with x h h' h1
    rw [h, RingHom.id_apply, h', Pi.smul_apply, h1, smul_eq_mul]
    induction x using QuotientGroup.induction_on with
    | H k => exact twist_smul A t _ _ _

variable {A hA t}

lemma coeFn_genL (ψ : TI A t) : genL A hA t ψ =ᵐ[A.space] ffT ψ :=
  MemLp.coeFn_toLp (memLp_ffT (hA := hA) ψ)

end TI

/-! ## 2. Central characters and the invariance of `‖ψ₁ − ψ₂‖` -/

section Cent

variable {n : ℕ}

variable (F n) in
/-- Left `GL_n(F)`-invariant functions with central character `c`. -/
def Cent (c : (Ad F)ˣ → ℂ) : Submodule ℂ (G F n → ℂ) where
  carrier := {ψ | (∀ (γ : GL (Fin n) F) g, ψ (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = ψ g) ∧
    ∀ z g, ψ (blockScalarDiagonal n z * g) = c z * ψ g}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    exact ⟨fun γ g => by simp only [Pi.add_apply, a₁, a₂], fun z g => by simp only [Pi.add_apply, b₁, b₂, mul_add]⟩
  smul_mem' := by
    rintro c' ψ ⟨a, b⟩
    exact ⟨fun γ g => by simp only [Pi.smul_apply, a], fun z g => by
      simp only [Pi.smul_apply, b, smul_eq_mul]; ring⟩

lemma scalar_eq_bsd (u : (Ad F)ˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) u : G F n) = blockScalarDiagonal n u := by
  refine Units.ext ?_
  rw [bsd_val]
  ext a b
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- `‖ψ₁ − ψ₂‖` is left invariant under `RationalTimesCentre`, for a common unitary central character. -/
theorem norm_sub_invariant {c : (Ad F)ˣ → ℂ} (hc : ∀ z, ‖c z‖ = 1) {ψ₁ ψ₂ : G F n → ℂ}
    (h₁ : ψ₁ ∈ Cent F n c) (h₂ : ψ₂ ∈ Cent F n c) {r : G F n} (hr : r ∈ RationalTimesCentre F n) (h : G F n) :
    ‖ψ₁ (r * h) - ψ₂ (r * h)‖ = ‖ψ₁ h - ψ₂ h‖ := by
  have hd : ψ₁ - ψ₂ ∈ Cent F n c := sub_mem h₁ h₂
  let H : Subgroup (G F n) :=
    { carrier := {r | ∀ h, ‖(ψ₁ - ψ₂) (r * h)‖ = ‖(ψ₁ - ψ₂) h‖}
      one_mem' := fun h => by rw [one_mul]
      mul_mem' := fun {a b} ha hb h => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha h => by rw [← ha, mul_inv_cancel_left] }
  have hle : RationalTimesCentre F n ≤ H := by
    refine sup_le ?_ ?_
    · rintro _ ⟨γ, rfl⟩ h
      change ‖(ψ₁ - ψ₂) (_ * h)‖ = _
      rw [hd.1 γ h]
    · rintro _ ⟨u, rfl⟩ h
      change ‖(ψ₁ - ψ₂) (_ * h)‖ = _
      rw [scalar_eq_bsd, hd.2 u h, norm_mul, hc, one_mul]
  exact hle hr h

end Cent

/-! ## 3. The comparison of integrals -/

section Integral

variable {n : ℕ} (A : Atlas C n) (hA : A.Sound) {t : ℝ}

instance borelX : BorelSpace (WeilGln.X F n) := ⟨rfl⟩

/-- The descended integrand on gln's quotient. -/
def dbar (ψ₁ ψ₂ : G F n → ℂ)
    (hD : ∀ r ∈ RationalTimesCentre F n, ∀ h, ‖ψ₁ (r * h) - ψ₂ (r * h)‖ = ‖ψ₁ h - ψ₂ h‖) : WeilGln.X F n → ℝ :=
  Quotient.lift (s := QuotientGroup.leftRel (RationalTimesCentre F n)) (fun g => ‖ψ₁ g⁻¹ - ψ₂ g⁻¹‖ ^ 2)
    fun a b hab => by
      have hab' : a⁻¹ * b ∈ RationalTimesCentre F n := QuotientGroup.leftRel_apply.1 hab
      have e : b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ := by group
      change ‖ψ₁ a⁻¹ - ψ₂ a⁻¹‖ ^ 2 = ‖ψ₁ b⁻¹ - ψ₂ b⁻¹‖ ^ 2
      rw [e, hD _ (inv_mem hab')]

lemma dbar_out (ψ₁ ψ₂ : G F n → ℂ) hD (y : WeilGln.X F n) :
    ‖ψ₁ y.out⁻¹ - ψ₂ y.out⁻¹‖ ^ 2 = dbar ψ₁ ψ₂ hD y := by
  conv_rhs => rw [← Quotient.out_eq y]
  rfl

lemma continuous_dbar {ψ₁ ψ₂ : G F n → ℂ} (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) hD :
    Continuous (dbar ψ₁ ψ₂ hD) :=
  Continuous.quotient_lift (((h₁.comp continuous_inv).sub (h₂.comp continuous_inv)).norm.pow 2) _

/-- **gln's integrand is the `L²(A.space)` distance.** -/
theorem integral_sq_eq (hn : 0 < n) {μ : Measure (WeilGln.X F n)} (hμ : IsInvariant μ) (ψ₁ ψ₂ : TI A t)
    (hD : ∀ r ∈ RationalTimesCentre F n, ∀ h,
      ‖(ψ₁ : G F n → ℂ) (r * h) - (ψ₂ : G F n → ℂ) (r * h)‖ = ‖(ψ₁ : G F n → ℂ) h - (ψ₂ : G F n → ℂ) h‖) :
    ∫ y, ‖(ψ₁ : G F n → ℂ) y.out⁻¹ - (ψ₂ : G F n → ℂ) y.out⁻¹‖ ^ 2 ∂μ =
      (A.space univ).toReal⁻¹ * ‖genL A hA t ψ₁ - genL A hA t ψ₂‖ ^ 2 := by
  have hm := (continuous_dbar ψ₁.2.1 ψ₂.2.1 hD).measurable
  simp_rw [dbar_out _ _ hD]
  rw [isInvariant_eq_pushforward A hA hn hμ, integral_smul_measure,
    integral_map (measurable_proj A hA).aemeasurable hm.aestronglyMeasurable, ENNReal.toReal_inv,
    smul_eq_mul, norm_sq_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (genL A hA t ψ₁) (genL A hA t ψ₂), coeFn_genL (hA := hA) ψ₁,
    coeFn_genL (hA := hA) ψ₂] with x h h1 h2
  rw [h, Pi.sub_apply, h1, h2]
  induction x using QuotientGroup.induction_on with
  | H k =>
    change dbar _ _ hD ((glEquiv C n k : G F n) : WeilGln.X F n) = _
    rw [ffT_mk, ffT_mk, twist, twist, ← mul_sub, norm_mul, norm_cpow_I_mul (anorm_pos A hA _), one_mul, map_inv]
    rfl

end Integral

/-! ## 4. `generated` and closure -/

section Gen

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)

lemma mem_TI {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : φ ∈ TI A (tw π A hA) :=
  ⟨(isCuspForm_of_mem π hφ).cont, (isCuspForm_of_mem π hφ).bdd, tw_spec π A hA φ hφ⟩

lemma genL_eq_gen {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    genL A hA (tw π A hA) ⟨φ, mem_TI π A hA hφ⟩ = gen π A hA φ hφ := rfl

/-- The span of the vectors of the right translates of `φ`. -/
def Tφ {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : Submodule ℂ (Lp ℂ 2 A.space) :=
  Submodule.span ℂ (Set.range fun h : G F π.n => gen π A hA (fun g => φ (g * h)) (translate_mem π hφ h))

/-- The translates of `φ`, inside `TI`. -/
def transTI {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : Set (TI A (tw π A hA)) :=
  Set.range fun h : G F π.n => (⟨fun g => φ (g * h), mem_TI π A hA (translate_mem π hφ h)⟩ : TI A (tw π A hA))

lemma map_span_transTI {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    (Submodule.span ℂ (transTI π A hA hφ)).map (genL A hA (tw π A hA)) = Tφ π A hA hφ := by
  rw [Submodule.map_span, Tφ, transTI, ← Set.range_comp]
  rfl

lemma subtype_span_transTI {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    (Submodule.span ℂ (transTI π A hA hφ)).map (TI A (tw π A hA)).subtype = translates id φ := by
  rw [Submodule.map_span, transTI, ← Set.range_comp, translates]
  rfl

/-- The central character of a cusp form. -/
def charOf {φ : G F π.n → ℂ} (hφ : IsCuspForm φ) (z : (Ad F)ˣ) : ℂ := (hφ.cen z).choose

lemma charOf_spec {φ : G F π.n → ℂ} (hφ : IsCuspForm φ) (z : (Ad F)ˣ) (g : G F π.n) :
    φ (blockScalarDiagonal π.n z * g) = charOf π hφ z * φ g := (hφ.cen z).choose_spec g

lemma norm_charOf {φ : G F π.n → ℂ} (hφ : IsCuspForm φ) (z : (Ad F)ˣ) : ‖charOf π hφ z‖ = 1 :=
  norm_char_eq_one hφ (charOf_spec π hφ z)

lemma mem_cent_vector {φ ψ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (hψ : ψ ∈ π.vectors) :
    ψ ∈ Cent F π.n (charOf π (isCuspForm_of_mem π hφ)) :=
  ⟨(isCuspForm_of_mem π hψ).inv, fun z => char_common π hφ hψ (charOf_spec π _ z)⟩

lemma translates_le_cent {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    translates id φ ≤ Cent F π.n (charOf π (isCuspForm_of_mem π hφ)) := by
  rw [translates, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  exact mem_cent_vector π hφ (translate_mem π hφ h)

/-- **`generated` gives closure**: a vector `ψ` of `π` in `generated φ` has `gen ψ` in the closure of the translates of
`gen φ`. -/
theorem mem_closure_of_generated {φ ψ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (hψ : ψ ∈ π.vectors)
    (hgen : ψ ∈ generated φ) : gen π A hA ψ hψ ∈ (Tφ π A hA hφ).topologicalClosure := by
  have hn := π.pos
  have hA0 : 0 < (A.space univ).toReal := by
    haveI := hA.finite
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hA.nonzero) (measure_ne_top _ _)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hint⟩ := hgen.2.2 (pushed A hA) (isInvariant_pushed A hA) ((A.space univ).toReal⁻¹ * ε ^ 2)
    (by positivity)
  rw [← subtype_span_transTI π A hA hφ] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  have hc := mem_cent_vector π hφ hψ
  have hwc : (w' : G F π.n → ℂ) ∈ Cent F π.n (charOf π (isCuspForm_of_mem π hφ)) := by
    refine translates_le_cent π hφ ?_
    rw [← subtype_span_transTI π A hA hφ]
    exact ⟨w', hw', rfl⟩
  have hD := fun r hr h => norm_sub_invariant (norm_charOf π _) hwc hc (r := r) hr h
  have e := integral_sq_eq A hA hn (isInvariant_pushed A hA) w' ⟨ψ, mem_TI π A hA hψ⟩ hD
  change ∫ y, ‖(w' : G F π.n → ℂ) y.out⁻¹ - ψ y.out⁻¹‖ ^ 2 ∂(pushed A hA) < _ at hint
  rw [e, genL_eq_gen π A hA hψ] at hint
  refine ⟨genL A hA (tw π A hA) w', ?_, ?_⟩
  · rw [← map_span_transTI π A hA hφ]
    exact ⟨w', hw', rfl⟩
  · rw [dist_eq_norm, norm_sub_rev]
    have h2 : ‖genL A hA (tw π A hA) w' - gen π A hA ψ hψ‖ ^ 2 < ε ^ 2 := by
      exact lt_of_mul_lt_mul_left hint (inv_nonneg.2 hA0.le)
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h2

/-- **Closure gives `generated`**: a gln cusp form `Φ` whose twist descends, with the central character of `φ`, and whose
vector is in the closure of the translates of `gen φ`, is in `generated φ`. -/
theorem generated_of_mem_closure {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) {Φ : G F π.n → ℂ} (hΦ : IsCuspForm Φ)
    (hΦt : Φ ∈ TI A (tw π A hA))
    (hΦc : ∀ z (c : ℂ), (∀ g, φ (blockScalarDiagonal π.n z * g) = c * φ g) →
      ∀ g, Φ (blockScalarDiagonal π.n z * g) = c * Φ g)
    (hcl : genL A hA (tw π A hA) ⟨Φ, hΦt⟩ ∈ (Tφ π A hA hφ).topologicalClosure) : Φ ∈ generated φ := by
  have hn := π.pos
  refine ⟨hΦ, hΦc, fun μ hμ δ hδ => ?_⟩
  have hA0 : 0 < (A.space univ).toReal := by
    haveI := hA.finite
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hA.nonzero) (measure_ne_top _ _)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hcl
  obtain ⟨v, hv, hdist⟩ := hcl (Real.sqrt (δ * (A.space univ).toReal)) (Real.sqrt_pos.2 (by positivity))
  rw [← map_span_transTI π A hA hφ] at hv
  obtain ⟨w', hw', rfl⟩ := hv
  have hwT : (w' : G F π.n → ℂ) ∈ translates id φ := by
    rw [← subtype_span_transTI π A hA hφ]
    exact ⟨w', hw', rfl⟩
  have hwc := translates_le_cent π hφ hwT
  have hΦc' : Φ ∈ Cent F π.n (charOf π (isCuspForm_of_mem π hφ)) :=
    ⟨hΦ.inv, fun z => hΦc z _ (charOf_spec π _ z)⟩
  have hD := fun r hr h => norm_sub_invariant (norm_charOf π _) hwc hΦc' (r := r) hr h
  refine ⟨w', hwT, ?_⟩
  rw [integral_sq_eq A hA hn hμ w' ⟨Φ, hΦt⟩ hD]
  rw [dist_eq_norm] at hdist
  have h2 : ‖genL A hA (tw π A hA) w' - genL A hA (tw π A hA) ⟨Φ, hΦt⟩‖ ^ 2 < δ * (A.space univ).toReal := by
    have h0 := (pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero)
    rwa [norm_sub_rev, Real.sq_sqrt (by positivity)] at h0
  calc (A.space univ).toReal⁻¹ * ‖genL A hA (tw π A hA) w' - genL A hA (tw π A hA) ⟨Φ, hΦt⟩‖ ^ 2
      < (A.space univ).toReal⁻¹ * (δ * (A.space univ).toReal) := by gcongr
    _ = δ := by field_simp

end Gen

end RH.CuspBridge.Irred

end

#print axioms RH.CuspBridge.Irred.integral_sq_eq
#print axioms RH.CuspBridge.Irred.norm_sub_invariant
#print axioms RH.CuspBridge.Irred.mem_closure_of_generated
#print axioms RH.CuspBridge.Irred.generated_of_mem_closure
