import Vendor.Whole.Jan01.CuspBridge.IrredT4
import Vendor.Whole.Jan01.CuspBridge.GlobalClosure
import Vendor.Whole.Jan01.CuspBridge.SatJoin

/-!
# The cusp bridge, B4 irreducibility (T6): `globalRep π A hA` is irreducible, hence OpenAI's `Atlas.Cusp`

Tom, 2027-01-01: "we have it, build it, connect it", "keep going" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For every number field `F`, `C : Completions F`, gln `π : CuspidalRep F` with `2 ≤ π.n`, and `A : Atlas C π.n` with
`A.Sound`, with no hypothesis (`n = 1` is left out: Gelfand and Piatetski-Shapiro, `GPS.exists_isCuspForm`, is stated for
`n ≥ 2`):
* **`globalRep_irred`**: `(globalRep π A hA).Irred`, OpenAI's topological irreducibility;
* **`globalRep_cusp`**: `A.Cusp (globalRep π A hA)` (with `cusp_of_irred'`, `GlobalClosure.lean`);
* `globalRep_cusp_of`: the same, quantified over every `π` with `2 ≤ π.n`, every `C` and every sound `A`.

The argument. Let `S` be a closed stable subspace of `globalRep`, `S ≠ ⊥`, and `0 ≠ v ∈ S`. Transport to Alpöge's
`L²(Γ₁\G¹)` (`tr`, T3): `tr v` is nonzero, cuspidal (`tr_mem_cuspidal`) with a central character (`tr_central`, and here
`tr_central_of` with the character named), so Gelfand and Piatetski-Shapiro (`GPS.exists_isCuspForm`) give a smoothing
`f` with `Φ = lift χ (f ⋆ tr v)` a gln cusp form. The character `χ` of the split centre is `π`'s central character read
on Alpöge's `centralSection` (`chiπ`; `centralSection_eq_bsd`), so `Φ` has the central character of `π` everywhere
(`lift_bsd`), hence its twist is invariant under OpenAI's centre (`twist_center`) and `Φ ∈ TI`. The vector of `Φ` lies in
`S`: on `Γ₁\G¹` it is `f ⋆ tr v` (`tr_genL_ae`), which is `π(f) (tr v)` (`integrated_ae_eq_rconvQ`), inside the closed
invariant image `tr '' S` (`IsInvariant.integrated_mem`, `tr_rho0`). Since every vector of `π` has `gen` in the closure of
the translates of `gen φ₀` (`mem_closure_of_generated`), so does `genL Φ`, and `generated_of_mem_closure` puts `Φ` in
`π.vectors`. Then every `gen ψ` is in the closure of the translates of `gen Φ`, which lie in `S` (`rho0_gen`); so the span,
hence the space, is in `S`. Nontriviality is `SatJoin.gen_ne_zero`.

Reused: `Global.lean`, `GlobalClosure.lean`, `Twist.lean`, `TwistNorm.lean`, `Cusp.lean`, `IrredGen.lean` (T5),
`IrredTransport.lean` (T3), `IrredT4.lean` (T4), `IrredCusp.lean`, `GPSLift.lean`, `AlpogeSpace.lean`, `SatJoin.lean`;
Alpöge's `glNormOneSplitting`, `centralSection`, `rightRegularRep`, `integrated_ae_eq_rconvQ`, `IsInvariant.integrated_mem`.

Not done: nothing on the stated range; `n = 1` is not treated.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.Irred

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.AutomorphicForm
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.CuspBridge RH.CuspBridge.WeilSpace RH.CuspBridge.AlpogeSpace
open scoped NumberField.AdeleRing

variable {F : Type} [Field F] [NumberField F] {C : Completions F}

/-! ## 1. The central character as a homomorphism, and on the split centre -/

section Char

variable {n : ℕ}

/-- The central character of a cusp form, as a homomorphism on the ideles. -/
def charHom (π : CuspidalRep F) {φ : G F π.n → ℂ} (hφ : IsCuspForm φ) : (Ad F)ˣ →* ℂ where
  toFun := charOf π hφ
  map_one' := char_unique hφ (charOf_spec π hφ 1) fun g => by rw [bsd_one, one_mul, one_mul]
  map_mul' z w := char_unique hφ (charOf_spec π hφ (z * w)) (char_mul (charOf_spec π hφ z) (charOf_spec π hφ w))

lemma charHom_apply (π : CuspidalRep F) {φ : G F π.n → ℂ} (hφ : IsCuspForm φ) (z : (Ad F)ˣ) :
    charHom π hφ z = charOf π hφ z := rfl

variable (F n) in
/-- Alpöge's parametrisation of the split centre, `s ↦ s^{1/(n [F:ℚ])}` at the infinite places. -/
def sig : {r : ℝ // 0 < r} →* (Ad F)ˣ :=
  (posIdeleHom F).comp (rpowHom ((n * Module.finrank ℚ F : ℝ))⁻¹)

/-- Alpöge's `centralSection` is gln's block scalar of `sig`. -/
lemma centralSection_eq_bsd (s : {r : ℝ // 0 < r}) :
    (centralSection F n s : G F n) = blockScalarDiagonal n (sig F n s) := by
  refine Units.ext ?_
  rw [bsd_val]
  change ((scalarUnits F n (sig F n s) : AdelicGLn.AdelicGL F n) : Matrix (Fin n) (Fin n) (Ad F)) = _
  rw [scalarUnits_apply, coe_diagUnits]

/-- A homomorphism on the ideles, read on the split centre. -/
def chiOf (c : (Ad F)ˣ →* ℂ) : {r : ℝ // 0 < r} →* ℂ := c.comp (sig F n)

/-- **A function on `G¹` with a central character `c` lifts, through `χ = c ∘ sig`, to one with central character `c`
on all of gln's centre.** -/
theorem lift_bsd (hn : 0 < n) (c : (Ad F)ˣ →* ℂ) {Fn : normOneGL F n → ℂ}
    (hF : ∀ (w : normOneGL F n) (u : (Ad F)ˣ), (w : G F n) = blockScalarDiagonal n u → ∀ y, Fn (w * y) = c u * Fn y)
    (z : (Ad F)ˣ) (g : G F n) :
    GPS.lift hn (chiOf (n := n) c) Fn (blockScalarDiagonal n z * g) = c z * GPS.lift hn (chiOf (n := n) c) Fn g := by
  set e := glNormOneSplitting (K := F) hn
  set p := e (blockScalarDiagonal n z)
  have hp : ((p.1 : AdelicGLn.AdelicGL F n) : G F n) * centralSection F n p.2 = blockScalarDiagonal n z := by
    rw [← glNormOneSplitting_symm_apply]
    exact e.symm_apply_apply _
  have hw : ((p.1 : AdelicGLn.AdelicGL F n) : G F n) = blockScalarDiagonal n (z * (sig F n p.2)⁻¹) := by
    rw [bsd_mul, ← hp, centralSection_eq_bsd, mul_assoc, ← bsd_mul, mul_inv_cancel, bsd_one, mul_one]
  have hc : c (sig F n p.2) * c (z * (sig F n p.2)⁻¹) = c z := by
    rw [← map_mul, mul_comm, inv_mul_cancel_right]
  rw [GPS.lift, GPS.lift, map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, hF _ _ hw]
  change c (sig F n p.2) * c (sig F n (e g).2) * (c (z * (sig F n p.2)⁻¹) * Fn (e g).1) =
    c z * (c (sig F n (e g).2) * Fn (e g).1)
  rw [← hc]
  ring

end Char

/-! ## 2. The twist of a function with `π`'s central character -/

section TwistCenter

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)

/-- **A left `GL_n(F)`-invariant function with the central character of `π` has its twist invariant under OpenAI's
centre.** -/
theorem twist_center {φ₀ : G F π.n → ℂ} (hφ₀ : φ₀ ∈ π.vectors) {Φ : G F π.n → ℂ}
    (hinv : ∀ (γ : GL (Fin π.n) F) g, Φ (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = Φ g)
    (hbsd : ∀ z g, Φ (blockScalarDiagonal π.n z * g) = charOf π (isCuspForm_of_mem π hφ₀) z * Φ g) :
    ∀ h ∈ A.center, ∀ g, twist A (tw π A hA) Φ (h * g) = twist A (tw π A hA) Φ g := by
  intro h hh g
  obtain ⟨γ, z, a, ha, hz, rfl⟩ := (hA.center h).1 hh
  have hrat : ∀ k, twist A (tw π A hA) Φ (A.rational γ * k) = twist A (tw π A hA) Φ k := by
    intro k
    simp only [twist]
    rw [anorm_mul A hA, norm_rational A hA, one_mul, map_mul, glEquiv_rational C A hA, hinv]
  rw [mul_assoc, hrat]
  obtain ⟨u, hu⟩ := glEquiv_eq_bsd hA π.pos hz
  have hz0 : z ∈ A.center := (hA.center z).2 ⟨1, z, a, ha, hz, by rw [map_one, one_mul]⟩
  obtain ⟨g₀, hg₀⟩ := exists_ne_zero (isCuspForm_of_mem π hφ₀)
  set k₀ := (glEquiv C π.n).symm g₀
  have hk₀ : glEquiv C π.n k₀ = g₀ := (glEquiv C π.n).apply_symm_apply g₀
  have h1 := tw_spec π A hA φ₀ hφ₀ z hz0 k₀
  simp only [twist] at h1 ⊢
  rw [norm_cpow_mul A hA, map_mul, hu, charOf_spec π (isCuspForm_of_mem π hφ₀), hk₀] at h1
  rw [norm_cpow_mul A hA, map_mul, hu, hbsd]
  have hN : (A.norm k₀ : ℂ) ^ (Complex.I * (tw π A hA : ℝ)) ≠ 0 := cpow_I_mul_ne_zero (anorm_pos A hA k₀) _
  have key : (A.norm z : ℂ) ^ (Complex.I * (tw π A hA : ℝ)) * charOf π (isCuspForm_of_mem π hφ₀) u = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero hN hg₀) ?_
    linear_combination h1
  linear_combination ((A.norm g : ℂ) ^ (Complex.I * (tw π A hA : ℝ)) * Φ (glEquiv C π.n g)) * key

end TwistCenter

/-! ## 3. The transported space: the central character, named -/

section Cen

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)
  (μ : Measure (normOneGL F π.n)) [μ.IsHaarMeasure]
  (hμ : A.space.map (alpogeEquiv A hA π.pos) = quotientMeasure (rationalGLOne F π.n) μ)

/-- **`tr_central` with the character named**: for `w ∈ G¹` the block scalar `u`, and `c` the central character of a
vector `φ₀` of `π` at `u`, `tr v (w y) = c · tr v (y)` for `μ`-a.e. `y`. -/
theorem tr_central_of {v : Lp ℂ 2 A.space} (hv : v ∈ space π A hA) {φ₀ : G F π.n → ℂ} (hφ₀ : φ₀ ∈ π.vectors)
    (w : normOneGL F π.n) (u : (Ad F)ˣ) (hu : (w : G F π.n) = blockScalarDiagonal π.n u) {c : ℂ}
    (hc : ∀ g, φ₀ (blockScalarDiagonal π.n u * g) = c * φ₀ g) :
    ∀ᵐ y ∂μ, (tr A hA π.pos μ hμ v) (mk (rationalGLOne F π.n) (w * y)) =
      c * (tr A hA π.pos μ hμ v) (mk (rationalGLOne F π.n) y) := by
  haveI := isFiniteMeasure_quotientMeasure (K := F) (n := π.n) μ
  have hw : ∀ y, w * y = y * w := fun y => Subtype.ext (by
    change ((w : AdelicGLn.AdelicGL F π.n) : G F π.n) * (y : G F π.n) = (y : G F π.n) * (w : G F π.n)
    rw [hu]
    exact GPS.bsd_comm u _)
  have hu' : (w : AdelicGLn.AdelicGL F π.n) = Matrix.GeneralLinearGroup.scalar (Fin π.n) u :=
    hu.trans (scalar_eq_bsd u).symm
  set L : Lp ℂ 2 A.space →L[ℂ] Lp ℂ 2 (quotientMeasure (rationalGLOne F π.n) μ) :=
    (rightRegularRep (rationalGLOne F π.n) μ w : _ →L[ℂ] _).comp (tr A hA π.pos μ hμ).toContinuousLinearMap -
      c • (tr A hA π.pos μ hμ).toContinuousLinearMap
  have hker : v ∈ LinearMap.ker L.toLinearMap := by
    have hcl : IsClosed ((LinearMap.ker L.toLinearMap : Submodule ℂ _) : Set (Lp ℂ 2 A.space)) :=
      L.isClosed_ker
    have hspan : spanV π A hA ≤ LinearMap.ker L.toLinearMap := by
      rw [spanV, Submodule.span_le]
      rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
      change L (gen π A hA ψ hψ) = 0
      simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      rw [sub_eq_zero]
      exact rr_tr_gen π A hA μ hμ hψ hw hu' (char_common π hφ₀ hψ hc)
    exact Submodule.topologicalClosure_minimal _ hspan hcl hv
  have heq : rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ v) = c • tr A hA π.pos μ hμ v := by
    have h0 : L v = 0 := LinearMap.mem_ker.1 hker
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply] at h0
    exact sub_eq_zero.1 h0
  have hae : (fun x => (tr A hA π.pos μ hμ v) (rightMul _ w x)) =ᵐ[quotientMeasure (rationalGLOne F π.n) μ]
      fun x => c * (tr A hA π.pos μ hμ v) x := by
    filter_upwards [coeFn_rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ v),
      Lp.coeFn_smul c (tr A hA π.pos μ hμ v)] with x h1 h2
    rw [← h1, heq, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [(quasiMeasurePreserving_mk (rationalGLOne F π.n) μ).ae_eq_comp hae] with y hy
  simp only [Function.comp_apply, rightMul_mk] at hy
  rw [hw y]
  exact hy

/-- The vector of a twist-invariant function, transported to `Γ₁\G¹`, at `Γ₁ x`. -/
lemma ffT_symm_mk {t : ℝ} (ψ : TI A t) (x : normOneGL F π.n) :
    ffT ψ ((alpogeEquiv A hA π.pos).symm (mk (rationalGLOne F π.n) x)) = (ψ : G F π.n → ℂ) (x : G F π.n) := by
  rw [symm_mk]
  change twist A t ψ ((((normOneEquiv A hA).symm x⁻¹ : G1 A hA) : MGL π.n (Adeles C)))⁻¹ = _
  have hk : ((((normOneEquiv A hA).symm x⁻¹ : G1 A hA) : MGL π.n (Adeles C)))⁻¹ =
      (((normOneEquiv A hA).symm x : G1 A hA) : MGL π.n (Adeles C)) := by
    rw [← Subgroup.coe_inv, ← map_inv, inv_inv]
  rw [hk, twist, (mem_G1 A hA).1 ((normOneEquiv A hA).symm x).2, Complex.ofReal_one, Complex.one_cpow, one_mul,
    ← normOneEquiv_coe, MulEquiv.apply_symm_apply]

lemma tr_genL_ae {t : ℝ} (ψ : TI A t) :
    ∀ᵐ y ∂(quotientMeasure (rationalGLOne F π.n) μ), (tr A hA π.pos μ hμ (genL A hA t ψ)) y =
      ffT ψ ((alpogeEquiv A hA π.pos).symm y) := by
  have hq := (mp_alpoge_symm A hA π.pos μ hμ).quasiMeasurePreserving
  filter_upwards [tr_apply A hA π.pos μ hμ (genL A hA t ψ), hq.ae_eq_comp (coeFn_genL (hA := hA) ψ)] with y h1 h2
  rw [h1]
  exact h2

end Cen

/-! ## 4. Irreducibility -/

section Main

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)

/-- A subspace of `globalRep`, as a subspace of `L²(A.space)`. -/
def sub (S : Submodule ℂ (globalRep π A hA)) : Submodule ℂ (Lp ℂ 2 A.space) :=
  S.map (space π A hA).subtype

lemma mem_sub {S : Submodule ℂ (globalRep π A hA)} {w : Lp ℂ 2 A.space} :
    w ∈ sub π A hA S ↔ ∃ h : w ∈ space π A hA, (⟨w, h⟩ : space π A hA) ∈ S := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.2, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨⟨w, h⟩, hs, rfl⟩

lemma sub_le_space (S : Submodule ℂ (globalRep π A hA)) : sub π A hA S ≤ space π A hA := by
  intro w hw
  exact ((mem_sub π A hA).1 hw).1

lemma isClosed_sub {S : Submodule ℂ (globalRep π A hA)} (hS : IsClosed (S : Set (globalRep π A hA))) :
    IsClosed (sub π A hA S : Set (Lp ℂ 2 A.space)) := by
  have hsp : IsClosed (space π A hA : Set (Lp ℂ 2 A.space)) := Submodule.isClosed_topologicalClosure _
  have e : (sub π A hA S : Set (Lp ℂ 2 A.space)) =
      ((↑) : space π A hA → Lp ℂ 2 A.space) '' (S : Set (globalRep π A hA)) := by
    ext w
    rw [SetLike.mem_coe, mem_sub]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨⟨w, h⟩, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, hs⟩
  rw [e]
  exact hsp.isClosedMap_subtype_val _ hS

lemma rho0_mem_sub {S : Submodule ℂ (globalRep π A hA)} (hst : (globalRep π A hA).Stable S)
    (g : MGL π.n (Adeles C)) {w : Lp ℂ 2 A.space} (hw : w ∈ sub π A hA S) :
    rho0 A hA (tw π A hA) g w ∈ sub π A hA S := by
  obtain ⟨h, hs⟩ := (mem_sub π A hA).1 hw
  exact (mem_sub π A hA).2 ⟨rho0_mem π A hA g h, hst g hs⟩

/-- Every vector of the space is in the closure of the translates of `gen φ`, for every `φ ∈ π.vectors`. -/
lemma space_le_closure {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) :
    space π A hA ≤ (Tφ π A hA hφ).topologicalClosure := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rw [spanV, Submodule.span_le]
  rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
  exact mem_closure_of_generated π A hA hφ hψ (by rw [π.generates φ hφ]; exact hψ)

/-- The translates of a vector of `S` stay in `S`. -/
lemma Tφ_le_sub {S : Submodule ℂ (globalRep π A hA)} (hst : (globalRep π A hA).Stable S) {φ : G F π.n → ℂ}
    (hφ : φ ∈ π.vectors) (hS : gen π A hA φ hφ ∈ sub π A hA S) : Tφ π A hA hφ ≤ sub π A hA S := by
  rw [Tφ, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  obtain ⟨k, rfl⟩ := (glEquiv C π.n).surjective h
  change gen π A hA (fun g => φ (g * glEquiv C π.n k)) (translate_mem π hφ _) ∈ sub π A hA S
  rw [← rho0_gen π A hA hφ]
  exact rho0_mem_sub π A hA hst k hS

set_option maxHeartbeats 1600000 in
/-- **Irreducibility, the subspace clause**: a nonzero closed stable subspace of `globalRep` is everything. -/
theorem eq_top_of_ne_bot (hn : 2 ≤ π.n) {S : Submodule ℂ (globalRep π A hA)}
    (hS : IsClosed (S : Set (globalRep π A hA))) (hst : (globalRep π A hA).Stable S) (hne : S ≠ ⊥) : S = ⊤ := by
  have hn0 : 0 < π.n := π.pos
  haveI := hA.borel
  -- a nonzero vector of `S`
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set v : Lp ℂ 2 A.space := ((show space π A hA from s) : Lp ℂ 2 A.space)
  have hvsp : v ∈ space π A hA := (show space π A hA from s).2
  have hvS : v ∈ sub π A hA S := (mem_sub π A hA).2 ⟨hvsp, hsS⟩
  have hv0 : v ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hScl := isClosed_sub π A hA hS
  -- transport to `Γ₁\G¹`
  obtain ⟨μ, hHaar, hμ⟩ := exists_haar_map A hA π.pos
  haveI := hHaar
  haveI := isFiniteMeasure_quotientMeasure (K := F) (n := π.n) μ
  set T := tr A hA π.pos μ hμ
  have hw0 : T v ≠ 0 := fun h => hv0 (tr_injective A hA π.pos μ hμ (h.trans (map_zero T).symm))
  have hwc := tr_mem_cuspidal π A hA μ hμ hvsp
  have hcen := fun w hw => tr_central π A hA μ hμ hvsp w hw
  -- the character of the split centre
  obtain ⟨φ₀, hφ₀⟩ := π.nonempty
  set cf₀ := isCuspForm_of_mem π hφ₀
  set c := charHom π cf₀
  set χ : {r : ℝ // 0 < r} →* ℂ := chiOf (n := π.n) c
  obtain ⟨g₀, hg₀⟩ := exists_ne_zero cf₀
  have hχeq : ∀ s', χ s' = φ₀ (centralSection F π.n s' * g₀) / φ₀ g₀ := by
    intro s'
    rw [centralSection_eq_bsd, charOf_spec π cf₀, mul_div_assoc, div_self hg₀, mul_one]
    rfl
  have hχc : Continuous χ := by
    refine (Continuous.div_const ?_ _).congr fun s' => (hχeq s').symm
    exact cf₀.cont.comp (((continuous_centralSection (K := F) (n := π.n))).mul continuous_const)
  have hχn : ∀ s', ‖χ s'‖ = 1 := fun s' => norm_charOf π cf₀ _
  -- Gelfand and Piatetski-Shapiro
  haveI : LocallyCompactSpace (ArchUnits F π.n) := Units.isOpenEmbedding_val.locallyCompactSpace
  obtain ⟨g, U, hU, β, hβ, hβc, hβu, hΦ, -⟩ :=
    GPS.exists_isCuspForm μ (Measure.haar : Measure (ArchUnits F π.n)) hn χ hχc hχn hwc hw0 hcen
  set f := archConv (Measure.haar : Measure (ArchUnits F π.n)) hβ.continuous hβc hβu (finAvg U hU g)
  set Fc := rconv (rationalGLOne F π.n) μ f (T v)
  set Φ := GPS.lift (K := F) (by omega) χ Fc
  -- `Φ` has the central character of `π`
  have hFc : ∀ (w : normOneGL F π.n) (u : (Ad F)ˣ), (w : G F π.n) = blockScalarDiagonal π.n u →
      ∀ y, Fc (w * y) = c u * Fc y := fun w u hu y =>
    GPS.rconv_central μ f (T v) w (c u) (tr_central_of π A hA μ hμ hvsp hφ₀ w u hu (charOf_spec π cf₀ u)) y
  have hΦbsd : ∀ z g', Φ (blockScalarDiagonal π.n z * g') = charOf π cf₀ z * Φ g' :=
    fun z g' => lift_bsd (by omega) c hFc z g'
  have hΦc : ∀ z (c' : ℂ), (∀ g', φ₀ (blockScalarDiagonal π.n z * g') = c' * φ₀ g') →
      ∀ g', Φ (blockScalarDiagonal π.n z * g') = c' * Φ g' := by
    intro z c' hc' g'
    rw [hΦbsd, char_unique cf₀ (charOf_spec π cf₀ z) hc']
  have hΦt : Φ ∈ TI A (tw π A hA) := ⟨hΦ.cont, hΦ.bdd, twist_center π A hA hφ₀ hΦ.inv hΦbsd⟩
  -- the vector of `Φ` is in `S`
  set V : Submodule ℂ (Lp ℂ 2 (quotientMeasure (rationalGLOne F π.n) μ)) := (sub π A hA S).map T.toLinearMap
  have hVcl : IsClosed (V : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne F π.n) μ))) := by
    rw [Submodule.map_coe]
    exact T.isometry.isClosedEmbedding.isClosedMap _ hScl
  have hVinv : (rightRegularRep (rationalGLOne F π.n) μ).IsInvariant V := by
    rintro x _ ⟨u, hu, rfl⟩
    refine ⟨rho0 A hA (tw π A hA) (((normOneEquiv A hA).symm x : G1 A hA) : MGL π.n (Adeles C)) u,
      rho0_mem_sub π A hA hst _ hu, ?_⟩
    change T _ = _
    rw [tr_rho0, MulEquiv.apply_symm_apply]
    rfl
  obtain ⟨u, hu, hue⟩ := UnitaryRep.IsInvariant.integrated_mem (rightRegularRep (rationalGLOne F π.n) μ) μ hVcl hVinv
    (UnitaryRep.ccToL1 μ f) (show T v ∈ V from ⟨v, hvS, rfl⟩)
  have hTΦ : T (genL A hA (tw π A hA) ⟨Φ, hΦt⟩) = T u := by
    change _ = T.toLinearMap u
    rw [hue]
    refine Lp.ext ?_
    filter_upwards [tr_genL_ae π A hA μ hμ ⟨Φ, hΦt⟩, integrated_ae_eq_rconvQ (rationalGLOne F π.n) μ f (T v)]
      with y h1 h2
    rw [h1, h2]
    obtain ⟨x, rfl⟩ := mk_surjective (rationalGLOne F π.n) y
    rw [ffT_symm_mk, rconvQ_mk]
    exact GPS.lift_coe _ χ Fc x
  have hΦS : genL A hA (tw π A hA) ⟨Φ, hΦt⟩ ∈ sub π A hA S := by
    rw [tr_injective A hA π.pos μ hμ hTΦ]
    exact hu
  -- `Φ` is a vector of `π`
  have hcl : genL A hA (tw π A hA) ⟨Φ, hΦt⟩ ∈ (Tφ π A hA hφ₀).topologicalClosure :=
    space_le_closure π A hA hφ₀ (sub_le_space π A hA S hΦS)
  have hΦv : Φ ∈ π.vectors := by
    rw [← π.generates φ₀ hφ₀]
    exact generated_of_mem_closure π A hA hφ₀ hΦ hΦt hΦc hcl
  have hgenΦ : gen π A hA Φ hΦv ∈ sub π A hA S := hΦS
  -- everything is in `S`
  have hTS : (Tφ π A hA hΦv).topologicalClosure ≤ sub π A hA S :=
    Submodule.topologicalClosure_minimal _ (Tφ_le_sub π A hA hst hΦv hgenΦ) hScl
  have hall : space π A hA ≤ sub π A hA S := (space_le_closure π A hA hΦv).trans hTS
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨h, hx⟩ := (mem_sub π A hA).1 (hall (show space π A hA from x).2)
  exact hx

/-- **`globalRep π A hA` is topologically irreducible** (`n ≥ 2`). -/
theorem globalRep_irred (hn : 2 ≤ π.n) : (globalRep π A hA).Irred := by
  refine ⟨?_, fun S hS hst => ?_⟩
  · obtain ⟨φ₀, hφ₀⟩ := π.nonempty
    refine ⟨⟨(⟨gen π A hA φ₀ hφ₀, span_le_space π A hA (gen_mem_span π A hA hφ₀)⟩ : space π A hA), 0, ?_⟩⟩
    intro h
    exact SatJoin.gen_ne_zero π A hA hφ₀ (congrArg Subtype.val h)
  · by_cases h : S = ⊥
    · exact Or.inl h
    · exact Or.inr (eq_top_of_ne_bot π A hA hn hS hst h)

/-- **`globalRep π A hA` is OpenAI's `Atlas.Cusp`** (`n ≥ 2`). -/
theorem globalRep_cusp (hn : 2 ≤ π.n) : A.Cusp (globalRep π A hA) :=
  cusp_of_irred' π A hA (globalRep_irred π A hA hn)

end Main

/-- **Every gln cuspidal representation of rank `≥ 2` gives OpenAI's `Atlas.Cusp`, for every `C` and every sound
atlas.** -/
theorem globalRep_cusp_of :
    ∀ (π : CuspidalRep F), 2 ≤ π.n → ∀ (C : Completions F) (A : Atlas C π.n) (hA : A.Sound),
      A.Cusp (globalRep π A hA) :=
  fun π hn _ A hA => globalRep_cusp π A hA hn

end RH.CuspBridge.Irred

end

#print axioms RH.CuspBridge.Irred.lift_bsd
#print axioms RH.CuspBridge.Irred.twist_center
#print axioms RH.CuspBridge.Irred.tr_central_of
#print axioms RH.CuspBridge.Irred.eq_top_of_ne_bot
#print axioms RH.CuspBridge.Irred.globalRep_irred
#print axioms RH.CuspBridge.Irred.globalRep_cusp
#print axioms RH.CuspBridge.Irred.globalRep_cusp_of
