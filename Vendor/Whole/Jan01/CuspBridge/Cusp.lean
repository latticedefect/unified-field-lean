import Vendor.Whole.Jan01.CuspBridge.Adeles

/-!
# The cusp bridge, part B4 (first steps): gln's cuspidal representations seen from OpenAI's quotient

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

What is proved here, for every number field `F`, with no hypothesis:
* **Central characters of gln's cusp forms are unitary.** For `φ` with `IsCuspForm φ` and a scalar `z : (Ad F)ˣ` with
  `φ (blockScalarDiagonal n z * g) = c * φ g` for all `g`: `c` is unique (`char_unique`), multiplicative in `z`
  (`char_mul`, `char_pow`), and `‖c‖ = 1` (`norm_char_eq_one`, from `bdd` and `ne`).
* **One central character per representation.** All vectors of a gln `π : CuspidalRep F` share it (`char_common`, from
  `generates`).
* **Right translates stay in the representation** (`translate_mem`): `φ ∈ π.vectors → (g ↦ φ (g * h)) ∈ π.vectors`.
And for `C : Completions F`, `A : Atlas C n` with `A.Sound`:
* **OpenAI's split scalars are scalars** (`scalar_of_Scalar`), and **OpenAI's centre goes into gln's**
  (`glEquiv_center`): `g ∈ A.center → glEquiv C n g ∈ RationalTimesCentre F n`.

Not proved here (see the report of 2027-01-01): the Hilbert representation `Global C n` built from `π` and its fields
`Cusp.unitary`, `Cusp.irred`, `Cusp.spectral`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-! ## 1. Central characters -/

lemma bsd_val (z : (Ad F)ˣ) :
    ((blockScalarDiagonal n z : G F n) : Matrix (Fin n) (Fin n) (Ad F)) =
      Matrix.diagonal fun _ => (z : Ad F) := by
  change Matrix.diagonal _ = _
  congr 1
  funext a
  simp [a.isLt]

lemma bsd_mul (z w : (Ad F)ˣ) :
    (blockScalarDiagonal n (z * w) : G F n) = blockScalarDiagonal n z * blockScalarDiagonal n w := by
  refine Units.ext ?_
  rw [Units.val_mul, bsd_val, bsd_val, bsd_val, Matrix.diagonal_mul_diagonal]
  rfl

lemma bsd_one : (blockScalarDiagonal n (1 : (Ad F)ˣ) : G F n) = 1 := by
  refine Units.ext ?_
  rw [bsd_val, Units.val_one, Units.val_one, Matrix.diagonal_one]

lemma exists_ne_zero {φ : G F n → ℂ} (hφ : IsCuspForm φ) : ∃ g, φ g ≠ 0 := by
  by_contra h
  push Not at h
  exact hφ.ne (funext h)

lemma char_unique {φ : G F n → ℂ} (hφ : IsCuspForm φ) {z : (Ad F)ˣ} {c c' : ℂ}
    (hc : ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g)
    (hc' : ∀ g, φ (blockScalarDiagonal n z * g) = c' * φ g) : c = c' := by
  obtain ⟨g, hg⟩ := exists_ne_zero hφ
  exact mul_right_cancel₀ hg ((hc g).symm.trans (hc' g))

lemma char_mul {φ : G F n → ℂ} {z w : (Ad F)ˣ} {c d : ℂ}
    (hc : ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g)
    (hd : ∀ g, φ (blockScalarDiagonal n w * g) = d * φ g) :
    ∀ g, φ (blockScalarDiagonal n (z * w) * g) = (c * d) * φ g := fun g => by
  rw [bsd_mul, mul_assoc, hc, hd, mul_assoc]

lemma char_pow {φ : G F n → ℂ} {z : (Ad F)ˣ} {c : ℂ}
    (hc : ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) (k : ℕ) :
    ∀ g, φ (blockScalarDiagonal n (z ^ k) * g) = c ^ k * φ g := by
  induction k with
  | zero => intro g; rw [pow_zero, pow_zero, bsd_one, one_mul, one_mul]
  | succ k ih =>
    intro g
    rw [pow_succ, pow_succ]
    exact char_mul ih hc g

lemma norm_char_le_one {φ : G F n → ℂ} (hφ : IsCuspForm φ) {z : (Ad F)ˣ} {c : ℂ}
    (hc : ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) : ‖c‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_ne_zero hφ
  obtain ⟨B, hB⟩ := hφ.bdd
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖φ g‖ := norm_pos_iff.2 hg
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop (B / ‖φ g‖)).exists
  have h1 := hB (blockScalarDiagonal n (z ^ k) * g)
  rw [char_pow hc k g, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-- **Central characters are unitary.** -/
lemma norm_char_eq_one {φ : G F n → ℂ} (hφ : IsCuspForm φ) {z : (Ad F)ˣ} {c : ℂ}
    (hc : ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) : ‖c‖ = 1 := by
  obtain ⟨d, hd⟩ := hφ.cen z⁻¹
  have hcd : c * d = 1 := by
    have h := char_mul hc hd
    rw [mul_inv_cancel] at h
    exact char_unique hφ h (fun g => by rw [bsd_one, one_mul, one_mul])
  have h1 := norm_char_le_one hφ hc
  have h2 := norm_char_le_one hφ hd
  have h3 : ‖c‖ * ‖d‖ = 1 := by rw [← norm_mul, hcd, norm_one]
  nlinarith [norm_nonneg c, norm_nonneg d]

/-! ## 2. Translates and the common central character -/

/-- Right translates of cusp forms are cusp forms. -/
lemma isCuspForm_translate {φ : G F n → ℂ} (hφ : IsCuspForm φ) (h : G F n) :
    IsCuspForm fun g => φ (g * h) where
  cont := hφ.cont.comp (continuous_id.mul continuous_const)
  inv γ g := by simp only [mul_assoc]; exact hφ.inv γ (g * h)
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c, fun g => by simp only [mul_assoc]; exact hc (g * h)⟩
  bdd := by
    obtain ⟨B, hB⟩ := hφ.bdd
    exact ⟨B, fun g => hB _⟩
  cusp i h0 hn μ _ D hD g := by
    simp only [mul_assoc]
    exact hφ.cusp i h0 hn μ D hD (g * h)
  ne := by
    obtain ⟨g, hg⟩ := exists_ne_zero hφ
    intro h'
    have := congrFun h' (g * h⁻¹)
    simp only [inv_mul_cancel_right, Pi.zero_apply] at this
    exact hg this

/-- All vectors of a gln cuspidal representation have the central character of any one of them. -/
lemma char_common (π : CuspidalRep F) {φ ψ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (hψ : ψ ∈ π.vectors)
    {z : (Ad F)ˣ} {c : ℂ} (hc : ∀ g, φ (blockScalarDiagonal π.n z * g) = c * φ g) :
    ∀ g, ψ (blockScalarDiagonal π.n z * g) = c * ψ g := by
  rw [← π.generates φ hφ] at hψ
  exact hψ.2.1 z c hc

lemma isCuspForm_of_mem (π : CuspidalRep F) {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : IsCuspForm φ := by
  have h := hφ
  rw [← π.generates φ hφ] at h
  exact h.1

/-- **gln's cuspidal representations are closed under right translation.** -/
theorem translate_mem (π : CuspidalRep F) {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) (h : G F π.n) :
    (fun g => φ (g * h)) ∈ π.vectors := by
  rw [← π.generates φ hφ]
  refine ⟨isCuspForm_translate (isCuspForm_of_mem π hφ) h, fun z c hc g => ?_, fun μ _ δ hδ => ?_⟩
  · simp only [mul_assoc]; exact hc (g * h)
  · refine ⟨fun g => φ (g * h), Submodule.subset_span ⟨h, rfl⟩, ?_⟩
    simpa using hδ

/-! ## 3. OpenAI's centre inside gln's -/

variable {C : Completions F}

/-- OpenAI's split scalars are scalar matrices. -/
lemma scalar_of_Scalar (A : Atlas C n) (hA : A.Sound) {z : MGL n (Adeles C)} {a : ℝ}
    (hz : A.Scalar z a) (i₀ : Fin n) (i j : Fin n) :
    z.val i j = if i = j then z.val i₀ i₀ else 0 := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  rcases v with v | w
  · have h := congrArg (fun m : MGL n (C.K (Place.finite v)) => m.val) (hz.1 v)
    have hij : z.val i j (Place.finite v) = (1 : Matrix (Fin n) (Fin n) _) i j := congrFun (congrFun h i) j
    have h00 : z.val i₀ i₀ (Place.finite v) = (1 : Matrix (Fin n) (Fin n) _) i₀ i₀ :=
      congrFun (congrFun h i₀) i₀
    rw [hij, Matrix.one_apply]
    split_ifs with hh
    · change (1 : C.K (Place.finite v)) = z.val i₀ i₀ (Place.finite v)
      rw [h00, Matrix.one_apply_eq]
    · rfl
  · have hinj := (hA.axis w).injective
    have hij : A.axis w (z.val i j (Place.infinite w)) = if i = j then (a : ℂ) else 0 := by
      have h : A.axis w (z.val i j (Place.infinite w)) = ((if i = j then a else 0 : ℝ) : ℂ) := hz.2 w i j
      rw [h]; split_ifs <;> simp
    have h00 : A.axis w (z.val i₀ i₀ (Place.infinite w)) = (a : ℂ) := by
      have h : A.axis w (z.val i₀ i₀ (Place.infinite w)) = ((if i₀ = i₀ then a else 0 : ℝ) : ℂ) :=
        hz.2 w i₀ i₀
      rw [h, if_pos rfl]
    apply hinj
    split_ifs with hh
    · change A.axis w (z.val i j (Place.infinite w)) = A.axis w (z.val i₀ i₀ (Place.infinite w))
      rw [hij, h00, if_pos hh]
    · change A.axis w (z.val i j (Place.infinite w)) = A.axis w 0
      rw [hij, if_neg hh, map_zero]

/-- A matrix of the form `s • 1` that is invertible is a scalar unit. -/
lemma eq_scalar_of_forall {R : Type} [CommRing R] (z : GL (Fin n) R) (i₀ : Fin n)
    (hz : ∀ i j, z.val i j = if i = j then z.val i₀ i₀ else 0) :
    ∃ u : Rˣ, z = Matrix.GeneralLinearGroup.scalar (Fin n) u := by
  have hval : z.val = Matrix.diagonal fun _ => z.val i₀ i₀ := by
    ext i j; rw [hz, Matrix.diagonal_apply]
  have hunit : z.val i₀ i₀ * (z⁻¹).val i₀ i₀ = 1 := by
    have h := congrFun (congrFun (Units.mul_inv z) i₀) i₀
    rw [hval, Matrix.diagonal_mul, Matrix.one_apply_eq] at h
    exact h
  refine ⟨⟨z.val i₀ i₀, (z⁻¹).val i₀ i₀, hunit, by rw [mul_comm]; exact hunit⟩, Units.ext ?_⟩
  refine hval.trans ?_
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

/-- **OpenAI's centre (rational points times split centre) goes into gln's `RationalTimesCentre`.** -/
theorem glEquiv_center (A : Atlas C n) (hA : A.Sound) {g : MGL n (Adeles C)} (hg : g ∈ A.center) :
    glEquiv C n g ∈ RationalTimesCentre F n := by
  obtain ⟨γ, z, a, -, hz, rfl⟩ := (hA.center g).1 hg
  rw [map_mul]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨γ, (glEquiv_rational C A hA γ).symm⟩)
    (Subgroup.mem_sup_right ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨u, hu⟩ := eq_scalar_of_forall (glEquiv C n z) ⟨0, hn⟩ fun i j => by
      rw [glEquiv_apply, glEquiv_apply, scalar_of_Scalar A hA hz ⟨0, hn⟩ i j]
      split_ifs <;> simp
    exact ⟨u, hu.symm⟩

end RH.CuspBridge

#print axioms RH.CuspBridge.norm_char_eq_one
#print axioms RH.CuspBridge.char_common
#print axioms RH.CuspBridge.translate_mem
#print axioms RH.CuspBridge.scalar_of_Scalar
#print axioms RH.CuspBridge.glEquiv_center
