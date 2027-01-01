import Vendor.Whole.Jan01.CuspBridge.Cusp

/-!
# The cusp bridge, part B4 (the twist, second piece): OpenAI's idèle norm `A.norm`

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4, the `spectral` field of OpenAI's
`Atlas.Cusp`).

OpenAI's `Atlas.Sound.total` defines `A.norm g = ∏ᶠ v, ‖det g_v‖ ^ A.degree v`, with the degrees fixed by `Sound.uniformizer`
(`‖ϖ_v‖ ^ degree = q_v⁻¹`) and `Sound.range` (degree `1` with real range, or `2` with the axis onto `ℂ`).

What is proved here, for every number field `F`, `C : Completions F`, `A : Atlas C n` with `A.Sound`, with no hypothesis:
* `anorm_mul`, `anorm_one`, `anorm_pos`: `A.norm` is a positive homomorphism `MGL n (Adeles C) → ℝ_{>0}`.
* `expo_mul_degree`: at a finite place, the degree is the reciprocal of part B1's exponent `expo C v`, so
  `‖C.emb v x‖ ^ degree = ‖x‖_v`, Mathlib's normalised absolute value (`norm_emb_pow_degree`).
* `degree_eq_mult`: at an infinite place, `A.degree w = w.mult` (1 real, 2 complex).
* `norm_rational`: **the product formula**, `A.norm (A.rational γ) = 1` for `γ ∈ GL_n(F)` (from Mathlib's
  `NumberField.prod_abs_eq_one`).
* `norm_scalar`: on OpenAI's split scalars, `A.norm z = a ^ (n · [F : ℚ])` when `A.Scalar z a`, `a > 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-! ## 1. Multiplicativity -/

section Mult

variable (A : Atlas C n)

lemma localNorm_mul (v : Place F) (g h : MGL n (C.K v)) :
    A.localNorm v (g * h) = A.localNorm v g * A.localNorm v h := by
  simp only [Atlas.localNorm, Units.val_mul, Matrix.det_mul, norm_mul, mul_pow]

lemma det_ne_zero {K : Type} [Field K] (g : MGL n K) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma localNorm_pos (v : Place F) (g : MGL n (C.K v)) : 0 < A.localNorm v g := by
  unfold Atlas.localNorm
  have := det_ne_zero g
  positivity

/-- **`A.norm` is multiplicative.** -/
theorem anorm_mul (hA : A.Sound) (g h : MGL n (Adeles C)) : A.norm (g * h) = A.norm g * A.norm h := by
  rw [(hA.total _).2, (hA.total g).2, (hA.total h).2,
    ← finprod_mul_distrib (hA.total g).1 (hA.total h).1]
  exact finprod_congr fun v => by rw [map_mul, localNorm_mul]

/-- **`A.norm` is positive.** -/
theorem anorm_pos (hA : A.Sound) (g : MGL n (Adeles C)) : 0 < A.norm g := by
  rw [(hA.total g).2, finprod_eq_prod _ (hA.total g).1]
  exact Finset.prod_pos fun v _ => localNorm_pos A v _

theorem anorm_one (hA : A.Sound) : A.norm 1 = 1 := by
  have h := anorm_mul A hA 1 1
  rw [mul_one] at h
  have hp := anorm_pos A hA 1
  exact (mul_eq_left₀ hp.ne').1 h.symm

end Mult

/-! ## 2. Splitting a product over all places -/

lemma finprod_place {M : Type} [CommMonoid M] (f : Place F → M) (hf : (mulSupport f).Finite) :
    ∏ᶠ v, f v = (∏ᶠ v : FinPlace F, f (Place.finite v)) * ∏ w : InfinitePlace F, f (Place.infinite w) := by
  have huniv : (univ : Set (Place F)) = range Place.finite ∪ range Place.infinite := by
    ext v; cases v <;> simp
  have hdisj : Disjoint (range (Place.finite : FinPlace F → Place F)) (range Place.infinite) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb
  rw [← finprod_mem_univ, huniv, finprod_mem_union' hdisj (hf.subset inter_subset_right)
    (hf.subset inter_subset_right), finprod_mem_range (fun a b h => Place.finite.inj h),
    finprod_mem_range (fun a b h => Place.infinite.inj h),
    finprod_eq_prod_of_fintype (fun w : InfinitePlace F => f (Place.infinite w))]

/-! ## 3. The degrees -/

section Degrees

variable (A : Atlas C n)

lemma norm_adic_le_inv (v : FinPlace F) (y : v.adicCompletion F) (hy0 : y ≠ 0) (hy : ‖y‖ < 1) :
    ‖y‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hv0 : Valued.v y ≠ 0 := by simpa using hy0
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv0] at hy ⊢
  push_cast at hy ⊢
  set k : ℤ := (WithZero.unzero hv0).toAdd
  have hk : k < 0 := by
    have : (Ideal.absNorm v.asIdeal : ℝ) ^ k < (Ideal.absNorm v.asIdeal : ℝ) ^ (0 : ℤ) := by
      rwa [zpow_zero]
    exact (zpow_lt_zpow_iff_right₀ hN).1 this
  calc (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ hN.le (by omega)
    _ = _ := zpow_neg_one _

lemma exists_norm_eq_inv (v : FinPlace F) :
    ∃ x : F, ‖FinitePlace.embedding v x‖ = ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  refine ⟨π, ?_⟩
  have hv0 : v.valuation F π ≠ 0 := by rw [hπ]; exact WithZero.exp_ne_zero
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hv0]
  have hu : WithZero.unzero hv0 = Multiplicative.ofAdd (-1 : ℤ) := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, hπ]
    rfl
  rw [hu, toAdd_ofAdd]; push_cast; exact zpow_neg_one _

/-- At a finite place OpenAI's degree is the reciprocal of part B1's exponent. -/
theorem expo_mul_degree (hA : A.Sound) (v : FinPlace F) : expo C v * A.degree (Place.finite v) = 1 := by
  obtain ⟨ϖ, h0, h1, hq, hmax⟩ := hA.uniformizer v
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  set N : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hNdef
  have he := expo_pos C v
  set e := expo C v
  have hNi0 : 0 < N⁻¹ := inv_pos.2 (by linarith)
  have hNi1 : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  -- `‖ϖ‖ = N⁻¹ ^ e`
  have hϖ : ‖ϖ‖ = N⁻¹ ^ e := by
    apply le_antisymm
    · have hy : ‖finEquiv C v ϖ‖ < 1 := by
        by_contra hc
        push Not at hc
        have : 1 ≤ ‖finEquiv C v ϖ‖ ^ e := Real.one_le_rpow hc he.le
        rw [← norm_finEquiv] at this
        linarith
      have hy0 : finEquiv C v ϖ ≠ 0 := by
        intro h; rw [(finEquiv C v).map_eq_zero_iff] at h; rw [h, norm_zero] at h0; exact lt_irrefl _ h0
      rw [norm_finEquiv C v ϖ]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_adic_le_inv v _ hy0 hy) he.le
    · obtain ⟨x, hx⟩ := exists_norm_eq_inv v
      have hlt : ‖C.emb (Place.finite v) x‖ < 1 := by
        rw [norm_emb_fin, hx]
        exact Real.rpow_lt_one hNi0.le hNi1 he
      have := hmax _ hlt
      rwa [norm_emb_fin, hx] at this
  rw [hϖ, ← Real.rpow_natCast, ← Real.rpow_mul hNi0.le] at hq
  have hq' : N⁻¹ ^ (e * (A.degree (Place.finite v) : ℝ)) = N⁻¹ ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact hq
  have hlog := congrArg Real.log hq'
  rw [Real.log_rpow hNi0, Real.log_rpow hNi0, one_mul] at hlog
  have hl : Real.log N⁻¹ ≠ 0 := (Real.log_neg hNi0 hNi1).ne
  exact mul_right_cancel₀ hl (hlog.trans (one_mul _).symm)

/-- OpenAI's normalised absolute value at a finite place is Mathlib's. -/
theorem norm_emb_pow_degree (hA : A.Sound) (v : FinPlace F) (x : F) :
    ‖C.emb (Place.finite v) x‖ ^ A.degree (Place.finite v) = ‖FinitePlace.embedding v x‖ := by
  rw [norm_emb_fin, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), expo_mul_degree A hA v,
    Real.rpow_one]

/-- At an infinite place OpenAI's degree is the multiplicity `w.mult`. -/
theorem degree_eq_mult (hA : A.Sound) (w : InfinitePlace F) : A.degree (Place.infinite w) = w.mult := by
  have hinj := (A.axis w).injective
  rcases hA.range w with ⟨h1, hr⟩ | ⟨h2, hs⟩
  · rw [h1, InfinitePlace.mult]
    split_ifs with hw
    · rfl
    · exfalso
      have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
      set y : C.K w := (infEquiv C w).symm ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).symm Complex.I)
      have hy : y * y + 1 = 0 := by
        apply ((infEquiv C w).trans (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)).injective
        rw [map_add, map_mul, map_one, map_zero]
        simp only [y, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, Complex.I_mul_I]
        ring
      obtain ⟨r, hr'⟩ : A.axis w y ∈ Set.range Complex.ofReal := hr ▸ Set.mem_range_self y
      have := congrArg (fun z => (A.axis w z).re) hy
      simp only [map_add, map_mul, map_one, map_zero, ← hr'] at this
      simp at this
      nlinarith [sq_nonneg r]
  · rw [h2, InfinitePlace.mult]
    split_ifs with hw
    · exfalso
      obtain ⟨y, hy⟩ := hs Complex.I
      have hy2 : y * y + 1 = 0 := hinj (by simp [hy])
      have := congrArg ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).toRingHom.comp
        (infEquiv C w).toRingHom) hy2
      simp only [RingHom.comp_apply, map_add, map_mul, map_one, map_zero] at this
      nlinarith [sq_nonneg ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).toRingHom
        ((infEquiv C w).toRingHom y))]
    · rfl

end Degrees

/-! ## 4. The product formula -/

section Rational

variable (A : Atlas C n)

lemma det_project_rational (hA : A.Sound) (v : Place F) (γ : MGL n F) :
    (Atlas.projectMatrix C v (A.rational γ)).val.det = C.emb v γ.val.det := by
  have : (Atlas.projectMatrix C v (A.rational γ)).val =
      ((RestrictedProduct.evalRingHom (fun v : Place F => C.K v) v).comp A.diag).mapMatrix γ.val := rfl
  rw [this, ← RingHom.map_det, RingHom.comp_apply]
  exact hA.diagonal _ v

/-- **The product formula for OpenAI's norm: `A.norm` is `1` on `GL_n(F)`.** -/
theorem norm_rational (hA : A.Sound) (γ : MGL n F) : A.norm (A.rational γ) = 1 := by
  set d := γ.val.det
  have hd : d ≠ 0 := det_ne_zero γ
  rw [(hA.total _).2, finprod_place _ (hA.total _).1]
  simp only [Atlas.localNorm, det_project_rational A hA, norm_emb_pow_degree A hA, degree_eq_mult A hA,
    C.archNorm]
  have hfin : ∏ᶠ v : FinPlace F, ‖FinitePlace.embedding v d‖ = ∏ᶠ w : FinitePlace F, w d := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    rfl
  rw [hfin, mul_comm]
  exact prod_abs_eq_one hd

end Rational

/-! ## 5. The split scalars -/

section Scalar

variable (A : Atlas C n)

lemma norm_axis (hA : A.Sound) (w : InfinitePlace F) (y : C.K w) : ‖A.axis w y‖ = ‖y‖ :=
  (AddMonoidHomClass.isometry_iff_norm (A.axis w)).1 (hA.axis w) y

/-- **On OpenAI's split scalars, `A.norm z = a ^ (n · [F : ℚ])`.** -/
theorem norm_scalar (hA : A.Sound) (hn : 0 < n) {z : MGL n (Adeles C)} {a : ℝ} (ha : 0 < a)
    (hz : A.Scalar z a) : A.norm z = a ^ (n * Module.finrank ℚ F) := by
  set i₀ : Fin n := ⟨0, hn⟩
  rw [(hA.total _).2, finprod_place _ (hA.total _).1]
  have hfin : ∀ v : FinPlace F, A.localNorm (Place.finite v) (Atlas.projectMatrix C (Place.finite v) z) = 1 :=
    fun v => by rw [hz.1 v]; simp [Atlas.localNorm]
  have hinf : ∀ w : InfinitePlace F,
      A.localNorm (Place.infinite w) (Atlas.projectMatrix C (Place.infinite w) z) = a ^ (n * w.mult) := by
    intro w
    have hval : (Atlas.projectMatrix C (Place.infinite w) z).val =
        Matrix.diagonal fun _ => z.val i₀ i₀ (Place.infinite w) := by
      ext i j
      have := congrArg (fun x : Adeles C => x (Place.infinite w)) (scalar_of_Scalar A hA hz i₀ i j)
      change z.val i j (Place.infinite w) = _
      rw [this, Matrix.diagonal_apply]
      split_ifs <;> rfl
    have hnorm : ‖z.val i₀ i₀ (Place.infinite w)‖ = a := by
      have h := hz.2 w i₀ i₀
      rw [if_pos rfl] at h
      rw [← norm_axis A hA w]
      change ‖A.axis w ((Atlas.projectMatrix C (Place.infinite w) z) i₀ i₀)‖ = a
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    rw [Atlas.localNorm, hval, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_pow, hnorm, degree_eq_mult A hA, ← pow_mul]
  simp only [hfin, finprod_one, one_mul, hinf]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, InfinitePlace.sum_mult_eq]

end Scalar

end RH.CuspBridge

#print axioms RH.CuspBridge.anorm_mul
#print axioms RH.CuspBridge.anorm_pos
#print axioms RH.CuspBridge.expo_mul_degree
#print axioms RH.CuspBridge.norm_emb_pow_degree
#print axioms RH.CuspBridge.degree_eq_mult
#print axioms RH.CuspBridge.norm_rational
#print axioms RH.CuspBridge.norm_scalar
