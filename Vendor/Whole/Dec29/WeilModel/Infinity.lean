import Vendor.Whole.Dec29.WeilModel.Setup
import Vendor.Whole.Dec29.WeilModel.ChartPoints

/-!
# The chart at infinity of the model of `W`: one point, of degree one

The chart at infinity of `model W` is `Spec B`, `B` the integral closure of `R = k[x⁻¹]` in the function field `L` of
`W`. Its points where `x⁻¹` vanishes lie over the prime `p = (x⁻¹)` of `R`. The Riemann–Roch development's element
`z = y/x²` (`WeierstrassCurve.Affine.Chart.infinityZ`) satisfies, with `s = x⁻¹`,

`z (z + a₁ s + a₃ s²) = s (1 + a₂ s + a₄ s² + a₆ s³)`  (`infinityZ_equation`, every characteristic).

So at every prime `P` of `B` over `p`: `z ∈ P`, hence `s · (unit) ∈ P²`, hence `s ∈ P²` (`P²` is `P`-primary): the
ramification index is at least `2`. The fundamental identity `Σ e f = [L : k(s)] = 2` (`Ideal.sum_ramification_inertia`)
then leaves exactly one prime `P∞` over `p`, with `e = 2` and residue degree `f = 1`.

* **`primesOver_eq_singleton`**: the primes of `B` over `(x⁻¹)` are one prime `P∞`, and `B / P∞` is `k`;
* **`infPoints_unique`**: for every field `E` over `k` there is exactly one `k`-algebra map `B → E` killing `x⁻¹`;
  **`natCard_infPoints`**: `#{ψ : B →ₐ[k] E // ψ x⁻¹ = 0} = 1`. This is the point at infinity of `W`.

The argument uses no hypothesis on the characteristic: `infinityZ_equation` holds over every field.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial IntermediateField AlgebraicCurve AlgebraicCurve.CurveModel
open scoped IntermediateField AlgebraicCurve.CurveModel IntermediateField.algebraAdjoinAdjoin

namespace RH.WeilModel

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-- `x⁻¹` in the function field. -/
abbrev sInf : FF W := (xFF W)⁻¹

/-- `R = k[x⁻¹]`. -/
abbrev RInf : Subalgebra k (FF W) := Algebra.adjoin k ({sInf W} : Set (FF W))

/-- `B`, the integral closure of `k[x⁻¹]` in the function field: the ring of the chart at infinity. -/
abbrev BInf : Subalgebra k (FF W) := chartRing k ({sInf W} : Set (FF W))

theorem transcendental_sInf : Transcendental k (sInf W) :=
  fun h => transcendental_xFF W (IsAlgebraic.inv_iff.mp h)

instance finiteDimensional_sInf : FiniteDimensional k⟮sInf W⟯ (FF W) := (CurveModel.finiteDimensional_adjoin_towerGenerator k).2

instance isSeparable_sInf [W.IsElliptic] : Algebra.IsSeparable k⟮sInf W⟯ (FF W) := by
  rw [show k⟮sInf W⟯ = k⟮xFF W⟯ from CurveModel.adjoin_simple_inv_eq k _]
  infer_instance

/-- `x⁻¹ ∈ k[x⁻¹]`. -/
def uR : RInf W := ⟨sInf W, Algebra.self_mem_adjoin_singleton k _⟩

theorem algebraMap_uR : algebraMap (RInf W) (BInf W) (uR W) = tInvChart k (xFF W) := rfl

theorem tInvChart_ne_zero : tInvChart k (xFF W) ≠ 0 := fun h =>
  inv_ne_zero (Fact.out : xFF W ≠ 0) (congrArg Subtype.val h)

/-- `k[X] ≃ k[x⁻¹]`, `X ↦ x⁻¹`. -/
def polyEquiv : k[X] ≃ₐ[k] RInf W :=
  AlgEquiv.ofBijective (aevalAdjoin k (sInf W))
    ⟨fun _ _ h => transcendental_iff_injective.mp (transcendental_sInf W) (congrArg Subtype.val h),
      aevalAdjoin_surjective k _⟩

theorem polyEquiv_X : polyEquiv W X = uR W := Subtype.ext (aeval_X _)

/-- The prime `p = (x⁻¹)` of `k[x⁻¹]`. -/
abbrev pInf : Ideal (RInf W) := Ideal.span {uR W}

theorem pInf_eq_map : pInf W = Ideal.map (polyEquiv W : k[X] ≃+* RInf W) (Ideal.span {X}) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun r => Ideal.span {r}) (polyEquiv_X W).symm

instance pInf_isMaximal : (pInf W).IsMaximal := by
  have : (Ideal.span {(X : k[X])}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  rw [pInf_eq_map]
  exact Ideal.map_isMaximal_of_equiv _

theorem pInf_ne_bot : pInf W ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact fun h => tInvChart_ne_zero W (by rw [← algebraMap_uR, h, map_zero])

/-- Every element of `k[x⁻¹]` is a constant modulo `x⁻¹`. -/
theorem exists_sub_mem_pInf (r : RInf W) : ∃ c : k, r - algebraMap k (RInf W) c ∈ pInf W := by
  obtain ⟨f, rfl⟩ := (polyEquiv W).surjective r
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  refine ⟨f.coeff 0, Ideal.mem_span_singleton'.mpr ⟨polyEquiv W g, ?_⟩⟩
  rw [mul_comm, ← polyEquiv_X, ← map_mul, ← hg, map_sub, ← algebraMap_eq, AlgEquiv.commutes]

/-- `[L : k(x)] = 2`. -/
theorem finrank_xFF : Module.finrank k⟮xFF W⟯ (FF W) = 2 := by
  let e := RatFunc.algEquivOfTranscendental (xFF W) (transcendental_xFF W)
  have h : Module.finrank (RatFunc k) (FF W) = Module.finrank k⟮xFF W⟯ (FF W) :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl (FF W)) (RingHom.ext fun u =>
      CurveModel.coe_algEquivOfTranscendental_towerGenerator k (L := FF W) u)
  rw [← h, Module.finrank_eq_card_basis (W.toAffine.basisRatFunc (FF W)), Fintype.card_fin]

section Elliptic

variable [W.IsElliptic]

instance isDedekindDomain_BInf : IsDedekindDomain (BInf W) := IsIntegralClosure.isDedekindDomain (RInf W) k⟮sInf W⟯ (FF W) _

instance finite_BInf : Module.Finite (RInf W) (BInf W) := IsIntegralClosure.finite (RInf W) k⟮sInf W⟯ (FF W) _

instance isFractionRing_BInf : IsFractionRing (BInf W) (FF W) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (RInf W) k⟮sInf W⟯ (FF W) _

instance isTorsionFree_BInf : Module.IsTorsionFree (RInf W) (BInf W) := IsIntegralClosure.isTorsionFree (RInf W) (FF W)

omit [W.IsElliptic] in
/-- `[L : k(x⁻¹)] = 2`. -/
theorem finrank_sInf : Module.finrank k⟮sInf W⟯ (FF W) = 2 := by
  rw [show k⟮sInf W⟯ = k⟮xFF W⟯ from CurveModel.adjoin_simple_inv_eq k _]
  exact finrank_xFF W

/-- **The fundamental identity at `x = ∞`**: `Σ_{P ∣ (x⁻¹)} e_P f_P = 2`. -/
theorem sum_ramification_inertia_inf :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (pInf W) (BInf W),
      (pInf W).ramificationIdx' P * (pInf W).inertiaDeg' P = 2 := by
  rw [Ideal.sum_ramification_inertia (BInf W) k⟮sInf W⟯ (FF W) (pInf_ne_bot W), finrank_sInf]

end Elliptic

/-! ### The element `z = y/x²` and the ramification at infinity -/

/-- `z = y / x²`, the Riemann–Roch development's `infinityZ`. -/
abbrev zInf : FF W := WeierstrassCurve.Affine.Chart.infinityZ W.toAffine (FF W)

theorem tK_eq : FunctionField.Chart.tK k (FF W) = sInf W := by
  simp [FunctionField.Chart.tK, FunctionField.Chart.tRatFunc, xFF_eq]

/-- **`z (z + a₁ s + a₃ s²) = s (1 + a₂ s + a₄ s² + a₆ s³)`**, `s = x⁻¹` (`infinityZ_equation`). -/
theorem zInf_equation :
    zInf W * (zInf W + algebraMap k (FF W) W.a₁ * sInf W + algebraMap k (FF W) W.a₃ * sInf W ^ 2) =
      sInf W * (1 + algebraMap k (FF W) W.a₂ * sInf W + algebraMap k (FF W) W.a₄ * sInf W ^ 2 +
        algebraMap k (FF W) W.a₆ * sInf W ^ 3) := by
  have h := WeierstrassCurve.Affine.Chart.infinityZ_equation W.toAffine (FF W)
  rw [tK_eq] at h
  linear_combination h

/-- `z` is integral over `k[x⁻¹]`. -/
theorem zInf_mem : zInf W ∈ BInf W := by
  rw [mem_chartRing_iff]
  refine ⟨X ^ 2 + Polynomial.C (algebraMap k (RInf W) W.a₁ * uR W + algebraMap k (RInf W) W.a₃ * uR W ^ 2) * X +
      Polynomial.C (-(uR W * (1 + algebraMap k (RInf W) W.a₂ * uR W + algebraMap k (RInf W) W.a₄ * uR W ^ 2 +
        algebraMap k (RInf W) W.a₆ * uR W ^ 3))), (isMonicOfDegree_add_add_two _ _).monic, ?_⟩
  have h1 : ∀ c : k, algebraMap (RInf W) (FF W) (algebraMap k (RInf W) c) = algebraMap k (FF W) c :=
    fun c => (IsScalarTower.algebraMap_apply k (RInf W) (FF W) c).symm
  have h2 : algebraMap (RInf W) (FF W) (uR W) = sInf W := rfl
  rw [eval₂_add, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C]
  simp only [map_add, map_mul, map_pow, map_neg, map_one, h1, h2]
  linear_combination zInf_equation W

/-- `z` in the ring of the chart at infinity. -/
def zB : BInf W := ⟨zInf W, zInf_mem W⟩

/-- The identity of `zInf_equation` in `B`. -/
theorem zB_equation :
    zB W * (zB W + algebraMap k (BInf W) W.a₁ * tInvChart k (xFF W) +
        algebraMap k (BInf W) W.a₃ * tInvChart k (xFF W) ^ 2) =
      tInvChart k (xFF W) * (1 + algebraMap k (BInf W) W.a₂ * tInvChart k (xFF W) +
        algebraMap k (BInf W) W.a₄ * tInvChart k (xFF W) ^ 2 + algebraMap k (BInf W) W.a₆ * tInvChart k (xFF W) ^ 3) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
    Subalgebra.coe_one, coe_tInvChart]
  exact zInf_equation W

section Elliptic

variable [W.IsElliptic]

/-- **At every prime of `B` containing `x⁻¹`, `x⁻¹ ∈ P²`.** -/
theorem tInvChart_mem_sq (P : Ideal (BInf W)) [hP : P.IsPrime] (hu : tInvChart k (xFF W) ∈ P) :
    tInvChart k (xFF W) ∈ P ^ 2 := by
  set u := tInvChart k (xFF W)
  set a := algebraMap k (BInf W)
  set v := zB W + a W.a₁ * u + a W.a₃ * u ^ 2 with hv
  set w := 1 + a W.a₂ * u + a W.a₄ * u ^ 2 + a W.a₆ * u ^ 3 with hw
  have heq : zB W * v = u * w := zB_equation W
  have hu2 : u ^ 2 ∈ P := P.pow_mem_of_mem hu 2 two_pos
  have hz : zB W ∈ P := by
    rcases hP.mem_or_mem (show zB W * v ∈ P by rw [heq]; exact P.mul_mem_right _ hu) with h | h
    · exact h
    · have : zB W = v - (a W.a₁ * u + a W.a₃ * u ^ 2) := by rw [hv]; ring
      rw [this]
      exact P.sub_mem h (P.add_mem (P.mul_mem_left _ hu) (P.mul_mem_left _ hu2))
  have hvP : v ∈ P := P.add_mem (P.add_mem hz (P.mul_mem_left _ hu)) (P.mul_mem_left _ hu2)
  have hsq : u * w ∈ P ^ 2 := by
    rw [← heq, pow_two]
    exact Ideal.mul_mem_mul hz hvP
  have hwP : w ∉ P := by
    intro h
    have h1 : (1 : BInf W) = w - u * (a W.a₂ + a W.a₄ * u + a W.a₆ * u ^ 2) := by rw [hw]; ring
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (h1 ▸ P.sub_mem h (P.mul_mem_right _ hu)))
  have hP0 : P ≠ ⊥ := fun h => tInvChart_ne_zero W (by rw [h] at hu; exact (Ideal.mem_bot).mp hu)
  have hrad : (P ^ 2).radical = P := by rw [Ideal.radical_pow P two_ne_zero, hP.radical]
  have hprim : (P ^ 2).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact hP.isMaximal hP0)
  rcases (Ideal.isPrimary_iff.mp hprim).2 hsq with h | h
  · exact h
  · rw [hrad] at h
    exact absurd h hwP

omit [W.IsElliptic] in
theorem tInvChart_mem_of_liesOver (P : Ideal (BInf W)) [P.LiesOver (pInf W)] : tInvChart k (xFF W) ∈ P := by
  rw [← algebraMap_uR, ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def P (pInf W)]
  exact Ideal.mem_span_singleton_self _

/-- **Every prime of `B` over `(x⁻¹)` is ramified: `e ≥ 2`.** -/
theorem two_le_ramificationIdx (P : Ideal (BInf W)) [P.IsPrime] [P.LiesOver (pInf W)] :
    2 ≤ (pInf W).ramificationIdx' P := by
  have hu := tInvChart_mem_of_liesOver W P
  have hmap : Ideal.map (algebraMap (RInf W) (BInf W)) (pInf W) = Ideal.span {tInvChart k (xFF W)} := by
    rw [Ideal.map_span, Set.image_singleton, algebraMap_uR]
  have hle : Ideal.map (algebraMap (RInf W) (BInf W)) (pInf W) ≤ P := by
    rw [hmap, Ideal.span_le, Set.singleton_subset_iff]; exact hu
  have hle2 : Ideal.map (algebraMap (RInf W) (BInf W)) (pInf W) ≤ P ^ 2 := by
    rw [hmap, Ideal.span_le, Set.singleton_subset_iff]; exact tInvChart_mem_sq W P hu
  have h0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P (pInf_ne_bot W)
  have h1 := (Ideal.ramificationIdx'_ne_one_iff hle).mpr hle2
  omega

/-- **One prime over `x = ∞`, of residue degree one.** -/
theorem exists_primesOver_eq :
    ∃ P : Ideal (BInf W), IsDedekindDomain.primesOverFinset (pInf W) (BInf W) = {P} ∧
      (pInf W).inertiaDeg' P = 1 := by
  have hsum := sum_ramification_inertia_inf W
  set F := IsDedekindDomain.primesOverFinset (pInf W) (BInf W) with hF
  have hmemF : ∀ P ∈ F, P.IsPrime ∧ P.LiesOver (pInf W) := fun P hP =>
    (IsDedekindDomain.mem_primesOverFinset_iff (pInf_ne_bot W) (BInf W)).mp hP
  have hge : ∀ P ∈ F, 2 ≤ (pInf W).ramificationIdx' P * (pInf W).inertiaDeg' P := by
    intro P hP
    obtain ⟨_, _⟩ := hmemF P hP
    have h1 := two_le_ramificationIdx W P
    have h2 := Ideal.inertiaDeg'_pos (pInf W) P
    nlinarith
  have hcard : F.card ≤ 1 := by
    have := Finset.card_nsmul_le_sum F _ 2 hge
    rw [hsum, smul_eq_mul] at this
    omega
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
  refine ⟨P, hP, ?_⟩
  obtain ⟨_, _⟩ := hmemF P (by rw [hP]; exact Finset.mem_singleton_self P)
  rw [hP, Finset.sum_singleton] at hsum
  have h1 := two_le_ramificationIdx W P
  have h2 := Ideal.inertiaDeg'_pos (pInf W) P
  nlinarith

/-- The prime `P∞` of `B` over `x = ∞`. -/
def PInf : Ideal (BInf W) := (exists_primesOver_eq W).choose

theorem primesOver_eq_singleton :
    IsDedekindDomain.primesOverFinset (pInf W) (BInf W) = {PInf W} :=
  (exists_primesOver_eq W).choose_spec.1

theorem inertiaDeg_PInf : (pInf W).inertiaDeg' (PInf W) = 1 := (exists_primesOver_eq W).choose_spec.2

theorem PInf_mem_primesOver : PInf W ∈ IsDedekindDomain.primesOverFinset (pInf W) (BInf W) := by
  rw [primesOver_eq_singleton]; exact Finset.mem_singleton_self _

instance PInf_isPrime : (PInf W).IsPrime :=
  ((IsDedekindDomain.mem_primesOverFinset_iff (pInf_ne_bot W) (BInf W)).mp (PInf_mem_primesOver W)).1

instance PInf_liesOver : (PInf W).LiesOver (pInf W) :=
  ((IsDedekindDomain.mem_primesOverFinset_iff (pInf_ne_bot W) (BInf W)).mp (PInf_mem_primesOver W)).2

/-- **The residue field at infinity is `k`**: every element of `B` is a constant modulo `P∞`. -/
theorem exists_sub_mem_PInf (b : BInf W) : ∃ c : k, b - algebraMap k (BInf W) c ∈ PInf W := by
  let _ := Ideal.Quotient.field (pInf W)
  have hf : Module.finrank (RInf W ⧸ pInf W) (BInf W ⧸ PInf W) = 1 := by
    rw [← Ideal.inertiaDeg'_algebraMap]; exact inertiaDeg_PInf W
  have htop : (⊥ : Subalgebra (RInf W ⧸ pInf W) (BInf W ⧸ PInf W)) = ⊤ :=
    Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr hf
  have hb : Ideal.Quotient.mk (PInf W) b ∈ (⊥ : Subalgebra (RInf W ⧸ pInf W) (BInf W ⧸ PInf W)) := by
    rw [htop]; exact Algebra.mem_top
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hb
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨c, hc⟩ := exists_sub_mem_pInf W r
  refine ⟨c, ?_⟩
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq] at hq
  have hc' : algebraMap (RInf W) (BInf W) (r - algebraMap k (RInf W) c) ∈ PInf W := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def (PInf W) (pInf W)]; exact hc
  have : b - algebraMap k (BInf W) c =
      -(algebraMap (RInf W) (BInf W) r - b) + algebraMap (RInf W) (BInf W) (r - algebraMap k (RInf W) c) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [this]
  exact (PInf W).add_mem ((PInf W).neg_mem hq) hc'

/-! ### The point at infinity -/

variable (E : Type) [Field E] [Algebra k E]

/-- A `k`-algebra map `B → E` killing `x⁻¹` kills `P∞`. -/
theorem ker_eq_PInf (ψ : InfPoints k (xFF W) E) : RingHom.ker ψ.1.toRingHom = PInf W := by
  set Q := RingHom.ker ψ.1.toRingHom
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have huQ : tInvChart k (xFF W) ∈ Q := ψ.2
  have hle : pInf W ≤ Q.under (RInf W) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact huQ
  have hlo : Q.LiesOver (pInf W) :=
    ⟨(pInf_isMaximal W).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle⟩
  have hmem : Q ∈ IsDedekindDomain.primesOverFinset (pInf W) (BInf W) :=
    (IsDedekindDomain.mem_primesOverFinset_iff (pInf_ne_bot W) (BInf W)).mpr ⟨hQ, hlo⟩
  rw [primesOver_eq_singleton] at hmem
  exact Finset.mem_singleton.mp hmem

/-- Every `k`-algebra map `B → E` killing `x⁻¹` is the reduction at `P∞` followed by `k → E`. -/
theorem infPoint_apply (ψ : InfPoints k (xFF W) E) (b : BInf W) (c : k)
    (hc : b - algebraMap k (BInf W) c ∈ PInf W) : ψ.1 b = algebraMap k E c := by
  have h : ψ.1.toRingHom (b - algebraMap k (BInf W) c) = 0 := by
    rw [← RingHom.mem_ker, ker_eq_PInf]; exact hc
  rw [map_sub, sub_eq_zero] at h
  change ψ.1 b = _ at h
  rw [h]
  exact ψ.1.commutes c

/-- The reduction `B → B / P∞ = k`. -/
def residueEquiv : k ≃ₐ[k] BInf W ⧸ PInf W :=
  AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨(Algebra.ofId k (BInf W ⧸ PInf W)).toRingHom.injective, fun q => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := exists_sub_mem_PInf W b
      exact ⟨c, (Ideal.Quotient.eq.mpr hc).symm⟩⟩

/-- The point at infinity: `B → B / P∞ ≃ k → E`. -/
def infPoint : InfPoints k (xFF W) E :=
  ⟨(Algebra.ofId k E).comp ((residueEquiv W).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (PInf W))), by
    have : Ideal.Quotient.mk (PInf W) (tInvChart k (xFF W)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (tInvChart_mem_of_liesOver W (PInf W))
    simp [this]⟩

/-- **Exactly one point at infinity**: for every field `E` over `k`, exactly one `k`-algebra map `B → E` kills
`x⁻¹`. -/
instance infPoints_unique : Unique (InfPoints k (xFF W) E) where
  default := infPoint W E
  uniq ψ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro b
    obtain ⟨c, hc⟩ := exists_sub_mem_PInf W b
    rw [infPoint_apply W E ψ b c hc, infPoint_apply W E (infPoint W E) b c hc]

theorem natCard_infPoints : Nat.card (InfPoints k (xFF W) E) = 1 := Nat.card_unique

end Elliptic

end RH.WeilModel
