import Vendor.Whole.Dec29.DeuringCount.MultiplierProps
import Vendor.Whole.Dec29.DeuringCount.Forms

/-!
# Lifts with one multiplier and one lattice `j` are isomorphic compatibly with `β'`

Tom, 2026-12-29: "close Deuring's count".

* `mapEquiv_vcAddEquiv`: the point map of a change of variables commutes with a field isomorphism `φ`, read through
  FLT's `mapEquiv φ`;
* `LiftAt.hasMultiplier_spec`: a lift whose `β'` is `z ↦ az` on `E_Λ` has `aΛ ⊆ Λ` and `a² − s a + m = 0` (the proof of
  `LiftAt.exists_multiplier`, for any uniformization);
* `LiftAt.j_eq_jLattice`: `σ(j(E'_Ω)) = j(Λ)`;
* **`exists_liftIso`**: two lifts at the one place whose `β'` are both `z ↦ a z` on lattices of equal `j` are
  `Ω`-isomorphic compatibly with `β'`. Equal `j` give a change of variables `γ` over `Ω` (Mathlib's
  `exists_variableChange_of_j_eq`); through `σ` its point map is rational between `E_{Λ₂}` and `E_{Λ₁}`, so it is
  `z ↦ c z` (FLT's `exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet`), and `c(az) = a(cz)`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv vcAddEquiv_apply vcAddEquiv_mem_rationalHomSet vcAddEquiv_symm_mem_rationalHomSet mapEquiv mapEquiv_some
    conj conj_apply conj_apply_apply conj_mapEquiv_mem_rationalHomSet equivOfVariableChangeEq_zero
    equivOfVariableChangeEq_some some_congr')

open scoped Classical

namespace RH.DeuringCount

/-- **The point map of a change of variables commutes with a field isomorphism.** -/
theorem mapEquiv_vcAddEquiv {k κ : Type} [Field k] [Field κ] [DecidableEq k] [DecidableEq κ] (φ : k ≃+* κ)
    {γ : VariableChange k} {W V : WeierstrassCurve k} (h : γ • W = V)
    (h' : γ.map φ.toRingHom • W.map φ.toRingHom = V.map φ.toRingHom) (P : V.toAffine.Point) :
    mapEquiv φ W (vcAddEquiv h P) = vcAddEquiv h' (mapEquiv φ V P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · show mapEquiv φ W (vcAddEquiv h 0) = vcAddEquiv h' (mapEquiv φ V 0)
    simp only [map_zero]
  · have hφ : (V.map φ.toRingHom).toAffine.Nonsingular (φ x) (φ y) :=
      (V.toAffine.map_nonsingular φ.toRingHom.injective x y).mpr hxy
    rw [vcAddEquiv_apply, equivOfVariableChangeEq_some h hxy, mapEquiv_some, mapEquiv_some, vcAddEquiv_apply]
    refine Eq.trans ?_ (equivOfVariableChangeEq_some h' hφ).symm
    refine some_congr' ?_ ?_ _ _
    · simp [Affine.vcX, VariableChange.map]
    · simp [Affine.vcY, VariableChange.map]

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A multiplier on a uniformization satisfies `aΛ ⊆ Λ` and `a² − s a + m = 0`.** -/
theorem LiftAt.hasMultiplier_spec (σ : Omega p ≃+* ℂ) {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) (s m : ℤ)
    (hchar : ∀ P, β₀ (β₀ P) + m • P = s • β₀ P) {Λ : PeriodPair} {C : VariableChange ℂ}
    (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom) {a : ℂ}
    (ha' : ∀ z, conj ((mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC)) L.β (toPointHom Λ z) =
      toPointHom Λ (a * z)) :
    (∀ l ∈ Λ.lattice, a * l ∈ Λ.lattice) ∧ a ^ 2 - s * a + m = 0 := by
  have hΛ := Λ.discriminant_ne_zero
  have hU := Λ.isUniformization_toPoint hΛ
  set e := (mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC) with he
  set βΛ := conj e L.β with hβΛ
  refine ⟨?_, ?_⟩
  · intro l hl
    apply hU.2.2
    rw [← toPointHom_apply, ← ha', toPointHom_apply, PeriodPair.toPoint_of_mem _ _ hl, map_zero]
  · set c := a ^ 2 - s * a + m
    have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    suffices hc : c * Λ.ω₁ = 0 from (mul_eq_zero.1 hc).resolve_right hω
    refine eq_zero_of_forall_div_mem (p := p) Λ ?_
    intro N hN hpN
    set z := Λ.ω₁ / N
    have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hNz : (N : ℂ) * z = Λ.ω₁ := by simp only [z]; field_simp
    have htor : N • toPointHom Λ z = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, hNz, toPointHom_apply, PeriodPair.toPoint_of_mem _ _ Λ.ω₁_mem_lattice]
    have hQ : N • e.symm (toPointHom Λ z) = 0 := by rw [← map_nsmul, htor, map_zero]
    have key := L.charPoly_torsion s m hchar hpN _ hQ
    have key' := congrArg e key
    rw [map_add, map_zsmul, map_zsmul] at key'
    have e1 : ∀ R, e (L.β R) = βΛ (e R) := fun R => by rw [hβΛ, conj_apply, AddEquiv.symm_apply_apply]
    simp only [e1, AddEquiv.apply_symm_apply, ha'] at key'
    have hzero : toPointHom Λ (c * z) = 0 := by
      have : c * z = a * (a * z) + m * z - s * (a * z) := by simp only [c]; ring
      rw [this, map_sub, map_add, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, key', sub_self]
    have hmem := hU.2.2 _ hzero
    convert hmem using 1
    simp only [z]; ring

/-- The lift's curve over `Ω` is elliptic. -/
theorem LiftAt.isElliptic {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point}
    (L : LiftAt p W β₀) : (L.E'.map (place p).V.subtype).IsElliptic :=
  P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.reduce_isElliptic
    L.hΔ

/-- **`σ(j(E'_Ω)) = j(Λ)`** on a uniformization `C • E_Λ = E'_ℂ`. -/
theorem LiftAt.j_eq_jLattice (σ : Omega p ≃+* ℂ) {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) {Λ : PeriodPair} {C : VariableChange ℂ}
    (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom) :
    σ (@WeierstrassCurve.j _ _ (L.E'.map (place p).V.subtype) L.isElliptic) = Λ.jLattice := by
  have := L.isElliptic
  have := RH.CMTorus.HodgeLocus.isElliptic_lattice Λ
  have h1 : ((L.E'.map (place p).V.subtype).map σ.toRingHom).j = σ (L.E'.map (place p).V.subtype).j :=
    WeierstrassCurve.map_j _ _
  have h2 : (C • Λ.weierstrassCurve).j = ((L.E'.map (place p).V.subtype).map σ.toRingHom).j := by
    simp_rw [hC]
  have h3 : (C • Λ.weierstrassCurve).j = Λ.weierstrassCurve.j := variableChange_j _ _
  rw [← RH.CMTorus.HodgeLocus.j_weierstrassCurve, ← h3, h2, h1]

/-- **Lifts with one multiplier on lattices of equal `j` are isomorphic compatibly with `β'`.** -/
theorem exists_liftIso (σ : Omega p ≃+* ℂ) {W₁ W₂ : WeierstrassCurve (kbar p)}
    {β₁ : W₁.toAffine.Point →+ W₁.toAffine.Point} {β₂ : W₂.toAffine.Point →+ W₂.toAffine.Point}
    (L₁ : LiftAt p W₁ β₁) (L₂ : LiftAt p W₂ β₂) {a : ℂ} {Λ₁ Λ₂ : PeriodPair} {C₁ C₂ : VariableChange ℂ}
    (hC₁ : C₁ • Λ₁.weierstrassCurve = (L₁.E'.map (place p).V.subtype).map σ.toRingHom)
    (hC₂ : C₂ • Λ₂.weierstrassCurve = (L₂.E'.map (place p).V.subtype).map σ.toRingHom)
    (ha₁ : ∀ z, conj ((mapEquiv σ (L₁.E'.map (place p).V.subtype)).trans (vcAddEquiv hC₁)) L₁.β (toPointHom Λ₁ z) =
      toPointHom Λ₁ (a * z))
    (ha₂ : ∀ z, conj ((mapEquiv σ (L₂.E'.map (place p).V.subtype)).trans (vcAddEquiv hC₂)) L₂.β (toPointHom Λ₂ z) =
      toPointHom Λ₂ (a * z))
    (hj : Λ₁.jLattice = Λ₂.jLattice) :
    ∃ (γ : VariableChange (Omega p))
      (hγ : γ • L₁.E'.map (place p).V.subtype = L₂.E'.map (place p).V.subtype),
      ∀ Q, Affine.Point.equivOfVariableChangeEq hγ (L₂.β Q) = L₁.β (Affine.Point.equivOfVariableChangeEq hγ Q) := by
  set E₁ := L₁.E'.map (place p).V.subtype with hE₁
  set E₂ := L₂.E'.map (place p).V.subtype with hE₂
  have : E₁.IsElliptic := L₁.isElliptic
  have : E₂.IsElliptic := L₂.isElliptic
  -- equal `j` over `Ω`
  have hjΩ : E₁.j = E₂.j := by
    apply σ.injective
    rw [L₁.j_eq_jLattice σ hC₁, L₂.j_eq_jLattice σ hC₂, hj]
  obtain ⟨γ, hγ⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E₁ E₂ hjΩ
  refine ⟨γ, hγ, ?_⟩
  -- the transported change of variables over `ℂ`
  have hγσ : γ.map σ.toRingHom • E₁.map σ.toRingHom = E₂.map σ.toRingHom := by
    rw [map_variableChange, hγ]
  set e₁ := (mapEquiv σ E₁).trans (vcAddEquiv hC₁) with he₁
  set e₂ := (mapEquiv σ E₂).trans (vcAddEquiv hC₂) with he₂
  set ψ := vcAddEquiv hγ with hψ
  set ψ' : Λ₂.weierstrassCurve.toAffine.Point →+ Λ₁.weierstrassCurve.toAffine.Point :=
    ((vcAddEquiv hC₁).toAddMonoidHom.comp ((vcAddEquiv hγσ).toAddMonoidHom.comp
      (vcAddEquiv hC₂).symm.toAddMonoidHom)) with hψ'
  have hrat : ψ' ∈ rationalHomSet ℂ Λ₂.weierstrassCurve Λ₁.weierstrassCurve :=
    WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ (vcAddEquiv_symm_mem_rationalHomSet hC₂)
      (WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ (vcAddEquiv_mem_rationalHomSet hγσ)
        (vcAddEquiv_mem_rationalHomSet hC₁))
  obtain ⟨c, hc⟩ := PeriodPair.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet Λ₂ Λ₁
    Λ₂.discriminant_ne_zero Λ₁.discriminant_ne_zero hrat
  have hc' : ∀ z, ψ' (toPointHom Λ₂ z) = toPointHom Λ₁ (c * z) := hc
  -- `ψ'` is `ψ` read through `e₁`, `e₂`
  have hψψ' : ∀ Q, e₁ (ψ Q) = ψ' (e₂ Q) := by
    intro Q
    simp only [he₁, he₂, hψ, hψ', AddEquiv.trans_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    rw [mapEquiv_vcAddEquiv σ hγ hγσ]
  have hβ₁ : ∀ R, e₁ (L₁.β R) = conj e₁ L₁.β (e₁ R) := fun R => (conj_apply_apply e₁ L₁.β R).symm
  have hβ₂ : ∀ R, e₂ (L₂.β R) = conj e₂ L₂.β (e₂ R) := fun R => (conj_apply_apply e₂ L₂.β R).symm
  intro Q
  apply e₁.injective
  obtain ⟨z, hz⟩ := (Λ₂.isUniformization_toPoint Λ₂.discriminant_ne_zero).2.1 (e₂ Q)
  have hz' : toPointHom Λ₂ z = e₂ Q := hz
  change e₁ (ψ (L₂.β Q)) = e₁ (L₁.β (ψ Q))
  rw [hψψ', hβ₂, ← hz', ha₂, hc', hβ₁, hψψ', ← hz', hc', ha₁, mul_left_comm]

end RH.DeuringCount
