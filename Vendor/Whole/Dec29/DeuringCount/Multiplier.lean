import Vendor.Whole.Dec29.DeuringCount.OmegaComplex

/-!
# The lift's endomorphism is multiplication by `a`, with `a² − s a + m = 0`

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

For a lift `L` of `(W, β₀)` at the one place, with `β₀² + m = s β₀`:

* **`LiftAt.charPoly_torsion`**: `β'² + m = s β'` on every `N`-torsion point of `E'_Ω`, `p ∤ N`: both sides reduce to
  the same point (`compat_residue`), and reduction is injective on `N`-torsion (FLT's
  `eq_of_reduceHom_eq_of_nsmul_eq_zero`);
* `eq_zero_of_forall_div_mem`: an `x ∈ ℂ` with `x/N ∈ Λ` for every `N ≥ 1` prime to `p` is `0`;
* **`LiftAt.exists_multiplier`**: through `σ : Ω ≃ ℂ` and FLT's uniformization, `E'_ℂ = C • E_Λ`, `β'` is `z ↦ a z`
  (`PeriodPair.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet`), `aΛ ⊆ Λ`, and `a² − s a + m = 0`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve IsLocalRing
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv vcAddEquiv_mem_rationalHomSet vcAddEquiv_symm_mem_rationalHomSet mapEquiv conj conj_apply conj_apply_apply
    conj_mapEquiv_mem_rationalHomSet)

open scoped Classical

namespace RH.DeuringCount

variable {p : ℕ} [hp : Fact p.Prime]

theorem natCast_kappa_ne_zero {N : ℕ} (hN : ¬ p ∣ N) : (N : kappa p) ≠ 0 := by
  intro h0
  have h1 : (place p).φ (N : kbar p) = 0 := by rw [map_natCast]; exact h0
  have h2 : (N : kbar p) = 0 := (map_eq_zero_iff _ (place p).φ.injective).1 h1
  rw [CharP.cast_eq_zero_iff (kbar p) p] at h2
  exact hN h2

/-- **`β'² + m = s β'` on prime-to-`p` torsion.** -/
theorem LiftAt.charPoly_torsion {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point}
    (L : LiftAt p W β₀) (s m : ℤ) (hchar : ∀ P, β₀ (β₀ P) + m • P = s • β₀ P) {N : ℕ} (hN : ¬ p ∣ N)
    (Q : (L.E'.map (place p).V.subtype).toAffine.Point) (hQ : N • Q = 0) :
    L.β (L.β Q) + m • Q = s • L.β Q := by
  have hβN : N • L.β Q = 0 := by rw [← map_nsmul, hQ, map_zero]
  have hββN : N • L.β (L.β Q) = 0 := by rw [← map_nsmul, hβN, map_zero]
  apply eq_of_reduceHom_eq_of_nsmul_eq_zero L.hΔ (natCast_kappa_ne_zero hN)
  · rw [nsmul_add, hββN, smul_comm, hQ, smul_zero, add_zero]
  · rw [smul_comm, hβN, smul_zero]
  · apply L.T.injective
    have hres : ∀ R, betaRes β₀ (betaRes β₀ R) + m • R = s • betaRes β₀ R := by
      intro R
      simp only [betaRes, conj_apply, AddEquiv.symm_apply_apply]
      have := congrArg (mapEquiv (place p).φ W) (hchar ((mapEquiv (place p).φ W).symm R))
      rwa [map_add, map_zsmul, map_zsmul, AddEquiv.apply_symm_apply] at this
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← L.compat_residue, ← L.compat_residue]
    exact hres _

/-- An `x` with `x/N ∈ Λ` for every `N ≥ 1` prime to `p` is `0`. -/
theorem eq_zero_of_forall_div_mem (Λ : PeriodPair) {x : ℂ}
    (hx : ∀ N : ℕ, 0 < N → ¬ p ∣ N → x / N ∈ Λ.lattice) : x = 0 := by
  have hind : ∀ a b c d : ℤ, (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = c * Λ.ω₁ + d * Λ.ω₂ → a = c ∧ b = d := by
    intro a b c d h
    have := LinearIndependent.pair_iff.1 Λ.indep ((a : ℝ) - c) ((b : ℝ) - d) (by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_intCast]
      linear_combination h)
    constructor
    · exact_mod_cast sub_eq_zero.1 this.1
    · exact_mod_cast sub_eq_zero.1 this.2
  obtain ⟨u, v, huv⟩ := PeriodPair.mem_lattice.1 (by simpa using hx 1 one_pos (Nat.Prime.not_dvd_one hp.out))
  set N : ℕ := p * (u.natAbs + v.natAbs) + 1
  have hN0 : 0 < N := Nat.succ_pos _
  have hpN : ¬ p ∣ N := by
    intro h
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).1 h
    exact hp.out.not_dvd_one this
  obtain ⟨u', v', huv'⟩ := PeriodPair.mem_lattice.1 (hx N hN0 hpN)
  have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have e : (u : ℂ) * Λ.ω₁ + v * Λ.ω₂ = ((N * u' : ℤ) : ℂ) * Λ.ω₁ + ((N * v' : ℤ) : ℂ) * Λ.ω₂ := by
    rw [huv]
    have : x = N * (x / N) := by field_simp
    rw [this, ← huv']
    push_cast; ring
  obtain ⟨hu, hv⟩ := hind _ _ _ _ e
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hu0 : u = 0 := by
    by_contra h
    have h1 : (N : ℤ) ∣ u := ⟨u', by rw [hu]⟩
    have h2 := Int.natAbs_dvd_natAbs.2 h1
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 h) h2
    simp only [N, Int.natAbs_natCast] at h3
    have h4 : u.natAbs + v.natAbs ≤ p * (u.natAbs + v.natAbs) := Nat.le_mul_of_pos_left _ hp.out.pos
    omega
  have hv0 : v = 0 := by
    by_contra h
    have h1 : (N : ℤ) ∣ v := ⟨v', by rw [hv]⟩
    have h2 := Int.natAbs_dvd_natAbs.2 h1
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 h) h2
    simp only [N, Int.natAbs_natCast] at h3
    have h4 : u.natAbs + v.natAbs ≤ p * (u.natAbs + v.natAbs) := Nat.le_mul_of_pos_left _ hp.out.pos
    omega
  rw [← huv, hu0, hv0]; simp

/-- FLT's uniformization as an additive map `ℂ → E_Λ`. -/
def toPointHom (Λ : PeriodPair) : ℂ →+ Λ.weierstrassCurve.toAffine.Point :=
  AddMonoidHom.mk' (Λ.toPoint Λ.discriminant_ne_zero) (Λ.isUniformization_toPoint Λ.discriminant_ne_zero).1

theorem toPointHom_apply (Λ : PeriodPair) (z : ℂ) : toPointHom Λ z = Λ.toPoint Λ.discriminant_ne_zero z := rfl

/-- **The lift's endomorphism is multiplication by `a` on a lattice, with `a² − s a + m = 0`.** -/
theorem LiftAt.exists_multiplier (σ : Omega p ≃+* ℂ) {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) (s m : ℤ)
    (hchar : ∀ P, β₀ (β₀ P) + m • P = s • β₀ P) :
    ∃ (Λ : PeriodPair) (C : VariableChange ℂ)
      (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom) (a : ℂ),
      (∀ z, conj ((mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC)) L.β (toPointHom Λ z) =
        toPointHom Λ (a * z)) ∧
      (∀ l ∈ Λ.lattice, a * l ∈ Λ.lattice) ∧ a ^ 2 - s * a + m = 0 := by
  set EΩ := L.E'.map (place p).V.subtype
  haveI : EΩ.IsElliptic :=
    P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.reduce_isElliptic
      L.hΔ
  haveI : (EΩ.map σ.toRingHom).IsElliptic := inferInstance
  obtain ⟨Λ, C, hC⟩ := PeriodPair.exists_variableChange_smul_weierstrassCurve_eq (EΩ.map σ.toRingHom)
  have hΛ := Λ.discriminant_ne_zero
  haveI : Λ.weierstrassCurve.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΛ.weierstrassCurve_Δ_ne_zero⟩
  set e := (mapEquiv σ EΩ).trans (vcAddEquiv hC) with he
  set βΛ := conj e L.β with hβΛ
  have hrat : βΛ ∈ rationalHomSet ℂ Λ.weierstrassCurve Λ.weierstrassCurve := by
    have h1 := conj_mapEquiv_mem_rationalHomSet σ EΩ L.hβ
    have h2 := WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ (vcAddEquiv_symm_mem_rationalHomSet hC)
      (WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ h1 (vcAddEquiv_mem_rationalHomSet hC))
    have hb : βΛ = ((vcAddEquiv hC).toAddMonoidHom.comp ((mapEquiv σ EΩ).toAddMonoidHom.comp
        (L.β.comp (mapEquiv σ EΩ).symm.toAddMonoidHom))).comp (vcAddEquiv hC).symm.toAddMonoidHom := by
      ext P; rfl
    rw [hb]; exact h2
  obtain ⟨a, ha⟩ := PeriodPair.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet Λ Λ hΛ hΛ hrat
  have hU := Λ.isUniformization_toPoint hΛ
  have ha' : ∀ z, βΛ (toPointHom Λ z) = toPointHom Λ (a * z) := ha
  refine ⟨Λ, C, hC, a, ha', ?_, ?_⟩
  · intro l hl
    apply hU.2.2
    rw [← toPointHom_apply, ← ha', toPointHom_apply, PeriodPair.toPoint_of_mem _ _ hl, map_zero]
  · -- `c = a² − s a + m` kills `Λ`'s prime-to-`p` torsion
    set c := a ^ 2 - s * a + m
    have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    suffices hc : c * Λ.ω₁ = 0 from (mul_eq_zero.1 hc).resolve_right hω
    refine eq_zero_of_forall_div_mem (p := p) Λ ?_
    intro N hN hpN
    · set z := Λ.ω₁ / N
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

end RH.DeuringCount
