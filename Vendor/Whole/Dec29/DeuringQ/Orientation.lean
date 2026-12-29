import Vendor.Whole.Dec29.DeuringCount.Orientation
import Vendor.Whole.Dec29.DeuringQ.Descent

/-!
# (O2) over `F`: the multiplier of a lift of `π_q + n` is `n` modulo the maximal ideal of the one place

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.multiplierMemMaximal` with the `p`-power Frobenius of `𝔽_p` replaced by the `q`-power Frobenius of a
finite field `F` of characteristic `p`, `q = #F`. With `ψ = β' − n` (degree `q`), `ψ` reduces to `π_q`, which is injective
on points, so its kernel lies in the kernel of reduction; if `γ = σ⁻¹(a) − n` were a unit of `V`, the Vélu identity
(`RH.DeuringCount.LiftAt.veluK`) would make `x ↦ u²(u⁻²(x − r))^q + r` affine on `κ(V)`, so `y^q = y` on all of `κ(V)`,
which is false (`RH.DeuringCount.exists_pow_ne_self`). Only the exponent `q` and the degree `N = q` change.

* `frobPtF`, `T_reduce_shiftF`, `betaRes_frobPtF_injective`, `betaRes_frobPtF_some` (`(x, y) ↦ (x^q, y^q)`);
* `MultiplierMemMaximalF p F`, **`multiplierMemMaximalF`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open WeierstrassCurve IsLocalRing
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv vcAddEquiv_apply vcAddEquiv_symm_apply vcAddEquiv_symm_some vcAddEquiv_mem_rationalHomSet
    vcAddEquiv_symm_mem_rationalHomSet mapEquiv mapEquiv_apply mapEquiv_some mapEquiv_symm_some conj conj_apply
    conj_apply_apply conj_mapEquiv_mem_rationalHomSet equivOfVariableChangeEq_some some_eq_some' some_congr')
open RH.DeuringCount (kbar Omega place kappa LiftAt betaRes xc conj_add conj_zsmul_id exists_nonsingular_of_x
  exists_pow_ne_self xc_mem_of_reduceHom_eq_some mem_of_isIntegral_witt)

open scoped Classical

namespace RH.DeuringQ

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Algebra F (kbar p)] [Algebra.IsAlgebraic F (kbar p)]

/-! ## Frobenius at the one place -/

/-- The `q`-power Frobenius on `E(𝔽̄_p)`. -/
abbrev frobPtF (x : ModelF F) :
    ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curveF F x) (FiniteField.frobeniusAlgHom F (kbar p))

/-- A lift of a curve over `F` forces the curve to be elliptic. -/
theorem isElliptic_of_liftAtF {x : ModelF F} {β₀ : ((curveF F x).baseChange (kbar p)).toAffine.Point →+
    ((curveF F x).baseChange (kbar p)).toAffine.Point} (L : LiftAt p ((curveF F x).baseChange (kbar p)) β₀) :
    (curveF F x).IsElliptic := by
  have h1 : (L.v • L.E'.map (residue (place p).V)).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) L.hΔ
  rw [L.hv, map_Δ] at h1
  have h2 : ((curveF F x).baseChange (kbar p)).Δ ≠ 0 := fun h => h1 (by rw [h, map_zero])
  have h3 : (curveF F x).Δ ≠ 0 := fun h => h2 (by rw [WeierstrassCurve.baseChange, map_Δ, h, map_zero])
  exact ⟨isUnit_iff_ne_zero.mpr h3⟩

/-- `(π_q + n)² + m = s(π_q + n)` pointwise, for an elliptic model. -/
theorem frobShiftF_charPoly' (x : ModelF F) [(curveF F x).IsElliptic] (n : ℤ) (P) :
    frobShiftF p F x n (frobShiftF p F x n P) + mOfQ (Fintype.card F) (traceF F x) n • P =
      (traceF F x + 2 * n) • frobShiftF p F x n P := by
  have h := congrArg (fun f => f P) (frobShiftF_charPoly p F x n)
  simpa using h

/-- **`β' − n` reduces to Frobenius**: `T(red((β' − n) Q)) = π_q(T(red Q))`. -/
theorem T_reduce_shiftF {x : ModelF F} {n : ℤ}
    (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    (Q : (L.E'.map (place p).V.subtype).toAffine.Point) :
    L.T (reduceHom L.hΔ (L.shift (-n) Q)) = betaRes (frobPtF p F x) (L.T (reduceHom L.hΔ Q)) := by
  have h := L.compat_residue Q
  have hb : betaRes (frobShiftF p F x n) = betaRes (frobPtF p F x) + n • AddMonoidHom.id _ := by
    unfold betaRes frobShiftF
    rw [conj_add, conj_zsmul_id]
  rw [hb] at h
  simp only [RH.DeuringCount.LiftAt.shift, AddMonoidHom.add_apply, map_add]
  change L.T (reduceHom L.hΔ (L.β Q)) + L.T (reduceHom L.hΔ ((-n) • Q)) = _
  rw [map_zsmul, map_zsmul, ← h]
  change betaRes (frobPtF p F x) _ + n • _ + (-n) • _ = _
  rw [neg_zsmul, AddMonoidHom.id_apply, add_neg_cancel_right]

theorem betaRes_frobPtF_injective (x : ModelF F) : Function.Injective (betaRes (p := p) (frobPtF p F x)) := by
  intro R₁ R₂ h
  unfold betaRes at h
  rw [conj_apply, conj_apply] at h
  exact (mapEquiv (place p).φ _).symm.injective (Affine.Point.map_injective _
    ((mapEquiv (place p).φ _).injective h))

theorem betaRes_frobPtF_some (x : ModelF F) {x' y' : kappa p}
    (h : (((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Nonsingular x' y') :
    ∃ h', betaRes (frobPtF p F x) (.some x' y' h) = .some (x' ^ Fintype.card F) (y' ^ Fintype.card F) h' := by
  unfold betaRes
  rw [conj_apply]
  obtain ⟨h₁, e₁⟩ := mapEquiv_symm_some (place p).φ ((curveF F x).baseChange (kbar p)) h
  rw [e₁]
  simp only [frobPtF]
  rw [Affine.Point.map_some, mapEquiv_some]
  exact some_eq_some' _
    (by rw [FiniteField.coe_frobeniusAlgHom, map_pow, RingEquiv.apply_symm_apply])
    (by rw [FiniteField.coe_frobeniusAlgHom, map_pow, RingEquiv.apply_symm_apply])

/-! ## (O2) -/

theorem reduce_shift_someF {x : ModelF F} {n : ℤ}
    (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    {R : (L.E'.map (place p).V.subtype).toAffine.Point} {xb yb : kappa p}
    {h : (L.E'.map (residue (place p).V)).toAffine.Nonsingular xb yb} (hR : reduceHom L.hΔ R = .some xb yb h) :
    ∃ y' h', reduceHom L.hΔ (L.shift (-n) R) =
      .some (Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ Fintype.card F)) y' h' := by
  have h1 := T_reduce_shiftF p F L R
  rw [hR] at h1
  obtain ⟨h₂, e₂⟩ := vcAddEquiv_symm_some L.hv h
  have hT : L.T (.some xb yb h) = .some _ _ h₂ := e₂
  rw [hT] at h1
  obtain ⟨h₃, e₃⟩ := betaRes_frobPtF_some p F x h₂
  rw [e₃] at h1
  have h4 : reduceHom L.hΔ (L.shift (-n) R) = L.T.symm (.some _ _ h₃) := by
    rw [← h1, AddEquiv.symm_apply_apply]
  rw [h4]
  have e5 : L.T.symm (.some _ _ h₃) = vcAddEquiv L.hv (.some _ _ h₃) := by
    simp only [RH.DeuringCount.LiftAt.T, AddEquiv.symm_symm]
  rw [e5, vcAddEquiv_apply, equivOfVariableChangeEq_some]
  exact ⟨_, _, rfl⟩

/-- **(O2) over `F`**: the multiplier of a lift of `π_q + n` is `n` modulo the maximal ideal of the one place. -/
def MultiplierMemMaximalF : Prop :=
  ∀ (x : ModelF F) (n : ℤ) (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    (σ : Omega p ≃+* ℂ) (a : ℂ), L.HasMultiplier σ a → σ.symm a - n ∈ (place p).V.nonunits

/-- **(O2) over `F`, proved.** -/
theorem multiplierMemMaximalF : MultiplierMemMaximalF p F := by
  intro x n L σ a ha
  have := isElliptic_of_liftAtF p F L
  set t := traceF F x
  set s : ℤ := t + 2 * n
  set m : ℤ := mOfQ (Fintype.card F) t n
  have hchar : ∀ P, frobShiftF p F x n (frobShiftF p F x n P) + m • P = s • frobShiftF p F x n P :=
    frobShiftF_charPoly' p F x n
  set V := (place p).V
  obtain ⟨Λ, C, hC, hmul⟩ := id ha
  have hquad := RH.DeuringCount.LiftAt.HasMultiplier.quad s m hchar hC hmul
  set γ := σ.symm a - n with hγdef
  have hγq : γ ^ 2 - t * γ + (Fintype.card F : Omega p) = 0 := by
    have h1 := congrArg σ.symm hquad
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] at h1
    simp only [s, m, mOfQ] at h1
    push_cast at h1
    rw [hγdef]
    linear_combination h1
  have hγV : γ ∈ V := by
    apply mem_of_isIntegral_witt V (place p).hV
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (t : WittVector p (kbar p)) * Polynomial.X +
      Polynomial.C (Fintype.card F : WittVector p (kbar p)), by monicity!, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_intCast, map_natCast]
    linear_combination hγq
  by_contra hγm
  have hγinv : γ⁻¹ ∈ V := V.inv_mem_of_notMem_nonunits hγm
  set c := (σ.symm (a + ((-n : ℤ) : ℂ)))⁻¹ ^ 2
  have hc : c = γ⁻¹ ^ 2 := by
    simp only [c, γ, map_add, map_neg, map_intCast, Int.cast_neg, sub_eq_add_neg]
  have hcV : c ∈ V := hc ▸ pow_mem hγinv 2
  obtain ⟨⟨G, hGmem, K, hK⟩, -⟩ := L.veluK σ s m hchar ha (-n) (Fintype.card F) Fintype.card_pos
    (by simp only [s, m, mOfQ]; ring)
  have hGred : ∀ Q ∈ G, reduceHom L.hΔ Q = 0 := by
    intro Q hQ
    have h1 := T_reduce_shiftF p F L Q
    rw [(hGmem Q).1 hQ, map_zero, map_zero] at h1
    apply L.T.injective
    rw [map_zero]
    exact betaRes_frobPtF_injective p F x (by rw [map_zero]; exact h1.symm)
  have hred_ne : ∀ R, reduceHom L.hΔ R ≠ 0 → L.shift (-n) R ≠ 0 := by
    intro R hR h0
    have h1 := T_reduce_shiftF p F L R
    rw [h0, map_zero, map_zero] at h1
    apply hR
    apply L.T.injective
    rw [map_zero]
    exact betaRes_frobPtF_injective p F x (by rw [map_zero]; exact h1.symm)
  have : HenselianLocalRing V := ValuationSubring.henselianLocalRing_of_isAlgClosed V
  have : IsAlgClosed (kappa p) := ValuationSubring.isAlgClosed_residueField V
  have hsurj := reduceHom_surjective_of_henselianLocalRing L.hΔ
  -- the residue identity at a point with affine reduction
  have hres : ∀ (R : (L.E'.map V.subtype).toAffine.Point) (xb yb : kappa p)
      (h : (L.E'.map (residue V)).toAffine.Nonsingular xb yb), reduceHom L.hΔ R = .some xb yb h →
      ∃ (h1 : xc (L.shift (-n) R) ∈ V) (h2 : ∑ Q ∈ G, xc (R + Q) ∈ V),
        residue V ⟨xc (L.shift (-n) R), h1⟩ = Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ Fintype.card F) ∧
        residue V ⟨∑ Q ∈ G, xc (R + Q), h2⟩ = G.card * xb := by
    intro R xb yb h hR
    obtain ⟨y', h', e'⟩ := reduce_shift_someF p F L hR
    obtain ⟨h1, e1⟩ := xc_mem_of_reduceHom_eq_some L e'
    have hQ : ∀ Q ∈ G, ∃ hq : xc (R + Q) ∈ V, residue V ⟨xc (R + Q), hq⟩ = xb := by
      intro Q hQ
      have : reduceHom L.hΔ (R + Q) = .some xb yb h := by rw [map_add, hGred Q hQ, add_zero, hR]
      exact xc_mem_of_reduceHom_eq_some L this
    have h2 : ∑ Q ∈ G, xc (R + Q) ∈ V := V.toSubring.sum_mem (fun Q hq => (hQ Q hq).1)
    refine ⟨h1, h2, e1, ?_⟩
    have hsplit : (⟨∑ Q ∈ G, xc (R + Q), h2⟩ : V) =
        ∑ Q ∈ G.attach, (⟨xc (R + Q.1), (hQ Q.1 Q.2).1⟩ : V) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (Finset.sum_attach G (fun Q => xc (R + Q))).symm
    rw [hsplit, map_sum]
    rw [Finset.sum_congr rfl (fun Q _ => (hQ Q.1 Q.2).2), Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  -- `K ∈ V`
  obtain ⟨yb₀, h₀⟩ := exists_nonsingular_of_x _ L.hΔ (0 : kappa p)
  obtain ⟨R₀, hR₀⟩ := hsurj (.some 0 yb₀ h₀)
  have hKV : K ∈ V := by
    obtain ⟨h1, h2, -, -⟩ := hres R₀ 0 yb₀ h₀ hR₀
    have e := hK R₀ (hred_ne R₀ (by rw [hR₀]; exact Affine.Point.some_ne_zero h₀))
    have : K = xc (L.shift (-n) R₀) - c * ∑ Q ∈ G, xc (R₀ + Q) := by rw [e]; ring
    rw [this]
    exact V.toSubring.sub_mem h1 (V.toSubring.mul_mem hcV h2)
  -- the residue identity for every `xb`
  set A : kappa p := residue V ⟨c, hcV⟩ * G.card
  set B : kappa p := residue V ⟨K, hKV⟩
  have hid : ∀ xb : kappa p, Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ Fintype.card F) = A * xb + B := by
    intro xb
    obtain ⟨yb, h⟩ := exists_nonsingular_of_x _ L.hΔ xb
    obtain ⟨R, hR⟩ := hsurj (.some xb yb h)
    obtain ⟨h1, h2, e1, e2⟩ := hres R xb yb h hR
    have e := hK R (hred_ne R (by rw [hR]; exact Affine.Point.some_ne_zero h))
    have : (⟨xc (L.shift (-n) R), h1⟩ : V) = ⟨c, hcV⟩ * ⟨∑ Q ∈ G, xc (R + Q), h2⟩ + ⟨K, hKV⟩ :=
      Subtype.ext e
    rw [← e1, this, map_add, map_mul, e2]
    simp only [A, B]; ring
  -- so `y^q = y` on `κ(V)`
  have hu : ((L.v.u : (kappa p)ˣ) : kappa p) ^ 2 ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hvc : ∀ y : kappa p, Affine.vcX L.v y = (L.v.u : kappa p) ^ 2 * y + L.v.r := fun _ => rfl
  have hy : ∀ y : kappa p, Affine.vcX L.v (y ^ Fintype.card F) = A * Affine.vcX L.v y + B := by
    intro y
    have := hid (Affine.vcX L.v y)
    rwa [Affine.vcXInv_vcX] at this
  have h0 := hy 0
  have h1 := hy 1
  simp only [hvc, zero_pow (Fintype.card_ne_zero : Fintype.card F ≠ 0), one_pow, mul_zero, mul_one, zero_add]
    at h0 h1
  have hA : A = 1 := by
    have : (L.v.u : kappa p) ^ 2 * (A - 1) = 0 := by linear_combination h0 - h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)
  have hB : B = 0 := by rw [hA] at h0; linear_combination -h0
  obtain ⟨y, hyne⟩ := exists_pow_ne_self (kappa p) (Fintype.one_lt_card : 1 < Fintype.card F)
  apply hyne
  have h2 := hy y
  simp only [hvc] at h2
  rw [hA, hB] at h2
  have : (L.v.u : kappa p) ^ 2 * (y ^ Fintype.card F - y) = 0 := by linear_combination h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)

end RH.DeuringQ
