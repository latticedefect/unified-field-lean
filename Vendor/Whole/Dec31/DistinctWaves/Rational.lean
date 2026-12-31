import Vendor.Whole.Dec31.SU3Form.Full

/-!
# A character of `ℚ` that is ramified nowhere is trivial

Tom, 2026-12-31: "Start the waves".

* **`rat_trivial`**, no hypothesis: a Hecke character of `ℚ` of finite order, unramified at every prime, is `1`. A prime `v` of `ℚ` has a positive generator `β`. At `β` the character is `1` on the real place, because `β` is positive, and at every other prime, because `β` is a unit there; so it is `1` at `v`. At the real place it is then
  `1` on `−1`, which is a unit everywhere.
* `oneDim_rat`: so a one-dimensional representation of constantterm/gln's group over `ℚ`, of finite order and unramified everywhere, is trivial.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DistinctWaves

open NumberField IsDedekindDomain Filter Topology Matrix InfinitePlace InfinitePlace.Completion
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Weil2 (IdeleClass atPlace IsCharacter Candidate)
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (IsFrobenius)
open RH.HeckeEulerStitch OAI.NumberTheory.ExtendedRiemannHypothesis RH.SU3Form

/-- On a positive rational the infinite part is `1`. -/
theorem infPart_pos (H : HeckeCharacter ℚ) (x : ℚˣ) (hx : (0 : ℚ) < x) : infPart H (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom x) = 1 := by
  rw [infPart_eq_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases isReal_or_isComplex w with hw | hw
  · refine localInf_eq_one_of_pos H hw _ ?_
    rw [extensionEmbeddingOfIsReal_infAt_algebraMap hw x, eq_ratCast]
    exact_mod_cast hx
  · exact localInf_eq_one_of_isComplex H hw _

theorem inf_fin (H : HeckeCharacter ℚ) (x : ℚˣ) : infPart H (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom x) * ((finPart H (principalIdele x) : ℂˣ) : ℂ) = 1 := by
  have h1 := H.principal x
  rw [diag_eq_infIncl_mul_finIncl, map_mul] at h1
  exact h1

/-- `x` at `v`. -/
def atQ (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ) : (v.adicCompletion ℚ)ˣ := Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom x

theorem val_atQ (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ) : Valued.v (atQ v x).val = v.valuation ℚ x := v.valuedAdicCompletion_eq_valuation' _

theorem fin_local {ψ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ →* ℂˣ} (ho : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)) {a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (h : ∀ v, ψ (locIdele v (ideleAt v a)) = 1) : ψ a = 1 :=
  mem_of_locIdele_mem (H := ψ.ker) (Subgroup.isClosed_of_isOpen _ ho) h

instance : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective

/-- A prime of `ℚ` has a positive generator. -/
theorem exists_pos_gen (v : HeightOneSpectrum (𝓞 ℚ)) : ∃ β : 𝓞 ℚ, β ≠ 0 ∧ (0 : ℚ) < (β : ℚ) ∧ v.asIdeal = Ideal.span {β} := by
  obtain ⟨β, hβ⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hβ' : v.asIdeal = Ideal.span {β} := hβ
  have h0 : β ≠ 0 := fun e => v.ne_bot (by rw [hβ', e]; simp)
  have h1 : (β : ℚ) ≠ 0 := by simpa using h0
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨-β, neg_ne_zero.2 h0, (show ((-β : 𝓞 ℚ) : ℚ) = -(β : ℚ) from rfl) ▸ neg_pos.2 h, by rw [hβ', Ideal.span_singleton_neg]⟩
  · exact ⟨β, h0, h, hβ'⟩

/-- **A Hecke character of `ℚ` of finite order, unramified at every prime, is trivial.** -/
theorem rat_trivial (H : HeckeCharacter ℚ) (hu : ∀ v, CharUnramifiedAt (finPart H) v) : TrivialAtInfinity H ∧ finPart H = 1 := by
  have ho := isOpen_ker_finPart H
  have h1 : finPart H = 1 := by
    refine MonoidHom.ext fun a => fin_local ho fun v => ?_
    obtain ⟨β, h0, hpos, hβ⟩ := exists_pos_gen v
    let b : ℚˣ := Units.mk0 (β : ℚ) hpos.ne'
    have hp : finPart H (principalIdele b) = 1 := Units.ext (by
      have h2 := inf_fin H b
      rwa [infPart_pos H b hpos, one_mul] at h2)
    have h3 : finPart H (principalIdele b * (locIdele v (atQ v b))⁻¹) = 1 := fin_local ho fun w => by
      have e1 : ideleAt w (principalIdele b * (locIdele v (atQ v b))⁻¹) = atQ w b * (ideleAt w (locIdele v (atQ v b)))⁻¹ := by
        rw [map_mul, map_inv]; exact congrArg (· * _) (Units.ext rfl)
      rw [e1]
      by_cases hw : w = v
      · subst hw; rw [ideleAt_locIdele, mul_inv_cancel, map_one, map_one]
      · rw [ideleAt_locIdele_of_ne hw, inv_one, mul_one]
        refine hu w _ ?_
        rw [val_atQ]
        refine (w.valuation_of_algebraMap β).trans (w.intValuation_eq_one_iff.2 fun hm => hw ?_)
        exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (by rw [hβ, Ideal.span_singleton_le_iff_mem]; exact hm)).symm
    rw [map_mul, hp, one_mul, map_inv, inv_eq_one] at h3
    have h4 := CharUnramifiedAt.apply_locIdele_eq_zpow (hu v) (atQ v b)
    have h5 : Valued.v (atQ v b).val = WithZero.exp (-1 : ℤ) := by
      rw [val_atQ]; exact (v.valuation_of_algebraMap β).trans (v.intValuation_singleton h0 hβ)
    rw [h3, h5, WithZero.log_exp, neg_neg, zpow_one] at h4
    rw [CharUnramifiedAt.apply_locIdele_eq_zpow (hu v), ← h4, _root_.one_zpow]
  refine ⟨(trivialAtInfinity_iff H).2 fun w _ => ?_, h1⟩
  have h2 := inf_fin H (-1)
  rw [h1, MonoidHom.one_apply, Units.val_one, mul_one, infPart_eq_prod, Fintype.prod_subsingleton _ w] at h2
  rw [signAt, ← h2]
  congr 1
  refine Units.ext ?_
  show (-1 : w.Completion) = algebraMap ℚ (InfiniteAdeleRing ℚ) (-1 : ℚ) w
  rw [map_neg, map_one]; rfl

variable {L : Langlands} {ε : ℚ →+* Qbar}

/-- **A one-dimensional representation of `L` over `ℚ`, of finite order and unramified everywhere, is trivial.** -/
theorem oneDim_rat (hC : CharacterClauses L) (hR : ∀ ε : ℚ →+* Qbar, ReciprocityClauses L ℚ ε) (η : UnitaryRep (L.sub ε) 1) {m : ℕ} (hm0 : 0 < m) (hη : ∀ z, tr1 η z ^ m = 1) (hu : ∀ v, UnramifiedAt η v) (z : L.sub ε) : η z = 1 := by
  obtain ⟨π, h1, hP⟩ := exists_cuspidal (hR ε) η
  obtain ⟨χ, hχ⟩ := hC.characters ℚ π h1
  obtain ⟨F, hon, θ, hsurj, hmat⟩ := hC.weil
  have hfin : ∀ c, (χ c : ℂ) ^ m = 1 := fun c => by
    obtain ⟨w, hw, rfl⟩ := hon ℚ ε c
    obtain ⟨z, rfl⟩ := hsurj w
    have hz := (mem_sub_of_gal (hmat z).1).1 hw
    rw [((hmat z).2 ℚ ε χ π hχ hw).trans (hP ⟨z, hz⟩)]; exact hη _
  set H := toHecke χ hm0 hfin with hH
  have hloc : ∀ (v : Pl ℚ) x, ((finPart H (locIdele v x) : ℂˣ) : ℂ) = χ (atPlace v x) := fun v x => by
    rw [coe_finPart, ← ideleSingle_eq_finIncl_locIdele]; rfl
  have hur : ∀ v, CharUnramifiedAt (finPart H) v := fun v => by
    obtain ⟨z₀, hz⟩ := hC.frobenius ℚ ε v
    obtain ⟨h2, -⟩ := (hC.satake ℚ χ π v (uniformizer v) _ hχ (v_uniformizer v)).1 (satake_one hR hP (hu v) hz)
    exact fun u hu' => Units.ext (by rw [hloc, h2 u hu', Circle.coe_one, Units.val_one])
  obtain ⟨ht, h1'⟩ := rat_trivial H hur
  have hw : θ z.val ∈ F.sub ε := (mem_sub_of_gal (hmat z.val).1).2 z.2
  have h5 := ((hmat z.val).2 ℚ ε χ π hχ hw).trans (hP z)
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (F.artin ε (θ z.val))
  have h6 : (χ (F.artin ε (θ z.val)) : ℂ) = 1 := by
    rw [← hx]
    show H.character x = 1
    rw [character_eq_finPart H ht, h1', MonoidHom.one_apply, Units.val_one]
  exact one_ext (by rw [trace_one_one, ← h5, h6])

end RH.DistinctWaves

end

#print axioms RH.DistinctWaves.rat_trivial
#print axioms RH.DistinctWaves.oneDim_rat
