import Vendor.Whole.Dec31.DedekindGalois.QbGalois

/-!
# A matter tone of 167 is read whole or not at all

Plans: nugget 10 of `dag/plans/2027-01-02_fresh_start_nuggets.md`; `intake/raw/plans_2027-01-01/fresh_start_second/reader_C.md`, 37:43–47.

The step at 2 on the network at 167 has fifteen tones: light's `3`, the golden pair, and the twelve roots of `Q_b`, the matter tones (`RH.ThesisCh4.cpZ_factor`). Here `x` is always one of the twelve. (The plans write `ℚ(α)` with `α` a root of `Q_b`. It has nothing to do with the
fine structure constant.)

**What the tree had**, used by name: the Galois group of `Q_b` is the whole symmetric group on the twelve tones (`RH.DedekindGalois.Qb.galois_bijective`), `Q_b` is irreducible (`qb_irreducible`), the characteristic polynomial of `B₂(167)` (`RH.ThesisCh4.charpoly_eq`, `cpZ_factor`). From
Mathlib: a group that moves the points in a primitive way has maximal stabilisers.

* **`tone_field_atom`**: the field `ℚ(x)` of a matter tone has no field strictly between it and `ℚ`. `whole_or_nothing`: a number in it is rational or generates all of it.
* **`wave_value`**: let `T` be any whole matrix that commutes with the step at 2, and `v` a wave of the step with the tone `x`. Then `T v = c v` with `c` in `ℚ(x)`, and `c` is rational or `ℚ(c) = ℚ(x)`.
* **`same_on_all`**: a rational `c` is the value of `T` on all twelve tones. **`tells_all_or_none`**: in the second case `c` tells every two of the twelve tones apart: whatever exchanges the tones and keeps `c` keeps `x`.
* **`no_sqrt_five`**: `√5` is in none of these fields. So no such operator has a golden number, `a + bφ` with `b ≠ 0`, for its value on a matter wave: `no_golden_value`. The golden pair and the twelve share no number but the rational ones.

**What it teaches.** The twelve matter tones are one thing and not a composite. There is no operator, made from the network's steps, that sorts them into pairs, threes, fours or sixes: it gives all twelve the same rational number, or it tells all twelve apart.

**What it is not.** That every step `B_q(167)` commutes with `B₂(167)` is used nowhere here; it is the condition on `T`. Nothing here is about masses.

**Triviality check.** The Galois correspondence and the primitivity of `S₁₂`. The content was `galois_bijective`; what is new is what it says about the operators.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.MatterTones

open Polynomial Matrix RH.DedekindGalois.Qb IntermediateField

/-- The field that holds all twelve matter tones. -/
abbrev L := qbQ.SplittingField

/-- The field of one tone. -/
abbrev toneField (x : Ω) : IntermediateField ℚ L := ℚ⟮(x : L)⟯

instance : IsSplittingField ℚ L qbQ := IsSplittingField.splittingField qbQ

instance : IsGalois ℚ L := IsGalois.of_separable_splitting_field qbQ_separable

/-! ## The field of one tone -/

/-- The Galois group moves the twelve tones in a primitive way. -/
theorem primitive : MulAction.IsPreprimitive qbQ.Gal Ω := by
  let f : Ω →ₑ[(perm : qbQ.Gal → Equiv.Perm Ω)] Ω := { toFun := id, map_smul' := fun _ _ => rfl }
  exact (MulAction.isPreprimitive_congr (f := f) galois_bijective.2 Function.bijective_id).2 inferInstance

/-- What keeps one number keeps its field. -/
theorem mem_fixing_iff (a : L) (σ : Gal(L/ℚ)) : σ ∈ (ℚ⟮a⟯).fixingSubgroup ↔ σ a = a := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  simpa using IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := {a}) σ

theorem fixing_eq (x : Ω) : (toneField x).fixingSubgroup = (MulAction.stabilizer qbQ.Gal x : Subgroup Gal(L/ℚ)) := by
  ext σ
  rw [mem_fixing_iff]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

/-- **Between `ℚ` and the field of a matter tone there is nothing.** -/
theorem tone_field_atom (x : Ω) : IsAtom (toneField x) := by
  have : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.1 (by rw [card_Ω]; norm_num)
  have := primitive
  have h : IsCoatom (MulAction.stabilizer qbQ.Gal x) := MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive qbQ.Gal x
  rw [← (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).isAtom_iff]
  show IsAtom (OrderDual.toDual (toneField x).fixingSubgroup)
  rw [isAtom_dual_iff_isCoatom, fixing_eq]
  exact h

/-- **A number made from a matter tone is rational or gives the tone back.** -/
theorem whole_or_nothing {x : Ω} {c : L} (hc : c ∈ toneField x) : c ∈ (⊥ : IntermediateField ℚ L) ∨ ℚ⟮c⟯ = toneField x := by
  rcases (tone_field_atom x).le_iff.1 (adjoin_simple_le_iff.2 hc) with h | h
  · exact Or.inl (adjoin_simple_eq_bot_iff.1 h)
  · exact Or.inr h

/-- **It tells all twelve apart, or none**: if it is not rational, whatever keeps it keeps the tone. -/
theorem tells_all_or_none {x : Ω} {c : L} (hc : c ∈ toneField x) (h : c ∉ (⊥ : IntermediateField ℚ L)) (σ : Gal(L/ℚ)) : σ c = c ↔ σ (x : L) = x := by
  rw [← mem_fixing_iff, ← mem_fixing_iff, (whole_or_nothing hc).resolve_left h]

/-! ## No square root of five -/

theorem tone_minpoly (x : Ω) : minpoly ℚ (x : L) = qbQ :=
  (minpoly.eq_of_irreducible_of_monic qb_irreducible.2 (mem_rootSet.1 x.2).2 (qbZ_monic.map _)).symm

theorem qbQ_natDegree : qbQ.natDegree = 12 := by rw [qbZ_monic.natDegree_map, qbZ_natDegree]

theorem tone_degree (x : Ω) : Module.finrank ℚ (toneField x) = 12 := by
  rw [adjoin.finrank (.of_finite ℚ _), tone_minpoly, qbQ_natDegree]

/-- **`√5` is in the field of no matter tone.** -/
theorem no_sqrt_five {x : Ω} {y : L} (hy : y ∈ toneField x) : y ^ 2 ≠ 5 := by
  intro h
  rcases whole_or_nothing hy with h0 | h0
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 h0
    have e : r ^ 2 = 5 := by
      apply (algebraMap ℚ L).injective
      rw [map_pow, h, map_ofNat]
    have i : Irrational (√(5 : ℝ)) := by
      have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
      simpa using this
    apply i
    refine ⟨|r|, ?_⟩
    have e' : ((|r| : ℚ) : ℝ) ^ 2 = 5 := by
      rw [Rat.cast_abs, sq_abs]; exact_mod_cast e
    rw [← e', Real.sqrt_sq (by exact_mod_cast abs_nonneg r)]
  · have d := tone_degree x
    rw [← h0, adjoin.finrank (.of_finite ℚ _)] at d
    have p : (X ^ 2 - C 5 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) 5
    have l := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ y p (by simp [h]))
    rw [natDegree_X_pow_sub_C, d] at l
    omega

/-! ## The operators of the network -/

open RH.Connect.BrandtCharpoly (brandt167)

/-- A whole matrix on waves with values in `L`. -/
abbrev onL (T : Matrix (Fin 15) (Fin 15) ℤ) : Matrix (Fin 15) (Fin 15) L := T.map (Int.castRingHom L)

/-- Light and the golden pair are not among the twelve. -/
theorem other_three (x : Ω) : ((X - 3) * (X ^ 2 + X - 1) : L[X]).eval (x : L) ≠ 0 := by
  intro h
  have p : ((X - 3) * (X ^ 2 + X - 1) : ℚ[X]).Monic := by monicity!
  have n : ((X - 3) * (X ^ 2 + X - 1) : ℚ[X]).natDegree = 3 := by compute_degree!
  have e : aeval (x : L) ((X - 3) * (X ^ 2 + X - 1) : ℚ[X]) = 0 := by
    have h' : ((x : L) - 3) * ((x : L) ^ 2 + x - 1) = 0 := by
      rwa [eval_mul, eval_sub, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat, eval_one] at h
    rw [map_mul, map_sub, map_sub, map_add, map_pow, aeval_X, map_ofNat, map_one]; exact h'
  have l := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ (x : L) p.ne_zero e)
  rw [tone_minpoly, qbQ_natDegree, n] at l
  omega

/-- Each matter tone is a simple root of the characteristic polynomial of the step at 2. -/
theorem simple_tone (x : Ω) : (onL brandt167).charpoly.rootMultiplicity (x : L) ≤ 1 := by
  have e : (onL brandt167).charpoly = ((X - 3) * (X ^ 2 + X - 1)) * qbQ.map (algebraMap ℚ L) := by
    rw [onL, Matrix.charpoly_map, RH.ThesisCh4.charpoly_eq, RH.ThesisCh4.cpZ_factor, Polynomial.map_mul, Polynomial.map_map]
    congr 1
    simp
  have q0 : qbQ.map (algebraMap ℚ L) ≠ 0 := ((qbZ_monic.map _).map _).ne_zero
  have r0 : ((X - 3) * (X ^ 2 + X - 1) : L[X]) ≠ 0 := fun h => other_three x (by rw [h, eval_zero])
  rw [e, rootMultiplicity_mul (mul_ne_zero r0 q0), rootMultiplicity_eq_zero (other_three x), zero_add]
  exact rootMultiplicity_le_one_of_separable (qbQ_separable.map) _

/-- The waves of one matter tone are all multiples of one. -/
theorem one_wave {x : Ω} {v w : Fin 15 → L} (hv0 : v ≠ 0) (hv : onL brandt167 *ᵥ v = (x : L) • v) (hw : onL brandt167 *ᵥ w = (x : L) • w) : ∃ c : L, w = c • v := by
  have h1 := (LinearMap.finrank_eigenspace_le (Matrix.toLin' (onL brandt167)) (x : L))
  rw [Matrix.charpoly_toLin'] at h1
  have h2 := h1.trans (simple_tone x)
  have mv : ∀ {u : Fin 15 → L}, onL brandt167 *ᵥ u = (x : L) • u → u ∈ Module.End.eigenspace (Matrix.toLin' (onL brandt167)) (x : L) := fun hu =>
    Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hu])
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 h2
  obtain ⟨a, ha⟩ := hu ⟨v, mv hv⟩
  obtain ⟨b, hb⟩ := hu ⟨w, mv hw⟩
  have ha' : a • (u : Fin 15 → L) = v := congrArg Subtype.val ha
  have hb' : b • (u : Fin 15 → L) = w := congrArg Subtype.val hb
  have a0 : a ≠ 0 := fun h => hv0 (by rw [← ha', h, zero_smul])
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha', ← hb', smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one]

/-- A symmetry of the tones carries waves to waves. -/
theorem carry_wave (σ : Gal(L/ℚ)) (T : Matrix (Fin 15) (Fin 15) ℤ) {v : Fin 15 → L} {c : L} (h : onL T *ᵥ v = c • v) : onL T *ᵥ (fun i => σ (v i)) = σ c • fun i => σ (v i) := by
  funext i
  have e := RingHom.map_mulVec (σ : L →+* L) (onL T) v i
  have m : (onL T).map (σ : L →+* L) = onL T := by ext a b; simp [onL]
  rw [m, h] at e
  have e' : (onL T *ᵥ fun i => σ (v i)) i = (σ : L →+* L) ((c • v) i) := e.symm
  rw [e']; simp

/-- **What an operator of the network reads on a matter wave**: a number of the tone's own field, which is rational or gives the tone back. -/
theorem wave_value {T : Matrix (Fin 15) (Fin 15) ℤ} (hT : T * brandt167 = brandt167 * T) {x : Ω} {v : Fin 15 → L} (hv0 : v ≠ 0) (hv : onL brandt167 *ᵥ v = (x : L) • v) :
    ∃ c ∈ toneField x, onL T *ᵥ v = c • v ∧ (c ∈ (⊥ : IntermediateField ℚ L) ∨ ℚ⟮c⟯ = toneField x) := by
  have hT' : onL T * onL brandt167 = onL brandt167 * onL T := by
    have := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℤ => M.map (Int.castRingHom L)) hT
    simpa only [Matrix.map_mul] using this
  obtain ⟨c, hc⟩ := one_wave hv0 hv (w := onL T *ᵥ v) (by rw [mulVec_mulVec, ← hT', ← mulVec_mulVec, hv, mulVec_smul])
  have mem : c ∈ toneField x := by
    rw [← IsGalois.fixedField_fixingSubgroup (toneField x), IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have sx := (mem_fixing_iff _ σ).1 hσ
    have hs := carry_wave σ brandt167 hv
    rw [sx] at hs
    obtain ⟨k, hk⟩ := one_wave hv0 hv hs
    have s0 : (fun i => σ (v i)) ≠ 0 := fun h => hv0 (funext fun i => by simpa using congrFun h i)
    have e1 := carry_wave σ T hc
    have e2 : onL T *ᵥ (fun i => σ (v i)) = c • fun i => σ (v i) := by
      rw [hk, mulVec_smul, hc, smul_comm]
    have e3 : (σ c - c) • (fun i => σ (v i)) = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e3).resolve_right s0)
  exact ⟨c, mem, hc, whole_or_nothing mem⟩

/-- **A rational value is the same on all twelve**: if `T` has the rational value `c` on a wave of one matter tone, it has it on a wave of every other. -/
theorem same_on_all {T : Matrix (Fin 15) (Fin 15) ℤ} {x : Ω} {v : Fin 15 → L} (hv0 : v ≠ 0) (hv : onL brandt167 *ᵥ v = (x : L) • v) {c : L} (hc : c ∈ (⊥ : IntermediateField ℚ L))
    (h : onL T *ᵥ v = c • v) (y : Ω) : ∃ w : Fin 15 → L, w ≠ 0 ∧ onL brandt167 *ᵥ w = (y : L) • w ∧ onL T *ᵥ w = c • w := by
  obtain ⟨σ, hσ⟩ := transitive x y
  let τ : Gal(L/ℚ) := σ
  have e : τ (x : L) = y := congrArg Subtype.val hσ
  have f : τ c = c := by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hc
    exact τ.commutes r
  refine ⟨fun i => τ (v i), fun h => hv0 (funext fun i => by simpa using congrFun h i), ?_, ?_⟩
  · have := carry_wave τ brandt167 hv
    rwa [e] at this
  · have := carry_wave τ T h
    rwa [f] at this

/-- **No operator of the network has a golden value on a matter wave**: if `c` is its value and `g² = g + 1`, then `c ≠ a + b g` for rational `a`, `b ≠ 0`. -/
theorem no_golden_value {x : Ω} {c g : L} (hc : c ∈ toneField x) (hg : g ^ 2 = g + 1) (a : ℚ) {b : ℚ} (hb : b ≠ 0) : c ≠ algebraMap ℚ L a + algebraMap ℚ L b * g := by
  intro h
  have b0 : algebraMap ℚ L b ≠ 0 := (_root_.map_ne_zero _).2 hb
  have gm : g ∈ toneField x := by
    have e : g = (c - algebraMap ℚ L a) * (algebraMap ℚ L b)⁻¹ := by rw [h]; field_simp; ring
    rw [e]
    exact mul_mem (sub_mem hc (IntermediateField.algebraMap_mem _ a)) (inv_mem (IntermediateField.algebraMap_mem _ b))
  have m : 2 * g - 1 ∈ toneField x := sub_mem (mul_mem (ofNat_mem _ 2) gm) (one_mem _)
  exact no_sqrt_five m (by linear_combination 4 * hg)

end RH.NightMatter.MatterTones

end

#print axioms RH.NightMatter.MatterTones.tone_field_atom
#print axioms RH.NightMatter.MatterTones.whole_or_nothing
#print axioms RH.NightMatter.MatterTones.tells_all_or_none
#print axioms RH.NightMatter.MatterTones.no_sqrt_five
#print axioms RH.NightMatter.MatterTones.wave_value
#print axioms RH.NightMatter.MatterTones.same_on_all
#print axioms RH.NightMatter.MatterTones.no_golden_value
