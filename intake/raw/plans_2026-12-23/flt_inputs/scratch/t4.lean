import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional
import Vendor.FLT.Theorems.Thm_ModularCurve_nonempty_modularPolynomialData
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_eval_jqNModC_mul_eq_zero
import Vendor.FLT.Definitions.Def_ModularCurve_CharLSpecialFibreLevelNDictionary
import Mathlib.FieldTheory.AlgebraicClosure

open ModularCurve Polynomial

theorem ringHom_isIntegral_of_adjoin {k L B : Type*} [Field k] [Field L] [Algebra k L] [Field B]
    [Algebra k B] (S : Set L) (f : B →ₐ[k] IntermediateField.adjoin k S) (G : B →+* L)
    (hG : ∀ b, ((f b : IntermediateField.adjoin k S) : L) = G b)
    (hS : ∀ s ∈ S, ∃ p : Polynomial B, p ≠ 0 ∧ p.eval₂ G s = 0) :
    f.toRingHom.IsIntegral := by
  letI : Algebra B L := G.toAlgebra
  haveI : IsScalarTower k B L := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k L c = G (algebraMap k B c)
    rw [← hG, f.commutes]; rfl
  have hle : IntermediateField.adjoin k S ≤ (algebraicClosure B L).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨p, hp0, hp⟩ := hS s hs
    exact mem_algebraicClosure_iff.2 ⟨p, hp0, hp⟩
  intro x
  obtain ⟨p, hpm, hp⟩ := mem_algebraicClosure_iff'.1 (hle x.2)
  refine ⟨p, hpm, Subtype.val_injective ?_⟩
  have := Polynomial.hom_eval₂ p f.toRingHom (IntermediateField.adjoin k S).val.toRingHom x
  have e : (IntermediateField.adjoin k S).val.toRingHom.comp f.toRingHom = G := RingHom.ext hG
  rw [e] at this
  exact this.trans hp

theorem phiAt_ne_zero {k : Type*} [Field k] {N q : ℕ} [NeZero N] [NeZero q]
    (data : ModularPolynomialData q) (b : modularFunctionFieldC k N)
    (hb : Transcendental k (b : LaurentSeries k)) :
    data.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (modularFunctionFieldC k N))) (C b) ≠ 0 := by
  intro h
  have h1 := congrArg (fun P => (modularFunctionFieldC k N).val (Polynomial.eval 0 P)) h
  simp only [map_zero, Polynomial.eval_zero] at h1
  rw [← Polynomial.coe_evalRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply,
    Polynomial.hom_eval₂] at h1
  have e : (((modularFunctionFieldC k N).val : modularFunctionFieldC k N →+* LaurentSeries k).comp
      (Polynomial.evalRingHom 0)).comp
      (Polynomial.mapRingHom (Int.castRingHom (modularFunctionFieldC k N))) =
      (Int.castRingHom (LaurentSeries k)).comp (Polynomial.evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  rw [e, ← Polynomial.eval₂_map] at h1
  simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    AlgHom.coe_toRingHom, IntermediateField.coe_val] at h1
  have hmon : (data.Φ.map (Polynomial.evalRingHom 0)).Monic := data.monic.map _
  apply hb
  refine ⟨(data.Φ.map (Polynomial.evalRingHom 0)).map (algebraMap ℤ k), (hmon.map _).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    RingHom.ext_int ((algebraMap k (LaurentSeries k)).comp (algebraMap ℤ k))
      (Int.castRingHom (LaurentSeries k))]
  exact h1

theorem alpha_integral (k : Type*) [Field k] (N q : ℕ) [NeZero N] [NeZero q] :
    HeckeAlphaCIntegral k N q := by
  obtain ⟨data⟩ := nonempty_modularPolynomialData q
  unfold HeckeAlphaCIntegral
  refine ringHom_isIntegral_of_adjoin
    ({jqModC k, jqNModC k N, jqNModC k q, jqNModC k (N * q)} : Set (LaurentSeries k))
    (heckeAlphaC k N q) (algebraMap (modularFunctionFieldC k N) (LaurentSeries k))
    (fun b => coe_heckeAlphaC k N q b) ?_
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨X - C (jGeomGen k N), X_sub_C_ne_zero _, by simp⟩
  · exact ⟨X - C (jNGeomGen k N), X_sub_C_ne_zero _, by simp⟩
  · refine ⟨data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom _) (jGeomGen k N)),
      (data.monic.map _).ne_zero, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap (modularFunctionFieldC k N) (LaurentSeries k)).comp
        (Polynomial.eval₂RingHom (Int.castRingHom _) (jGeomGen k N)) =
        (Polynomial.aeval (R := ℤ) (jqNModC k 1)).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    rw [e]
    have := data.eval_jqNModC_mul_eq_zero k 1
    rwa [show jqNModC k (1 * q) = jqNModC k q from qExpand_congr (one_mul q) _] at this
  · refine ⟨data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom _) (jNGeomGen k N)),
      (data.monic.map _).ne_zero, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap (modularFunctionFieldC k N) (LaurentSeries k)).comp
        (Polynomial.eval₂RingHom (Int.castRingHom _) (jNGeomGen k N)) =
        (Polynomial.aeval (R := ℤ) (jqNModC k N)).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    rw [e]
    exact data.eval_jqNModC_mul_eq_zero k N

theorem beta_integral (k : Type*) [Field k] (N q : ℕ) [NeZero N] [NeZero q] :
    HeckeBetaCIntegral k N q := by
  obtain ⟨data⟩ := nonempty_modularPolynomialData q
  unfold HeckeBetaCIntegral
  let G : modularFunctionFieldC k N →+* LaurentSeries k :=
    (qExpand k q).comp (algebraMap (modularFunctionFieldC k N) (LaurentSeries k))
  have hG : ∀ b : modularFunctionFieldC k N, G b = qExpand k q (b : LaurentSeries k) := fun _ => rfl
  have hGj : G (jGeomGen k N) = jqNModC k q := rfl
  have hGjN : G (jNGeomGen k N) = jqNModC k (N * q) := by
    rw [hG, coe_jNGeomGen]
    unfold jqNModC
    rw [qExpand_qExpand]
    exact qExpand_congr (Nat.mul_comm q N) _
  -- `Φ(T, G b)` evaluated at `u` is `Φ(u, G b)`
  have hev : ∀ (b : modularFunctionFieldC k N) (u : LaurentSeries k),
      (data.Φ.eval₂ (Polynomial.mapRingHom (Int.castRingHom (modularFunctionFieldC k N))) (C b)).eval₂
        G u = data.Φ.eval₂ (Polynomial.aeval (R := ℤ) u).toRingHom (G b) := by
    intro b u
    rw [← Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    · apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    · simp
  refine ringHom_isIntegral_of_adjoin
    ({jqModC k, jqNModC k N, jqNModC k q, jqNModC k (N * q)} : Set (LaurentSeries k))
    (heckeBetaC k N q) G (fun b => coe_heckeBetaC k N q b) ?_
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · refine ⟨_, phiAt_ne_zero data (jGeomGen k N) ?_, ?_⟩
    · rw [coe_jGeomGen]; exact transcendental_jqModC k
    · rw [hev, hGj]
      have := data.eval_jqNModC_mul_eq_zero k 1
      rwa [show jqNModC k (1 * q) = jqNModC k q from qExpand_congr (one_mul q) _,
        jqNModC_one] at this
  · refine ⟨_, phiAt_ne_zero data (jNGeomGen k N) ?_, ?_⟩
    · rw [coe_jNGeomGen]; exact transcendental_jqNModC k N
    · rw [hev, hGjN]
      exact data.eval_jqNModC_mul_eq_zero k N
  · exact ⟨X - C (jGeomGen k N), X_sub_C_ne_zero _, by rw [eval₂_sub, eval₂_X, eval₂_C, hGj, sub_self]⟩
  · exact ⟨X - C (jNGeomGen k N), X_sub_C_ne_zero _, by rw [eval₂_sub, eval₂_X, eval₂_C, hGjN, sub_self]⟩

#print axioms alpha_integral
#print axioms beta_integral
