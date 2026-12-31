import Vendor.Whole.Dec31.SU3Form.Statement

/-!
# A one-dimensional representation over `ℚ(√−7)`, of small order and ramified at `√−7` only, is seen at `2`

Tom, 2026-12-31: "Go for SU(3)".

`Character.lean` for representations of constantterm/gln's group: a one-dimensional representation `η` of `L` over `E` is a character of the idèle classes (`exists_hecke`), of finite order when `η` is, so `RH.SU3Form.eq_one_of_two` and `eq_one_of_sq` apply.

* **`oneDim_trivial`**: `η^m = 1` with `m` prime to `7`, unramified away from `√−7`, and either `m = 2` or `η = 1` on the Frobenius elements at a prime over `2`: then `η = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Form

open NumberField IsDedekindDomain Filter Topology Matrix
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Weil2 (IdeleClass atPlace IsCharacter Candidate)
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (Normalised IsFrobenius)
open RH.HeckeEulerStitch OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar}

theorem one_ext {U V : ComplexUnitaryGroup₂ 1} (h : U.val.trace = V.val.trace) : U = V := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.trace] using h

theorem trace_mul_one (U V : ComplexUnitaryGroup₂ 1) : (U * V).val.trace = U.val.trace * V.val.trace := by
  show (U.val * V.val).trace = _
  simp [Matrix.trace, Matrix.mul_apply]

theorem trace_one_one : (1 : ComplexUnitaryGroup₂ 1).val.trace = 1 := by
  show (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
  simp [Matrix.trace]

/-- The trace of a one-dimensional representation, as a homomorphism. -/
def tr1 (η : UnitaryRep (L.sub ε) 1) : L.sub ε →* ℂ where
  toFun z := (η z).val.trace
  map_one' := by rw [map_one, trace_one_one]
  map_mul' z w := by rw [map_mul, trace_mul_one]

theorem simple_one (η : UnitaryRep (L.sub ε) 1) : Simple fun z => (η z).val := by
  refine ⟨one_pos, fun V _ => ?_⟩
  have h : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  by_cases hV : V = ⊥
  · exact .inl hV
  · refine .inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le V) ?_))
    rw [h]; exact Nat.one_le_iff_ne_zero.2 fun h0 => hV (Submodule.finrank_eq_zero.1 h0)

/-- The cusp form on `GL₁` of a one-dimensional representation. -/
theorem exists_cuspidal (hR : ReciprocityClauses L K ε) (η : UnitaryRep (L.sub ε) 1) : ∃ π : CuspidalRep K, π.n = 1 ∧ L.IsParameter ε {π} η := by
  obtain ⟨P, hP, -⟩ := hR.bijection.automorphic 1 η
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 ((hR.bijection.cuspidal P 1 η hP).2 (simple_one η))
  obtain ⟨ρ', h'⟩ := hR.bijection.parameter {π}
  refine ⟨π, ?_, hP⟩
  have h1 := (h' 1).symm.trans (hP 1)
  rw [map_one, map_one, trace_one_one] at h1
  have h2 : ((1 : ComplexUnitaryGroup₂ (Isobaric.rank {π})).val).trace = (Isobaric.rank {π} : ℂ) := by
    show (1 : Matrix _ _ ℂ).trace = _
    rw [Matrix.trace_one, Fintype.card_fin]
  rw [h2] at h1
  have h3 : Isobaric.rank ({π} : Isobaric K) = π.n := by simp [Isobaric.rank]
  rw [h3] at h1
  exact_mod_cast h1

/-- A character of the idèle classes with values of finite order is a Hecke character. -/
def toHecke (χ : IdeleClass K →ₜ* Circle) {m : ℕ} (hm : 0 < m) (h : ∀ c, (χ c : ℂ) ^ m = 1) : HeckeCharacter K where
  character := ⟨(Circle.coeHom.comp χ.toMonoidHom).comp (QuotientGroup.mk' _), (show Continuous ((↑) : Circle → ℂ) by fun_prop).comp (χ.continuous.comp continuous_quotient_mk')⟩
  principal x := by
    show ((χ (QuotientGroup.mk _) : Circle) : ℂ) = 1
    have e : (QuotientGroup.mk (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) : IdeleClass K) = 1 := (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨x, rfl⟩)
    exact (congrArg (fun c => (χ c : ℂ)) e).trans (by rw [map_one, Circle.coe_one])
  finite_order := ⟨m, hm, fun x => h _⟩

/-- `E` has no real place. -/
theorem trivial_infinity (H : HeckeCharacter E) : TrivialAtInfinity H := (trivialAtInfinity_iff H).2 fun w hw => by
  have h := RH.OggTheorem.nrRealPlaces_qfield 7
  have : Nonempty {w : InfinitePlace E // w.IsReal} := ⟨⟨w, hw⟩⟩
  exact absurd h (Fintype.card_pos (α := {w : InfinitePlace E // w.IsReal})).ne'

theorem mem_sub_of_gal {F : Candidate} {z : L.Z} {w : F.W} (h : F.gal w = L.gal z) : w ∈ F.sub ε ↔ z ∈ L.sub ε := by
  rw [Candidate.sub, Langlands.sub, Subgroup.mem_comap, Subgroup.mem_comap]
  exact iff_of_eq (congrArg (· ∈ _) h)

theorem degree_div {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {v : Pl K} {g g₁ : WeilDeligne p} {j : ℕ} (h : HasDegree v g j) (h1 : HasDegree v g₁ 1) : HasDegree v (g * (g₁ ^ j)⁻¹) 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : (q v : ℝ) ≠ 0 := by
    show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  unfold HasDegree at *
  have e : (g * (g₁ ^ j)⁻¹).1.val.2.toAdd = g.1.val.2.toAdd - j * g₁.1.val.2.toAdd := by
    show (g.1.val.2 * ((g₁.1.val.2) ^ j)⁻¹).toAdd = _
    rw [toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul, sub_eq_add_neg]
  rw [e, zpow_sub₀ hp, h, mul_comm (j : ℤ), _root_.zpow_mul, zpow_natCast, h1, pow_one, pow_zero, div_self (pow_ne_zero _ hq)]

/-- **At an unramified place a one-dimensional representation has one root, its value on Frobenius.** -/
theorem satake_one (hR : ∀ ε : K →+* Qbar, ReciprocityClauses L K ε) {η : UnitaryRep (L.sub ε) 1} {π : CuspidalRep K} (hP : L.IsParameter ε {π} η) {v : Pl K} (hu : UnramifiedAt η v) {z₀ : L.sub ε} (hz : IsFrobenius L ε v z₀) :
    Satake {π} v {tr1 η z₀} := by
  obtain ⟨p, hp, x, g₁, hpl, h1, hx⟩ := hz
  refine ((hR _).satake p v {π} hpl _).2 fun g j hg hj => ?_
  have hz' : x⁻¹ * L.fin p g * x ∈ L.sub ε := by
    have := conj_mem_sub (ε := (L.gal x : Qbar →+* Qbar).comp ε) hg x⁻¹
    rw [inv_inv] at this
    have e : (L.gal x⁻¹ : Qbar →+* Qbar).comp ((L.gal x : Qbar →+* Qbar).comp ε) = ε := RingHom.ext fun a => by
      show L.gal x⁻¹ (L.gal x (ε a)) = ε a
      rw [map_inv]; exact (L.gal x).symm_apply_apply _
    rwa [e] at this
  set z' : L.sub ε := ⟨_, hz'⟩ with hz'd
  have e1 : L.fin p g = x * z'.val * x⁻¹ := by rw [hz'd]; group
  have h2 : η (z' * (z₀ ^ j)⁻¹) = 1 := by
    refine hu p x (g * (g₁ ^ j)⁻¹) _ hpl (degree_div hj h1) ?_
    rw [map_mul, map_inv, map_pow, e1, ← hx]
    show _ = x * (z'.val * (z₀.val ^ j)⁻¹) * x⁻¹
    rw [conj_pow]; group
  have h3 : tr1 η z' = tr1 η z₀ ^ j := by
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    show (η z').val.trace = _
    rw [h2]; exact map_pow (tr1 η) z₀ j
  rw [e1]
  refine ((hR ε).bijection.move {π} x z'.val).trans ((hP z').trans ?_)
  rw [show (η z').val.trace = tr1 η z' from rfl, h3]
  simp [powerSum]

/-- **A one-dimensional representation of `L` over `ℚ(√−7)`, of order prime to `7` and ramified at `√−7` only, is trivial if its square is, or if it is trivial at a prime over `2`.** -/
theorem oneDim_trivial {ε : E →+* Qbar} (hC : CharacterClauses L) (hR : ∀ ε : E →+* Qbar, ReciprocityClauses L E ε) (η : UnitaryRep (L.sub ε) 1) {m : ℕ} (hm0 : 0 < m) (hm : m.Coprime 7) (hη : ∀ z, tr1 η z ^ m = 1) (hu : ∀ v ≠ lam, UnramifiedAt η v)
    (h : m = 2 ∨ ∃ v : Pl E, (2 : 𝓞 E) ∈ v.asIdeal ∧ ∀ z, IsFrobenius L ε v z → tr1 η z = 1) (z : L.sub ε) : η z = 1 := by
  obtain ⟨π, h1, hP⟩ := exists_cuspidal (hR ε) η
  obtain ⟨χ, hχ⟩ := hC.characters E π h1
  obtain ⟨F, hon, θ, hsurj, hmat⟩ := hC.weil
  have key : ∀ c : IdeleClass E, ∃ z : L.sub ε, (χ c : ℂ) = tr1 η z := fun c => by
    obtain ⟨w, hw, rfl⟩ := hon E ε c
    obtain ⟨z, rfl⟩ := hsurj w
    have hz := (mem_sub_of_gal (hmat z).1).1 hw
    exact ⟨⟨z, hz⟩, ((hmat z).2 E ε χ π hχ hw).trans (hP ⟨z, hz⟩)⟩
  have hfin : ∀ c, (χ c : ℂ) ^ m = 1 := fun c => by obtain ⟨z, hz⟩ := key c; rw [hz, hη]
  set H := toHecke χ hm0 hfin with hH
  have hloc : ∀ (v : Pl E) x, ((finPart H (locIdele v x) : ℂˣ) : ℂ) = χ (atPlace v x) := fun v x => by
    rw [coe_finPart, ← ideleSingle_eq_finIncl_locIdele]; rfl
  have hψ : ∀ a, finPart H a ^ m = 1 := fun a => Units.ext (by rw [Units.val_pow_eq_pow_val, coe_finPart, Units.val_one]; exact hfin _)
  have ho := isOpen_ker_finPart H
  have hp : ∀ x, finPart H (principalIdele x) = 1 := finPart_principalIdele H (trivial_infinity H)
  have hat : ∀ v ≠ lam, ∀ z₀ : L.sub ε, IsFrobenius L ε v z₀ → CharUnramifiedAt (finPart H) v ∧ ((finPart H (locIdele v (uniformizer v)) : ℂˣ) : ℂ) = tr1 η z₀ := fun v hv z₀ hz => by
    obtain ⟨h2, h3⟩ := (hC.satake E χ π v (uniformizer v) _ hχ (v_uniformizer v)).1 (satake_one hR hP (hu v hv) hz)
    exact ⟨fun u hu' => Units.ext (by rw [hloc, h2 u hu', Circle.coe_one, Units.val_one]), by rw [hloc]; exact (Multiset.singleton_inj.1 h3).symm⟩
  have hur : ∀ v ≠ lam, CharUnramifiedAt (finPart H) v := fun v hv => by
    obtain ⟨z₀, hz⟩ := hC.frobenius E ε v
    exact (hat v hv z₀ hz).1
  have h1' : finPart H = 1 := by
    rcases h with rfl | ⟨v, h2, h3⟩
    · exact eq_one_of_sq ho hp hur hψ
    · have hv : v ≠ lam := by
        rintro rfl
        exact not_mem_lam_of (n := 2) (by norm_num) (by exact_mod_cast h2)
      obtain ⟨z₀, hz⟩ := hC.frobenius E ε v
      have h4 : finPart H (locIdele v (uniformizer v)) = 1 := Units.ext (by rw [(hat v hv z₀ hz).2, h3 z₀ hz, Units.val_one])
      exact eq_one_of_two ho hp hur hm hψ h2 fun x => by rw [CharUnramifiedAt.apply_locIdele_eq_zpow (hur v hv) x, h4, _root_.one_zpow]
  have hw : θ z.val ∈ F.sub ε := (mem_sub_of_gal (hmat z.val).1).2 z.2
  have h5 := ((hmat z.val).2 E ε χ π hχ hw).trans (hP z)
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (F.artin ε (θ z.val))
  have h6 : (χ (F.artin ε (θ z.val)) : ℂ) = 1 := by
    rw [← hx]
    show H.character x = 1
    rw [character_eq_finPart H (trivial_infinity H), h1', MonoidHom.one_apply, Units.val_one]
  exact one_ext (by rw [trace_one_one, ← h5, h6])

end RH.SU3Form

end

#print axioms RH.SU3Form.oneDim_trivial
