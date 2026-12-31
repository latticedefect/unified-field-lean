import Vendor.Whole.Dec31.SU3Form.OneDim

/-!
# A monomial representation permutes three lines

Tom, 2026-12-31: "Go for SU(3)".

If the image of a representation of dimension 3 is monomial (constantterm/gln's `Monomial`), each element permutes three lines. Here that is made a continuous homomorphism to `S₃`, and its two characters: the sign, and, once every permutation is even, the rotation `ω^k`.

* `perm`, `perm_continuous`; `trace_eq_zero`: a permutation with no fixed line has trace `0`.
* **`not_monomial`**: over `E = ℚ(√−7)` a simple representation of dimension 3, unramified away from `√−7`, whose trace is not `0` on the Frobenius elements at a prime over `2`, is not monomial. The sign is trivial by `oneDim_trivial` with `m = 2`. The rotation is `1` at that prime, since an even permutation with a fixed line is the identity; so it is trivial, with `m = 3`; and then a line is stable.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Form

open NumberField Filter Topology Matrix
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Sato2 (Monomial)
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (IsFrobenius)

/-! ## 1. The permutation of a monomial matrix -/

theorem col_ne {d : ℕ} (U : ComplexUnitaryGroup₂ d) (j : Fin d) : ∃ i, U.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 U.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp [h] at h1

def IsPerm {d : ℕ} (U : ComplexUnitaryGroup₂ d) (σ : Equiv.Perm (Fin d)) : Prop := ∀ i j, i ≠ σ j → U.val i j = 0

theorem IsPerm.ne {d : ℕ} {U : ComplexUnitaryGroup₂ d} {σ : Equiv.Perm (Fin d)} (h : IsPerm U σ) (j : Fin d) : U.val (σ j) j ≠ 0 := by
  obtain ⟨i, hi⟩ := col_ne U j
  by_cases e : i = σ j
  · exact e ▸ hi
  · exact absurd (h i j e) hi

theorem IsPerm.eq_of_ne {d : ℕ} {U : ComplexUnitaryGroup₂ d} {σ : Equiv.Perm (Fin d)} (h : IsPerm U σ) {i j : Fin d} (hi : U.val i j ≠ 0) : i = σ j := by
  by_contra e; exact hi (h i j e)

theorem IsPerm.mul {d : ℕ} {U V : ComplexUnitaryGroup₂ d} {σ τ ν : Equiv.Perm (Fin d)} (hU : IsPerm U σ) (hV : IsPerm V τ) (hUV : IsPerm (U * V) ν) : ν = σ * τ := by
  refine Equiv.ext fun j => (hUV.eq_of_ne (i := σ (τ j)) ?_).symm
  have e : (U * V).val (σ (τ j)) j = U.val (σ (τ j)) (τ j) * V.val (τ j) j := by
    show (U.val * V.val) _ _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
    · intro k _ hk; rw [hV k j hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]; exact mul_ne_zero (hU.ne _) (hV.ne _)

theorem IsPerm.trace_eq_zero {d : ℕ} {U : ComplexUnitaryGroup₂ d} {σ : Equiv.Perm (Fin d)} (h : IsPerm U σ) (hσ : ∀ i, σ i ≠ i) : U.val.trace = 0 :=
  Finset.sum_eq_zero fun i _ => h i i (hσ i).symm

/-! ## 2. The homomorphism -/

variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] {d : ℕ}

/-- `ρ` in the basis `V`. -/
def conjRep (ρ : UnitaryRep Z d) (V : ComplexUnitaryGroup₂ d) (z : Z) : ComplexUnitaryGroup₂ d := V⁻¹ * ρ z * V

theorem conjRep_mul (ρ : UnitaryRep Z d) (V : ComplexUnitaryGroup₂ d) (z w : Z) : conjRep ρ V (z * w) = conjRep ρ V z * conjRep ρ V w := by
  unfold conjRep; rw [map_mul]; group

theorem conjRep_trace (ρ : UnitaryRep Z d) (V : ComplexUnitaryGroup₂ d) (z : Z) : (conjRep ρ V z).val.trace = (ρ z).val.trace := by
  have e2 : V.val * (V⁻¹ : ComplexUnitaryGroup₂ d).val = 1 := congrArg Subtype.val (mul_inv_cancel V)
  show ((V⁻¹ : ComplexUnitaryGroup₂ d).val * (ρ z).val * V.val).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e2, Matrix.one_mul]

variable {ρ : UnitaryRep Z d} {V : ComplexUnitaryGroup₂ d} {σ : Z → Equiv.Perm (Fin d)} (hσ : ∀ z, IsPerm (conjRep ρ V z) (σ z))
include hσ

theorem σ_mul (z w : Z) : σ (z * w) = σ z * σ w := (hσ z).mul (hσ w) (conjRep_mul ρ V z w ▸ hσ (z * w))

theorem σ_one_of {z : Z} (h : ρ z = 1) : σ z = 1 := Equiv.ext fun j => ((hσ z).eq_of_ne (i := j) (by
  have e : conjRep ρ V z = 1 := by unfold conjRep; rw [h]; group
  rw [e]; show (1 : Matrix (Fin d) (Fin d) ℂ) j j ≠ 0
  rw [Matrix.one_apply_eq]; exact one_ne_zero)).symm

theorem σ_locallyConstant : IsLocallyConstant σ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  have hc : Continuous fun w => (conjRep ρ V w).val := continuous_subtype_val.comp ((continuous_const.mul ρ.continuous).mul continuous_const)
  have h : ∀ j, ∀ᶠ w in 𝓝 z, (conjRep ρ V w).val (σ z j) j ≠ 0 := fun j =>
    ((continuous_apply j).comp ((continuous_apply (σ z j)).comp hc)).continuousAt.eventually_ne ((hσ z).ne j)
  filter_upwards [eventually_all.2 h] with w hw
  exact Equiv.ext fun j => ((hσ w).eq_of_ne (hw j)).symm

/-- A function of the permutation that is multiplicative with values of norm one is a one-dimensional representation. -/
def charOf (c : Equiv.Perm (Fin d) → ℂ) (h1 : c 1 = 1) (hm : ∀ z w, c (σ z * σ w) = c (σ z) * c (σ w)) (hn : ∀ τ, ‖c τ‖ = 1) : UnitaryRep Z 1 where
  toFun z := ⟨!![c (σ z)], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.star_apply, Matrix.one_apply_eq]
    show c (σ z) * star (c (σ z)) = 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num⟩
  map_one' := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show c (σ 1) = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [σ_one_of hσ (map_one ρ), h1, Matrix.one_apply_eq]
  map_mul' z w := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show c (σ (z * w)) = (!![c (σ z)] * !![c (σ w)] : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [σ_mul hσ, hm]; simp [Matrix.mul_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ((σ_locallyConstant hσ).comp c).continuous

theorem charOf_trace (c : Equiv.Perm (Fin d) → ℂ) (h1 hm hn) (z : Z) : ((charOf hσ c h1 hm hn) z).val.trace = c (σ z) := by
  show (!![c (σ z)] : Matrix (Fin 1) (Fin 1) ℂ).trace = _
  simp [Matrix.trace]

omit hσ

/-! ## 3. `S₃` -/

def signC (τ : Equiv.Perm (Fin 3)) : ℂ := ((Equiv.Perm.sign τ : ℤˣ) : ℤ)

/-- The rotation of an even permutation. -/
def rot (τ : Equiv.Perm (Fin 3)) : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3) ^ (τ 0).val

theorem omega_cube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one

theorem rot_cube (τ : Equiv.Perm (Fin 3)) : rot τ ^ 3 = 1 := by unfold rot; rw [← pow_mul, mul_comm (τ 0).val 3, pow_mul, omega_cube, one_pow]

theorem even_shift : ∀ τ ν : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 → Equiv.Perm.sign ν = 1 → ((τ * ν) 0).val % 3 = ((τ 0).val + (ν 0).val) % 3 := by decide

theorem even_fixed : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 → (∃ i, τ i = i) → τ = 1 := by decide

theorem even_zero : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 → τ 0 = 0 → τ = 1 := by decide

theorem rot_mul {τ ν : Equiv.Perm (Fin 3)} (h1 : Equiv.Perm.sign τ = 1) (h2 : Equiv.Perm.sign ν = 1) : rot (τ * ν) = rot τ * rot ν := by
  unfold rot
  rw [← pow_add, pow_eq_pow_mod _ omega_cube, even_shift τ ν h1 h2, ← pow_eq_pow_mod _ omega_cube]

theorem rot_one {τ : Equiv.Perm (Fin 3)} (h : rot τ = 1) : τ 0 = 0 := by
  have h1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one_iff_dvd (τ 0).val |>.1 h
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h1 (τ 0).isLt)

/-! ## 4. The representation of the form is not monomial -/

variable {L : Langlands} {ε : E →+* Qbar}

/-- **It is not monomial.** -/
theorem not_monomial (hC : CharacterClauses L) (hR : ∀ ε : E →+* Qbar, ReciprocityClauses L E ε) {ρ : UnitaryRep (L.sub ε) 3} (hs : Simple fun z => (ρ z).val) (hu : ∀ v ≠ lam, UnramifiedAt ρ v)
    (h2 : ∃ v : Pl E, (2 : 𝓞 E) ∈ v.asIdeal ∧ ∀ z, IsFrobenius L ε v z → (ρ z).val.trace ≠ 0) : ¬Monomial (img ρ) := by
  rintro ⟨V, hV, -⟩
  choose σ hσ using fun z : L.sub ε => hV (ρ z) ⟨z, rfl⟩
  have hσ : ∀ z, IsPerm (conjRep ρ V z) (σ z) := hσ
  -- the sign
  let η := charOf hσ signC (by simp [signC]) (fun z w => by simp [signC]) fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [signC, h]
  have ht : ∀ z, (η z).val.trace = signC (σ z) := fun z => charOf_trace hσ _ _ _ _ z
  have ev : ∀ z, Equiv.Perm.sign (σ z) = 1 := fun z => by
    have h := oneDim_trivial hC hR η (m := 2) (by norm_num) (by norm_num) (fun z => by
      show (η z).val.trace ^ 2 = 1
      rw [ht]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ z)) with h | h <;> simp [signC, h])
      (fun v hv p _ x g z hp hd hx => one_ext (by rw [ht, σ_one_of hσ (hu v hv p x g z hp hd hx), trace_one_one]; simp [signC])) (.inl rfl) z
    have h' := ht z
    rw [h, trace_one_one] at h'
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ z)) with h | h
    · exact h
    · rw [signC, h] at h'; norm_num at h'
  -- the rotation
  let η' := charOf hσ rot (by simp [rot]) (fun z w => rot_mul (ev z) (ev w)) fun τ => Complex.norm_eq_one_of_pow_eq_one (rot_cube τ) (by norm_num)
  have ht' : ∀ z, (η' z).val.trace = rot (σ z) := fun z => charOf_trace hσ _ _ _ _ z
  have h3 : ∀ z, σ z = 1 := fun z => by
    have h := oneDim_trivial hC hR η' (m := 3) (by norm_num) (by norm_num) (fun z => by
      show (η' z).val.trace ^ 3 = 1
      rw [ht']; exact rot_cube _)
      (fun v hv p _ x g z hp hd hx => one_ext (by rw [ht', σ_one_of hσ (hu v hv p x g z hp hd hx), trace_one_one]; simp [rot]))
      (.inr (h2.imp fun v hv => ⟨hv.1, fun z hz => by
        have hfix : ∃ i, σ z i = i := by
          by_contra hne
          push Not at hne
          exact hv.2 z hz ((conjRep_trace ρ V z).symm.trans ((hσ z).trace_eq_zero hne))
        show (η' z).val.trace = 1
        rw [ht', even_fixed _ (ev z) hfix]; simp [rot]⟩)) z
    refine even_zero _ (ev z) (rot_one ?_)
    rw [← ht' z, h, trace_one_one]
  -- a stable line
  let e : Fin 3 → ℂ := V.val *ᵥ Pi.single 0 1
  have hst : ∀ z, (ρ z).val *ᵥ e = (conjRep ρ V z).val 0 0 • e := fun z => by
    have h4 : (ρ z).val * V.val = V.val * (conjRep ρ V z).val := by
      have : ρ z * V = V * conjRep ρ V z := by unfold conjRep; group
      exact congrArg Subtype.val this
    have h5 : (conjRep ρ V z).val *ᵥ Pi.single 0 1 = (conjRep ρ V z).val 0 0 • Pi.single 0 1 := by
      funext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · rw [hi, Pi.single_eq_same, mul_one]
      · rw [hσ z i 0 (by rw [h3 z]; exact hi), Pi.single_eq_of_ne hi, mul_zero]
    show (ρ z).val *ᵥ (V.val *ᵥ _) = _ • (V.val *ᵥ _)
    rw [Matrix.mulVec_mulVec, h4, ← Matrix.mulVec_mulVec, h5, Matrix.mulVec_smul]
  have he : e ≠ 0 := fun h0 => by
    have h6 : (V⁻¹ : ComplexUnitaryGroup₂ 3).val *ᵥ e = Pi.single 0 1 := by
      show _ *ᵥ (V.val *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, show (V⁻¹ : ComplexUnitaryGroup₂ 3).val * V.val = 1 from congrArg Subtype.val (inv_mul_cancel V), Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h6
    have h9 := congrFun h6 0
    simp at h9
  rcases hs.2 (Submodule.span ℂ {e}) (fun z x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [Matrix.mulVec_smul, hst z]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))) with h7 | h7
  · exact he (Submodule.span_singleton_eq_bot.1 h7)
  · have h8 := finrank_span_singleton (K := ℂ) he
    rw [h7, finrank_top] at h8
    simp at h8

end RH.SU3Form

end

#print axioms RH.SU3Form.not_monomial
