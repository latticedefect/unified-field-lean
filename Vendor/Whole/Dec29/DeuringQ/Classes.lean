import Vendor.Whole.Dec29.DeuringCount.Upper

/-!
# Models and classes over a finite field `F`, and the bound from an injection

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`, step 3 (Deuring over `𝔽_q`);
plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.Classes` and the bound of `RH.DeuringCount.Upper`, over an arbitrary finite field `F` of characteristic
`p ≥ 5` with `q = #F` elements in place of `ZMod p`:

* the units `u ∈ Fˣ` act on the nonsingular short models by `(u⁴A, u⁶B)`; the trace is constant on orbits
  (`RH.WeilFamily.traceOfFrobenius_scale`), orbits are `F`-isomorphism classes (`exists_smul_eq_iff_variableChangeF`),
  stabilizers are `Aut_F(E)` (`natCard_stabilizer_eq_autF`);
* **`card_modelsWithTrace_eq_classesF`**: `#{models with trace t} = (q − 1) · Σ_{[E], a_E = t} 1/#Aut_F(E)`;
* `DeuringInjectionF p F`: for `t² < 4q` and `p ∤ t`, the classes of trace `t` inject into the reduced forms of
  discriminant `t² − 4q` with `formAut ≤ #Aut_F`;
* **`deuringUpperF_of_deuringInjectionF`**: the injection gives Deuring's upper bound
  `#{models with trace t} ≤ (q − 1)/2 · H(4q − t²)` (`RH.DeuringCount.sum_inv_formAut`, `mem_reducedForms`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MulAction RH.TowerCancellation RH.WeilES

namespace RH.DeuringQ

/-! ## The action -/

section Field

variable (F : Type) [Field F]

/-- The nonsingular short models `(A, B) ∈ F²`, `4A³ + 27B² ≠ 0`. -/
abbrev ModelF : Type := {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0}

/-- `u • (A, B) = (u⁴A, u⁶B)`. -/
def scaleModelF (u : Fˣ) (x : ModelF F) : ModelF F :=
  ⟨((u : F) ^ 4 * x.1.1, (u : F) ^ 6 * x.1.2), by
    have hu : (u : F) ≠ 0 := u.ne_zero
    rw [show 4 * ((u : F) ^ 4 * x.1.1) ^ 3 + 27 * ((u : F) ^ 6 * x.1.2) ^ 2 =
      (u : F) ^ 12 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hu) x.2⟩

instance : MulAction Fˣ (ModelF F) where
  smul := scaleModelF F
  one_smul x := by
    apply Subtype.ext
    simp [HSMul.hSMul, SMul.smul, scaleModelF]
  mul_smul u v x := by
    apply Subtype.ext
    simp only [HSMul.hSMul, SMul.smul, scaleModelF, Units.val_mul]
    ext <;> simp <;> ring

theorem smul_valF (u : Fˣ) (x : ModelF F) :
    (u • x).1 = ((u : F) ^ 4 * x.1.1, (u : F) ^ 6 * x.1.2) := rfl

/-- The trace of Frobenius of a model, `#F + 1 − #E(F)`. -/
def traceF (x : ModelF F) : ℤ := (shortW x.1.1 x.1.2).traceOfFrobenius

/-- The short curve of a model. -/
abbrev curveF (x : ModelF F) : WeierstrassCurve F := shortW x.1.1 x.1.2

/-- The change of variables `(u⁻¹, 0, 0, 0)` carries `curveF x` to `curveF (u • x)`. -/
def unitChangeF (u : Fˣ) : WeierstrassCurve.VariableChange F := ⟨u⁻¹, 0, 0, 0⟩

theorem unitChange_smulF (u : Fˣ) (x : ModelF F) : unitChangeF F u • curveF F x = curveF F (u • x) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [unitChangeF, curveF, shortW, smul_valF, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]

/-- The automorphisms of `curveF x` over `F`: the changes of variables fixing it. -/
abbrev AutF (x : ModelF F) : Type := {C : WeierstrassCurve.VariableChange F // C • curveF F x = curveF F x}

/-- The `F`-isomorphism classes of elliptic curves over `F`. -/
abbrev ClsF : Type := orbitRel.Quotient Fˣ (ModelF F)

/-- The trace of a class. -/
def traceClsF (ω : ClsF F) : ℤ := traceF F ω.out

end Field

/-! ## Characteristic `p ≥ 5` -/

section Char

variable (p : ℕ) (F : Type) [Field F] [CharP F p]

theorem ringChar_ne_two_F (h5 : 5 ≤ p) : ringChar F ≠ 2 := by
  rw [ringChar.eq F p]; omega

theorem two_ne_zero_F (h5 : 5 ≤ p) : (2 : F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_F p F h5)

theorem three_ne_zero_F (h5 : 5 ≤ p) : (3 : F) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- A change of variables between short models has `r = s = t = 0`. -/
theorem variableChange_shortWF (h5 : 5 ≤ p) (C : WeierstrassCurve.VariableChange F) {a b a' b' : F}
    (h : C • shortW a b = shortW a' b') :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ a' = (C.u⁻¹ : Fˣ) ^ 4 * a ∧ b' = (C.u⁻¹ : Fˣ) ^ 6 * b := by
  have h2 := two_ne_zero_F p F h5
  have h3 := three_ne_zero_F p F h5
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have e1 := congrArg WeierstrassCurve.a₁ h
  have e2 := congrArg WeierstrassCurve.a₂ h
  have e3 := congrArg WeierstrassCurve.a₃ h
  have e4 := congrArg WeierstrassCurve.a₄ h
  have e6 := congrArg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
    shortW] at e1 e2 e3 e4 e6
  have hs : C.s = 0 := by
    have : (2 : F) * C.s = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h2
  have hr : C.r = 0 := by
    rw [hs] at e2
    have : (3 : F) * C.r = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd ((pow_eq_zero_iff (by norm_num)).1 h) hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h3
  have ht : C.t = 0 := by
    rw [hr] at e3
    have : (2 : F) * C.t = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd ((pow_eq_zero_iff (by norm_num)).1 h) hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨hr, hs, ht, ?_, ?_⟩
  · rw [hr, hs, ht] at e4; rw [← e4]; ring
  · rw [hr, ht] at e6; rw [← e6]; ring

/-- **Two models lie in one orbit exactly when their curves are isomorphic over `F`.** -/
theorem exists_smul_eq_iff_variableChangeF (h5 : 5 ≤ p) (x y : ModelF F) :
    (∃ u : Fˣ, u • x = y) ↔ ∃ C : WeierstrassCurve.VariableChange F, C • curveF F x = curveF F y := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨unitChangeF F u, unitChange_smulF F u x⟩
  · rintro ⟨C, hC⟩
    obtain ⟨-, -, -, ha, hb⟩ := variableChange_shortWF p F h5 C hC
    refine ⟨C.u⁻¹, Subtype.ext ?_⟩
    rw [smul_valF, ← ha, ← hb]

/-- **The stabilizer of a model is the automorphism group of its curve.** -/
theorem natCard_stabilizer_eq_autF (h5 : 5 ≤ p) (x : ModelF F) :
    Nat.card (stabilizer Fˣ x) = Nat.card (AutF F x) := by
  refine Nat.card_congr
    { toFun := fun u => ⟨unitChangeF F u, by rw [unitChange_smulF, u.2]⟩
      invFun := fun C => ⟨C.1.u⁻¹, by
        obtain ⟨-, -, -, ha, hb⟩ := variableChange_shortWF p F h5 C.1 C.2
        show (C.1.u⁻¹ : Fˣ) • x = x
        exact Subtype.ext (by rw [smul_valF]; exact Prod.ext ha.symm hb.symm)⟩
      left_inv := fun u => by
        apply Subtype.ext
        simp [unitChangeF]
      right_inv := fun C => by
        obtain ⟨hr, hs, ht, -, -⟩ := variableChange_shortWF p F h5 C.1 C.2
        apply Subtype.ext
        show unitChangeF F C.1.u⁻¹ = C.1
        rcases C with ⟨⟨u, r, s, t⟩, hC⟩
        simp only at hr hs ht
        simp [unitChangeF, hr, hs, ht] }

end Char

/-! ## Orbit–stabilizer -/

section Fin

variable (F : Type) [Field F] [Fintype F]

instance instFintypeClsF : Fintype (ClsF F) := Fintype.ofFinite _

theorem card_unitsF : Nat.card Fˣ = Fintype.card F - 1 := by
  rw [Nat.card_units F, Nat.card_eq_fintype_card]

/-- Orbit–stabilizer: `#orbit(x) · #Aut(x) = q − 1`. -/
theorem ncard_orbit_mulF (x : ModelF F) :
    (orbit Fˣ x).ncard * Nat.card (stabilizer Fˣ x) = Fintype.card F - 1 := by
  rw [← index_stabilizer, Subgroup.index_mul_card, card_unitsF]

variable [DecidableEq F]

/-- **The models over `F` with trace `t`**: at `F = GaloisField p n` with `Fintype.ofFinite` and `Classical.decEq`,
the same term as `RH.TowerShape.models p n t`. -/
def modelsWithTraceF (t : ℤ) : Finset (F × F) :=
  Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ (shortW ab.1 ab.2).traceOfFrobenius = t

/-- The models with trace `t`, as a `Finset` of `ModelF F`. -/
def modelsTF (t : ℤ) : Finset (ModelF F) := univ.filter fun x => traceF F x = t

theorem card_modelsTF (t : ℤ) : (modelsTF F t).card = (modelsWithTraceF F t).card := by
  refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h) (fun ab hab => ?_)
  · simp only [modelsTF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [modelsWithTraceF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x.2, hx⟩
  · simp only [modelsWithTraceF, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact ⟨⟨ab, hab.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab.2⟩, rfl⟩

end Fin

section Classes

variable (p : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]

/-- **The trace is constant on orbits.** -/
theorem trace_smulF (h5 : 5 ≤ p) (u : Fˣ) (x : ModelF F) : traceF F (u • x) = traceF F x := by
  unfold traceF
  rw [smul_valF]
  exact RH.WeilFamily.traceOfFrobenius_scale (ringChar_ne_two_F p F h5) u.ne_zero _ _ x.2

theorem traceClsF_mk (h5 : 5 ≤ p) (x : ModelF F) : traceClsF F (Quotient.mk'' x) = traceF F x := by
  unfold traceClsF
  have h : (Quotient.mk'' (Quotient.out (Quotient.mk'' x : ClsF F)) : ClsF F) = Quotient.mk'' x := Quotient.out_eq' _
  rw [Quotient.eq''] at h
  obtain ⟨u, hu⟩ := h
  rw [← hu, trace_smulF p F h5]

/-- **`#{models with trace t} = (q − 1) · Σ_{[E], a_E = t} 1/#Aut_F(E)`.** -/
theorem card_modelsWithTrace_eq_classesF (h5 : 5 ≤ p) (t : ℤ) :
    ((modelsWithTraceF F t).card : ℚ) =
      ((Fintype.card F : ℚ) - 1) * ∑ ω ∈ univ.filter (fun ω : ClsF F => traceClsF F ω = t),
        (1 : ℚ) / Nat.card (AutF F ω.out) := by
  classical
  rw [← card_modelsTF]
  have hmaps : ((modelsTF F t : Set (ModelF F))).MapsTo (fun x => (Quotient.mk'' x : ClsF F))
      ((univ.filter fun ω : ClsF F => traceClsF F ω = t : Finset (ClsF F)) : Set (ClsF F)) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, modelsTF] at hx ⊢
    rw [traceClsF_mk p F h5, hx]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  have hfib : (modelsTF F t).filter (fun x => (Quotient.mk'' x : ClsF F) = ω) =
      (orbit Fˣ ω.out).toFinset := by
    ext x
    simp only [Finset.mem_filter, modelsTF, Finset.mem_univ, true_and, Set.mem_toFinset]
    rw [← orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq', orbitRel.Quotient.mem_orbit]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← traceClsF_mk p F h5, h, hω]
  rw [hfib, ← Set.ncard_eq_toFinset_card', ← natCard_stabilizer_eq_autF p F h5]
  have hmul := ncard_orbit_mulF F ω.out
  have hpos : 0 < Nat.card (stabilizer Fˣ ω.out) := Nat.card_pos
  have hcast : ((orbit Fˣ ω.out).ncard : ℚ) * (Nat.card (stabilizer Fˣ ω.out) : ℚ) =
      (Fintype.card F : ℚ) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hmul
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))] at this
    exact this
  have hne : (Nat.card (stabilizer Fˣ ω.out) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  linarith [hcast]

/-! ## The bound from an injection into reduced forms -/

/-- **The CM statement over `F`**: for every `t` with `t² < 4q` and `p ∤ t`, the `F`-classes of trace `t` inject into
the reduced forms of discriminant `t² − 4q`, with `#Aut(form) ≤ #Aut_F(E)`. -/
def DeuringInjectionF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t → ∃ ι : ClsF F → ℤ × ℤ × ℤ,
    Set.InjOn ι {ω | traceClsF F ω = t} ∧ ∀ ω, traceClsF F ω = t →
      RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
        RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)

/-- **Deuring's upper bound over `F`, ordinary traces**: for every `t` with `t² < 4q` and `p ∤ t`, at most
`(q − 1)/2 · H(4q − t²)` short Weierstrass models over `F` have trace `t`. -/
def DeuringUpperF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ((modelsWithTraceF F t).card : ℚ) ≤
      ((Fintype.card F : ℚ) - 1) / 2 * hurwitzH (4 * (Fintype.card F : ℤ) - t ^ 2).toNat

/-- **An injection into the reduced forms with `formAut ≤ #Aut` bounds `Σ 1/#Aut` by `H/2`.** -/
theorem sum_inv_aut_le_of_injOnF (t : ℤ) (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (ι : ClsF F → ℤ × ℤ × ℤ)
    (hinj : Set.InjOn ι {ω | traceClsF F ω = t})
    (hred : ∀ ω, traceClsF F ω = t → RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
      RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)) :
    ∑ ω ∈ univ.filter (fun ω : ClsF F => traceClsF F ω = t), (1 : ℚ) / Nat.card (AutF F ω.out) ≤
      hurwitzH (4 * (Fintype.card F : ℤ) - t ^ 2).toNat / 2 := by
  classical
  set S := univ.filter (fun ω : ClsF F => traceClsF F ω = t)
  set D := (4 * (Fintype.card F : ℤ) - t ^ 2).toNat
  have hD : ((D : ℕ) : ℤ) = 4 * (Fintype.card F : ℤ) - t ^ 2 := Int.toNat_of_nonneg (by linarith)
  have hS : ∀ ω ∈ S, traceClsF F ω = t := fun ω hω => (Finset.mem_filter.1 hω).2
  have step1 : ∑ ω ∈ S, (1 : ℚ) / Nat.card (AutF F ω.out) ≤
      ∑ ω ∈ S, (1 : ℚ) / RH.DeuringCount.formAut (ι ω) := by
    refine Finset.sum_le_sum fun ω hω => ?_
    have hle := (hred ω (hS ω hω)).2
    have hpos : (0 : ℚ) < RH.DeuringCount.formAut (ι ω) := by exact_mod_cast RH.DeuringCount.formAut_pos _
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  have step2 : ∑ ω ∈ S, (1 : ℚ) / RH.DeuringCount.formAut (ι ω) =
      ∑ f ∈ S.image ι, (1 : ℚ) / RH.DeuringCount.formAut f := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj (hS x hx) (hS y hy) hxy
  have step3 : ∑ f ∈ S.image ι, (1 : ℚ) / RH.DeuringCount.formAut f ≤
      ∑ f ∈ RH.DeuringCount.reducedForms D, (1 : ℚ) / RH.DeuringCount.formAut f := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => by positivity
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hf
    have h := (hred ω (hS ω hω)).1
    rw [← hD] at h
    exact RH.DeuringCount.mem_reducedForms h
  rw [← RH.DeuringCount.sum_inv_formAut]
  linarith

/-- **`DeuringInjectionF p F` gives Deuring's upper bound over `F`.** -/
theorem deuringUpperF_of_deuringInjectionF (h5 : 5 ≤ p) (hI : DeuringInjectionF p F) : DeuringUpperF p F := by
  intro t ht hpt
  obtain ⟨ι, hinj, hred⟩ := hI t ht hpt
  have h := sum_inv_aut_le_of_injOnF F t ht ι hinj hred
  have hc := card_modelsWithTrace_eq_classesF p F h5 t
  have hq1 : (0 : ℚ) ≤ (Fintype.card F : ℚ) - 1 := by
    have : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F)
    linarith
  have hm := mul_le_mul_of_nonneg_left h hq1
  rw [hc]
  linarith

end Classes

end RH.DeuringQ
