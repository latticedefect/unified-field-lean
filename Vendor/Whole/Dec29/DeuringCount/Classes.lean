import Vendor.Whole.Dec29.DeuringCount.Halves

/-!
# Models and classes: the weight `1/#Aut(E)`

The units `u ∈ 𝔽_p^×` act on the nonsingular short models by `u • (A, B) = (u⁴A, u⁶B)`, the change of variables
`x = u⁻²x'`, `y = u⁻³y'`.

* `trace_smul`: the trace of Frobenius is constant on orbits (`RH.WeilFamily.traceOfFrobenius_scale`);
* **`exists_smul_eq_iff_variableChange`**: for `p ≥ 5` two short models lie in one orbit exactly when the curves are
  isomorphic over `𝔽_p` (a Weierstrass change of variables `(u, r, s, t)` between short models has `r = s = t = 0`). So
  the orbits `Cls p` are the `𝔽_p`-isomorphism classes of elliptic curves over `𝔽_p`;
* **`natCard_stabilizer_eq_aut`**: the stabilizer of a model is `Aut_{𝔽_p}(E)`, the changes of variables fixing `E`;
* **`card_modelsWithTrace_eq_classes`**: `#{models with trace t} = (p − 1) · Σ_{[E], a_E = t} 1/#Aut_{𝔽_p}(E)`, by
  orbit–stabilizer. With it, `RH.WeilES.DeuringCount p` is `Σ_{E/𝔽_p, a_E = t} 1/#Aut(E) = H(4p − t²)/2`
  (`deuringCount_iff_classes`).
-/

set_option autoImplicit false

noncomputable section

open Finset MulAction RH.TowerCancellation RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## The action -/

/-- The nonsingular short models `(A, B) ∈ 𝔽_p²`, `4A³ + 27B² ≠ 0`. -/
abbrev Model : Type := {ab : ZMod p × ZMod p // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0}

/-- `u • (A, B) = (u⁴A, u⁶B)`. -/
def scaleModel (u : (ZMod p)ˣ) (x : Model p) : Model p :=
  ⟨((u : ZMod p) ^ 4 * x.1.1, (u : ZMod p) ^ 6 * x.1.2), by
    have hu : (u : ZMod p) ≠ 0 := u.ne_zero
    rw [show 4 * ((u : ZMod p) ^ 4 * x.1.1) ^ 3 + 27 * ((u : ZMod p) ^ 6 * x.1.2) ^ 2 =
      (u : ZMod p) ^ 12 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hu) x.2⟩

instance : MulAction (ZMod p)ˣ (Model p) where
  smul := scaleModel p
  one_smul x := by
    apply Subtype.ext
    simp [HSMul.hSMul, SMul.smul, scaleModel]
  mul_smul u v x := by
    apply Subtype.ext
    simp only [HSMul.hSMul, SMul.smul, scaleModel, Units.val_mul]
    ext <;> simp <;> ring

theorem smul_val (u : (ZMod p)ˣ) (x : Model p) :
    (u • x).1 = ((u : ZMod p) ^ 4 * x.1.1, (u : ZMod p) ^ 6 * x.1.2) := rfl

/-- The trace of Frobenius of a model. -/
def trace (x : Model p) : ℤ := (shortW x.1.1 x.1.2).traceOfFrobenius

theorem ringChar_ne_two (h5 : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

/-- **The trace is constant on orbits.** -/
theorem trace_smul (h5 : 5 ≤ p) (u : (ZMod p)ˣ) (x : Model p) : trace p (u • x) = trace p x := by
  unfold trace
  rw [smul_val]
  exact RH.WeilFamily.traceOfFrobenius_scale (ringChar_ne_two p h5) u.ne_zero _ _ x.2

/-! ## Orbits are isomorphism classes -/

/-- The short curve of a model. -/
abbrev curve (x : Model p) : WeierstrassCurve (ZMod p) := shortW x.1.1 x.1.2

omit hp in
theorem shortW_eq_iff {a b a' b' : ZMod p} : shortW a b = shortW a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨congrArg WeierstrassCurve.a₄ h, congrArg WeierstrassCurve.a₆ h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The change of variables `(u⁻¹, 0, 0, 0)` carries `curve x` to `curve (u • x)`. -/
def unitChange (u : (ZMod p)ˣ) : WeierstrassCurve.VariableChange (ZMod p) := ⟨u⁻¹, 0, 0, 0⟩

theorem unitChange_smul (u : (ZMod p)ˣ) (x : Model p) : unitChange p u • curve p x = curve p (u • x) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [unitChange, curve, shortW, smul_val, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]

/-- A change of variables between short models has `r = s = t = 0`, so it is `(u, 0, 0, 0)` and sends `(A, B)` to
`(u⁻⁴A, u⁻⁶B)`. -/
theorem variableChange_shortW (h5 : 5 ≤ p) (C : WeierstrassCurve.VariableChange (ZMod p)) {a b a' b' : ZMod p}
    (h : C • shortW a b = shortW a' b') :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ a' = (C.u⁻¹ : (ZMod p)ˣ) ^ 4 * a ∧ b' = (C.u⁻¹ : (ZMod p)ˣ) ^ 6 * b := by
  have h2 := two_ne_zero_zmod p h5
  have h3 := three_ne_zero_zmod p h5
  have hu : ((C.u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  have e1 := congrArg WeierstrassCurve.a₁ h
  have e2 := congrArg WeierstrassCurve.a₂ h
  have e3 := congrArg WeierstrassCurve.a₃ h
  have e4 := congrArg WeierstrassCurve.a₄ h
  have e6 := congrArg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
    shortW] at e1 e2 e3 e4 e6
  have hs : C.s = 0 := by
    have : (2 : ZMod p) * C.s = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h2
  have hr : C.r = 0 := by
    rw [hs] at e2
    have : (3 : ZMod p) * C.r = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd ((pow_eq_zero_iff (by norm_num)).1 h) hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h3
  have ht : C.t = 0 := by
    rw [hr] at e3
    have : (2 : ZMod p) * C.t = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd ((pow_eq_zero_iff (by norm_num)).1 h) hu
      · simpa using h
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨hr, hs, ht, ?_, ?_⟩
  · rw [hr, hs, ht] at e4; rw [← e4]; ring
  · rw [hr, ht] at e6; rw [← e6]; ring

/-- **Two models lie in one orbit exactly when their curves are isomorphic over `𝔽_p`.** -/
theorem exists_smul_eq_iff_variableChange (h5 : 5 ≤ p) (x y : Model p) :
    (∃ u : (ZMod p)ˣ, u • x = y) ↔ ∃ C : WeierstrassCurve.VariableChange (ZMod p), C • curve p x = curve p y := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨unitChange p u, unitChange_smul p u x⟩
  · rintro ⟨C, hC⟩
    obtain ⟨-, -, -, ha, hb⟩ := variableChange_shortW p h5 C hC
    refine ⟨C.u⁻¹, Subtype.ext ?_⟩
    rw [smul_val, ← ha, ← hb]

/-- The automorphisms of `curve x` over `𝔽_p`: the changes of variables fixing it. -/
abbrev Aut (x : Model p) : Type := {C : WeierstrassCurve.VariableChange (ZMod p) // C • curve p x = curve p x}

/-- **The stabilizer of a model is the automorphism group of its curve.** -/
theorem natCard_stabilizer_eq_aut (h5 : 5 ≤ p) (x : Model p) :
    Nat.card (stabilizer (ZMod p)ˣ x) = Nat.card (Aut p x) := by
  refine Nat.card_congr
    { toFun := fun u => ⟨unitChange p u, by rw [unitChange_smul, u.2]⟩
      invFun := fun C => ⟨C.1.u⁻¹, by
        obtain ⟨-, -, -, ha, hb⟩ := variableChange_shortW p h5 C.1 C.2
        show (C.1.u⁻¹ : (ZMod p)ˣ) • x = x
        exact Subtype.ext (by rw [smul_val]; exact Prod.ext ha.symm hb.symm)⟩
      left_inv := fun u => by
        apply Subtype.ext
        simp [unitChange]
      right_inv := fun C => by
        obtain ⟨hr, hs, ht, -, -⟩ := variableChange_shortW p h5 C.1 C.2
        apply Subtype.ext
        show unitChange p C.1.u⁻¹ = C.1
        rcases C with ⟨⟨u, r, s, t⟩, hC⟩
        simp only at hr hs ht
        simp [unitChange, hr, hs, ht] }

/-! ## Orbit–stabilizer -/

/-- The `𝔽_p`-isomorphism classes of elliptic curves over `𝔽_p`. -/
abbrev Cls : Type := orbitRel.Quotient (ZMod p)ˣ (Model p)

instance : Fintype (Cls p) := Fintype.ofFinite _

/-- The trace of a class. -/
def traceCls (ω : Cls p) : ℤ := trace p ω.out

theorem traceCls_mk (h5 : 5 ≤ p) (x : Model p) : traceCls p (Quotient.mk'' x) = trace p x := by
  unfold traceCls
  have h : (Quotient.mk'' (Quotient.out (Quotient.mk'' x : Cls p)) : Cls p) = Quotient.mk'' x := Quotient.out_eq' _
  rw [Quotient.eq''] at h
  obtain ⟨u, hu⟩ := h
  rw [← hu, trace_smul p h5]

theorem card_units : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

/-- Orbit–stabilizer: `#orbit(x) · #Aut(x) = p − 1`. -/
theorem ncard_orbit_mul (x : Model p) :
    (orbit (ZMod p)ˣ x).ncard * Nat.card (stabilizer (ZMod p)ˣ x) = p - 1 := by
  rw [← index_stabilizer, Subgroup.index_mul_card, card_units]

theorem natCard_stabilizer_pos (x : Model p) : 0 < Nat.card (stabilizer (ZMod p)ˣ x) :=
  Nat.card_pos

/-- The models with trace `t`, as a `Finset` of `Model p`. -/
def modelsT (t : ℤ) : Finset (Model p) := univ.filter fun x => trace p x = t

theorem card_modelsT (t : ℤ) : (modelsT p t).card = (modelsWithTrace p t).card := by
  refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h) (fun ab hab => ?_)
  · simp only [modelsT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [modelsWithTrace, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x.2, hx⟩
  · simp only [modelsWithTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact ⟨⟨ab, hab.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab.2⟩, rfl⟩

/-- **`#{models with trace t} = (p − 1) · Σ_{[E], a_E = t} 1/#Aut_{𝔽_p}(E)`.** -/
theorem card_modelsWithTrace_eq_classes (h5 : 5 ≤ p) (t : ℤ) :
    ((modelsWithTrace p t).card : ℚ) =
      ((p : ℚ) - 1) * ∑ ω ∈ univ.filter (fun ω : Cls p => traceCls p ω = t),
        (1 : ℚ) / Nat.card (Aut p ω.out) := by
  classical
  rw [← card_modelsT]
  have hmaps : ((modelsT p t : Set (Model p))).MapsTo (fun x => (Quotient.mk'' x : Cls p))
      ((univ.filter fun ω : Cls p => traceCls p ω = t : Finset (Cls p)) : Set (Cls p)) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, modelsT] at hx ⊢
    rw [traceCls_mk p h5, hx]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  -- the fibre over `ω` is the orbit of `ω.out`
  have hfib : (modelsT p t).filter (fun x => (Quotient.mk'' x : Cls p) = ω) =
      (orbit (ZMod p)ˣ ω.out).toFinset := by
    ext x
    simp only [Finset.mem_filter, modelsT, Finset.mem_univ, true_and, Set.mem_toFinset]
    rw [← orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq', orbitRel.Quotient.mem_orbit]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← traceCls_mk p h5, h, hω]
  rw [hfib, ← Set.ncard_eq_toFinset_card', ← natCard_stabilizer_eq_aut p h5]
  have hmul := ncard_orbit_mul p ω.out
  have hpos := natCard_stabilizer_pos p ω.out
  have hcast : ((orbit (ZMod p)ˣ ω.out).ncard : ℚ) * (Nat.card (stabilizer (ZMod p)ˣ ω.out) : ℚ) = (p : ℚ) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hmul
    push_cast [Nat.cast_sub hp.out.one_lt.le] at this
    exact this
  have hne : (Nat.card (stabilizer (ZMod p)ˣ ω.out) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  linarith [hcast]

/-- **Deuring's count in classes**: `DeuringCount p` says `Σ_{E/𝔽_p, a_E = t} 1/#Aut_{𝔽_p}(E) = H(4p − t²)/2` for
every `t` with `t² < 4p`. -/
theorem deuringCount_iff_classes (h5 : 5 ≤ p) :
    DeuringCount p ↔ ∀ t ∈ hasseRange p, ∑ ω ∈ univ.filter (fun ω : Cls p => traceCls p ω = t),
      (1 : ℚ) / Nat.card (Aut p ω.out) = hurwitzH (4 * p - t ^ 2).toNat / 2 := by
  have hp1 : ((p : ℚ) - 1) ≠ 0 := pred_ne_zero p
  unfold DeuringCount
  refine forall₂_congr fun t _ => ?_
  rw [card_modelsWithTrace_eq_classes p h5]
  generalize hurwitzH (4 * p - t ^ 2).toNat = H
  generalize (∑ ω ∈ univ.filter (fun ω : Cls p => traceCls p ω = t), (1 : ℚ) / Nat.card (Aut p ω.out)) = S
  constructor
  · intro h
    apply mul_left_cancel₀ hp1
    linear_combination h
  · intro h
    rw [h]
    ring

end RH.DeuringCount
