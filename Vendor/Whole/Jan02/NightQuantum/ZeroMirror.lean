module

public import Vendor.Whole.Jan02.NightQuantum.Kramers

/-!
# The mirror on the zeros has the sign `−1` exactly when the zeros at the centre come in pairs

**The idea.** A functional equation `Λ(2c − s) = w Λ(s)` is a mirror on the zeros: the zero at the height `γ` goes to one at `−γ`. Put the zeros, each as often as its multiplicity, on a Hilbert space with the flow that turns the coordinate of a zero at the height `γ` by `e^{iγt}`. What kinds of mirror does this space have that keep the flow?

* `HM Λ`: `ℓ²` over the zeros of `Λ` with multiplicity; `turn`: the flow. Every index set with heights is treated at once (`Space γ`).
* **`mirror_plus`**: there is always an antilinear isometry `J` with `J² = 1` that keeps the flow.
* **`mirror_minus_iff`**: there is one with `J² = −1` exactly when the number of zeros at the height 0 is even. **`quaternion_iff_even`**: for an entire `Λ` with such an equation and its zeros on the line `Re s = c`, exactly when the order of `Λ` at the centre `c` is even.

**What it teaches.** Away from the centre every zero has a partner, and the sign can be put on one of the two. At the centre the mirror leaves every zero where it is, and what the flow leaves at rest must pair off by itself. So the kind of the mirror is decided at one point.

**Which mirror this is.** It keeps the flow and turns its generator round, `γ ↦ −γ`: of the kind of charge conjugation. Tom's `J_B` on the network keeps the generator and turns the flow round: time reversal (`NetworkKO.dirac_flow_reversed`). An antiparticle is the same wave backward in time; the two mirrors differ by exactly that.

**What was there**, used by name or beside it: `RH.MeetIntegers.Quaternion.quat` (`J² = −1` on the zeros of `ζ`, one coordinate for each zero), `RH.SyntheticRR.Jop` (`J² = 1` there). `RH.MeetIntegers.LevelSpace` says that the multiplicities are not in it; here they are, for one `Λ` at a time.

**Triviality check.** Both halves are classical: Kramers' theorem (`Kramers.kramers`), and the pairing of the zeros by the functional equation. New is the one statement. That the order at the centre is even exactly for `w = 1` is classical too, and is not used here.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace RH.NightQuantum.ZeroMirror

open Complex
open scoped ComplexConjugate

/-! ## Any set of heights -/

section Heights

variable {X : Type*} (γ : X → ℝ)

/-- Square-summable families over `X`. -/
abbrev Space (_ : X → ℝ) : Type _ := lp (fun _ : X => ℂ) 2

theorem two_pos' : 0 < (2 : ENNReal).toReal := by norm_num

theorem norm_eq_of {Y : Type*} {δ : Y → ℝ} {a : Space γ} {b : Space δ} (e : Y ≃ X) (h : ∀ y, ‖b y‖ = ‖a (e y)‖) : ‖b‖ = ‖a‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos', ← e.tsum_eq]
  simp only [h]

/-- **The flow**: it turns the coordinate at the height `γ` by `e^{iγt}`. -/
def turn (t : ℝ) (a : Space γ) : Space γ :=
  ⟨fun x => exp ((γ x * t : ℝ) * I) * a x, (memℓp_gen_iff two_pos').2 (by
    have h := (memℓp_gen_iff two_pos').1 a.2
    simpa only [norm_mul, norm_exp_ofReal_mul_I, one_mul] using h)⟩

theorem turn_apply (t : ℝ) (a : Space γ) (x : X) : turn γ t a x = exp ((γ x * t : ℝ) * I) * a x := rfl

/-- The mirror made of a permutation `σ` of the index and a sign `s`: `(J a)(x) = s(x) · conj (a (σ x))`. -/
def mirror (σ : Equiv.Perm X) (s : X → ℝ) (hs : ∀ x, |s x| = 1) : Space γ →ₛₗ[starRingEnd ℂ] Space γ where
  toFun a := ⟨fun x => (s x : ℂ) * conj (a (σ x)), (memℓp_gen_iff two_pos').2 (by
    have h := (memℓp_gen_iff two_pos').1 a.2
    have h' : Summable fun x => ‖a (σ x)‖ ^ (2 : ENNReal).toReal := (σ.summable_iff (f := fun x => ‖a x‖ ^ (2 : ENNReal).toReal)).2 h
    simpa only [norm_mul, norm_real, Real.norm_eq_abs, hs, one_mul, norm_conj] using h')⟩
  map_add' a b := by
    ext x
    show (s x : ℂ) * conj ((a + b : Space γ) (σ x)) = (s x : ℂ) * conj (a (σ x)) + (s x : ℂ) * conj (b (σ x))
    rw [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
  map_smul' c a := by
    ext x
    show (s x : ℂ) * conj ((c • a : Space γ) (σ x)) = conj c * ((s x : ℂ) * conj (a (σ x)))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]; ring

variable {γ} {σ : Equiv.Perm X} {s : X → ℝ} {hs : ∀ x, |s x| = 1}

theorem mirror_apply (a : Space γ) (x : X) : mirror γ σ s hs a x = (s x : ℂ) * conj (a (σ x)) := rfl

theorem norm_mirror (a : Space γ) : ‖mirror γ σ s hs a‖ = ‖a‖ :=
  norm_eq_of γ σ fun x => by rw [mirror_apply, norm_mul, norm_real, Real.norm_eq_abs, hs, one_mul, norm_conj]

/-- A mirror that takes each height to its opposite keeps the flow. -/
theorem mirror_turn (hσ : ∀ x, γ (σ x) = -γ x) (t : ℝ) (a : Space γ) : mirror γ σ s hs (turn γ t a) = turn γ t (mirror γ σ s hs a) := by
  ext x
  rw [mirror_apply, turn_apply, turn_apply, mirror_apply, map_mul, ← exp_conj, hσ]
  have : conj (((-γ x * t : ℝ) : ℂ) * I) = ((γ x * t : ℝ) : ℂ) * I := by
    rw [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [this]; ring

/-- Two of them multiply by `s(x) s(σ x)`. -/
theorem mirror_mirror (h2 : ∀ x, σ (σ x) = x) {r : ℝ} (hr : ∀ x, s x * s (σ x) = r) (a : Space γ) : mirror γ σ s hs (mirror γ σ s hs a) = (r : ℂ) • a := by
  ext x
  rw [mirror_apply, mirror_apply, h2, map_mul, conj_ofReal, conj_conj, ← mul_assoc, ← ofReal_mul, hr, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- **There is always a mirror with `J² = 1`** that is an isometry and keeps the flow, when the heights come with their opposites. -/
theorem mirror_plus (σ : Equiv.Perm X) (h2 : ∀ x, σ (σ x) = x) (hσ : ∀ x, γ (σ x) = -γ x) :
    ∃ J : Space γ →ₛₗ[starRingEnd ℂ] Space γ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn γ t a) = turn γ t (J a)) ∧ ∀ a, J (J a) = a :=
  ⟨mirror γ σ (fun _ => 1) (fun _ => abs_one), norm_mirror, mirror_turn hσ, fun a => by rw [mirror_mirror h2 (r := 1) fun _ => one_mul 1, ofReal_one, one_smul]⟩

/-! ## What the flow leaves at rest -/

/-- The families on the heights that are 0: what the flow leaves at rest. -/
def rest (γ : X → ℝ) : Submodule ℂ (Space γ) where
  carrier := {a | ∀ x, γ x ≠ 0 → a x = 0}
  add_mem' ha hb x hx := by rw [lp.coeFn_add, Pi.add_apply, ha x hx, hb x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c a ha x hx := by rw [lp.coeFn_smul, Pi.smul_apply, ha x hx, smul_zero]

theorem mem_rest_iff {a : Space γ} : a ∈ rest γ ↔ ∀ t, turn γ t a = a := by
  constructor
  · intro h t
    ext x
    rw [turn_apply]
    by_cases hx : γ x = 0
    · rw [hx]; simp
    · rw [h x hx, mul_zero]
  · intro h x hx
    have h1 := congrArg (fun b : Space γ => b x) (h (Real.pi / γ x))
    simp only [turn_apply] at h1
    rw [mul_div_cancel₀ _ hx, exp_pi_mul_I] at h1
    linear_combination -h1 / 2

variable (γ) in
/-- The heights that are 0. -/
abbrev Zero : Type _ := {x // γ x = 0}

/-- What is at rest is a number for each height 0. -/
def restEquiv (γ : X → ℝ) [Finite (Zero γ)] : rest γ ≃ₗ[ℂ] (Zero γ → ℂ) := by
  classical
  exact
  { toFun := fun a x => (a : Space γ) x.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun c => ⟨⟨fun x => if h : γ x = 0 then c ⟨x, h⟩ else 0, (memℓp_gen_iff two_pos').2 (by
        have fin : ({x | γ x = 0} : Set X).Finite := Set.finite_coe_iff.1 ‹Finite (Zero γ)›
        refine summable_of_hasFiniteSupport (fin.subset fun x hx => ?_)
        by_contra h
        refine hx ?_
        have h' : ¬γ x = 0 := h
        simp only [h', dite_false, norm_zero]
        exact Real.zero_rpow two_pos'.ne')⟩, fun x hx => dif_neg hx⟩
    left_inv := fun a => by
      apply Subtype.ext
      ext x
      by_cases h : γ x = 0
      · exact dif_pos h
      · exact (dif_neg h).trans (a.2 x h).symm
    right_inv := fun c => funext fun x => dif_pos x.2 }

/-- **A mirror with the sign forces an even number of heights 0.** -/
theorem even_of_minus [Finite (Zero γ)] (J : Space γ →ₛₗ[starRingEnd ℂ] Space γ) (hJ : ∀ t a, J (turn γ t a) = turn γ t (J a)) (h2 : ∀ a, J (J a) = -a) : Even (Nat.card (Zero γ)) := by
  have keep : ∀ a ∈ rest γ, J a ∈ rest γ := fun a ha => mem_rest_iff.2 fun t => by rw [← hJ, mem_rest_iff.1 ha t]
  let K : rest γ →ₛₗ[starRingEnd ℂ] rest γ :=
    { toFun := fun a => ⟨J a.1, keep a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (map_add J a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smulₛₗ J c a.1) }
  have fin : FiniteDimensional ℂ (rest γ) := Module.Finite.equiv (restEquiv γ).symm
  have h := Kramers.kramers K fun a => Subtype.ext (h2 a.1)
  have : Fintype (Zero γ) := Fintype.ofFinite _
  rwa [(restEquiv γ).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h

/-- On an even number of things there is a pairing, with a sign that it turns. -/
theorem exists_pairing {Y : Type*} [Finite Y] (h : Even (Nat.card Y)) : ∃ (τ : Equiv.Perm Y) (s : Y → ℝ), (∀ y, τ (τ y) = y) ∧ (∀ y, |s y| = 1) ∧ ∀ y, s y * s (τ y) = -1 := by
  obtain ⟨m, hm⟩ := h
  have : Fintype Y := Fintype.ofFinite _
  have e : Fintype.card (Fin m × Bool) = Fintype.card Y := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← Nat.card_eq_fintype_card, hm]; ring
  let E : Y ≃ Fin m × Bool := (Fintype.equivOfCardEq e).symm
  let f : Fin m × Bool → Fin m × Bool := fun k => (k.1, !k.2)
  have hf : Function.Involutive f := fun k => by simp [f]
  refine ⟨(E.trans hf.toPerm).trans E.symm, fun y => if (E y).2 then 1 else -1, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · simp [f]
  · by_cases h : (E y).2 <;> simp [h]
  · by_cases h : (E y).2 <;> simp [f, h]

/-- **An even number of heights 0 gives a mirror with the sign**: off the centre the sign of the height, at the centre a pairing. -/
theorem minus_of_even [Finite (Zero γ)] (σ : Equiv.Perm X) (h2 : ∀ x, σ (σ x) = x) (hσ : ∀ x, γ (σ x) = -γ x) (h : Even (Nat.card (Zero γ))) :
    ∃ J : Space γ →ₛₗ[starRingEnd ℂ] Space γ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn γ t a) = turn γ t (J a)) ∧ ∀ a, J (J a) = -a := by
  classical
  obtain ⟨τ, s₀, hτ, hs₀, hm⟩ := exists_pairing h
  let f : X → X := fun x => if h : γ x = 0 then (τ ⟨x, h⟩).1 else σ x
  have f0 : ∀ x (h : γ x = 0), f x = (τ ⟨x, h⟩).1 := fun x h => dif_pos h
  have f1 : ∀ x, γ x ≠ 0 → f x = σ x := fun x h => dif_neg h
  have hγ : ∀ x, γ (f x) = -γ x := fun x => by
    by_cases h : γ x = 0
    · rw [f0 x h, (τ ⟨x, h⟩).2, h, neg_zero]
    · rw [f1 x h, hσ]
  have inv : Function.Involutive f := fun x => by
    by_cases h : γ x = 0
    · have h' : γ (f x) = 0 := by rw [hγ, h, neg_zero]
      rw [f0 _ h']
      have : (⟨f x, h'⟩ : Zero γ) = τ ⟨x, h⟩ := Subtype.ext (f0 x h)
      rw [this, hτ]
    · have h' : γ (f x) ≠ 0 := by rw [hγ]; exact neg_ne_zero.2 h
      rw [f1 _ h', f1 x h, h2]
  let s : X → ℝ := fun x => if h : γ x = 0 then s₀ ⟨x, h⟩ else if 0 < γ x then 1 else -1
  have s1 : ∀ x, |s x| = 1 := fun x => by
    by_cases h : γ x = 0
    · simp only [s, h, dite_true]; exact hs₀ _
    · by_cases h' : 0 < γ x <;> simp [s, h, h']
  have s2 : ∀ x, s x * s (f x) = -1 := fun x => by
    by_cases h : γ x = 0
    · have h' : γ (f x) = 0 := by rw [hγ, h, neg_zero]
      have e : (⟨f x, h'⟩ : Zero γ) = τ ⟨x, h⟩ := Subtype.ext (f0 x h)
      simp only [s, h, h', dite_true, e]
      exact hm _
    · have h' : γ (f x) ≠ 0 := by rw [hγ]; exact neg_ne_zero.2 h
      have e1 : s x = if 0 < γ x then 1 else -1 := dif_neg h
      have e2 : s (f x) = if 0 < -γ x then 1 else -1 := by rw [← hγ]; exact dif_neg h'
      rw [e1, e2]
      rcases lt_or_gt_of_ne h with h3 | h3
      · rw [if_neg (not_lt.2 h3.le), if_pos (by linarith)]; norm_num
      · rw [if_pos h3, if_neg (by linarith)]; norm_num
  exact ⟨mirror γ inv.toPerm s s1, norm_mirror, mirror_turn hγ, fun a => by rw [mirror_mirror (σ := inv.toPerm) inv s2]; simp⟩

/-- **The mirror with the sign exists exactly when the number of heights 0 is even.** -/
theorem mirror_minus_iff [Finite (Zero γ)] (σ : Equiv.Perm X) (h2 : ∀ x, σ (σ x) = x) (hσ : ∀ x, γ (σ x) = -γ x) :
    (∃ J : Space γ →ₛₗ[starRingEnd ℂ] Space γ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn γ t a) = turn γ t (J a)) ∧ ∀ a, J (J a) = -a) ↔ Even (Nat.card (Zero γ)) :=
  ⟨fun ⟨J, _, hJ, h⟩ => even_of_minus J hJ h, minus_of_even σ h2 hσ⟩

end Heights

/-! ## The zeros of a function with a functional equation -/

section Zeros

/-- An entire function, not zero, with the equation `Λ(2c − s) = w Λ(s)` and its zeros on the line `Re s = c`. -/
structure Mirrored (Λ : ℂ → ℂ) (c : ℝ) (w : ℂ) : Prop where
  entire : Differentiable ℂ Λ
  nonzero : ∃ s, Λ s ≠ 0
  sign : w ≠ 0
  eqn : ∀ s, Λ (2 * c - s) = w * Λ s
  line : ∀ s, Λ s = 0 → s.re = c

/-- The zeros of `Λ`, each as often as its multiplicity. -/
def ZM (Λ : ℂ → ℂ) : Type := Σ s : {s : ℂ // Λ s = 0}, Fin (analyticOrderNatAt Λ s.1)

/-- The height of a zero. -/
def height (Λ : ℂ → ℂ) (z : ZM Λ) : ℝ := z.1.1.im

/-- **The space of the zeros with multiplicity.** -/
abbrev HM (Λ : ℂ → ℂ) : Type := Space (height Λ)

variable {Λ : ℂ → ℂ} {c : ℝ} {w : ℂ}

theorem ZM.ext' {a b : ZM Λ} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) : a = b := by
  obtain ⟨⟨s, hs⟩, k⟩ := a
  obtain ⟨⟨t, ht⟩, l⟩ := b
  simp only at h1 h2
  subst h1
  congr 1
  exact Fin.ext h2

/-- The order is the same at the two ends of the mirror. -/
theorem Mirrored.order (h : Mirrored Λ c w) (s : ℂ) : analyticOrderNatAt Λ (2 * c - s) = analyticOrderNatAt Λ s := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 2 * (c : ℂ) - z) s := by fun_prop
  have hd : deriv (fun z : ℂ => 2 * (c : ℂ) - z) s ≠ 0 := by simp
  have e1 : analyticOrderAt (Λ ∘ fun z : ℂ => 2 * (c : ℂ) - z) s = analyticOrderAt Λ (2 * c - s) := analyticOrderAt_comp_of_deriv_ne_zero hg hd
  have e2 : (Λ ∘ fun z : ℂ => 2 * (c : ℂ) - z) = (fun _ => w) * Λ := funext fun z => h.eqn z
  have hw : analyticOrderAt (fun _ : ℂ => w) s = 0 := analyticAt_const.analyticOrderAt_eq_zero.2 h.sign
  rw [e2, analyticOrderAt_mul analyticAt_const (h.entire.analyticAt s), hw, zero_add] at e1
  simp only [analyticOrderNatAt, e1]

theorem Mirrored.zero (h : Mirrored Λ c w) {s : ℂ} (hs : Λ s = 0) : Λ (2 * c - s) = 0 := by rw [h.eqn, hs, mul_zero]

/-- The mirror `s ↦ 2c − s` on the zeros with multiplicity. -/
def Mirrored.flip (h : Mirrored Λ c w) : Equiv.Perm (ZM Λ) :=
  Function.Involutive.toPerm (fun z => ⟨⟨2 * c - z.1.1, h.zero z.1.2⟩, Fin.cast (h.order z.1.1).symm z.2⟩) fun z => ZM.ext' (by simp) rfl

theorem Mirrored.flip_fst (h : Mirrored Λ c w) (z : ZM Λ) : (h.flip z).1.1 = 2 * c - z.1.1 := rfl

theorem Mirrored.flip_flip (h : Mirrored Λ c w) (z : ZM Λ) : h.flip (h.flip z) = z := ZM.ext' (by rw [h.flip_fst, h.flip_fst, sub_sub_cancel]) rfl

theorem Mirrored.height_flip (h : Mirrored Λ c w) (z : ZM Λ) : height Λ (h.flip z) = -height Λ z := by
  rw [height, h.flip_fst, height]
  simp

/-- **At the height 0 there is only the centre**, as often as the order of `Λ` there. -/
def Mirrored.centre (h : Mirrored Λ c w) : Zero (height Λ) ≃ Fin (analyticOrderNatAt Λ c) where
  toFun z := Fin.cast (by
    have : z.1.1.1 = (c : ℂ) := Complex.ext (by rw [h.line _ z.1.1.2, ofReal_re]) (by rw [ofReal_im]; exact z.2)
    rw [this]) z.1.2
  invFun k := ⟨⟨⟨c, by
    have h0 : analyticOrderNatAt Λ c ≠ 0 := fun h0 => by rw [h0] at k; exact k.elim0
    by_contra hn
    exact h0 (by rw [analyticOrderNatAt, (h.entire.analyticAt (c : ℂ)).analyticOrderAt_eq_zero.2 hn]; rfl)⟩, k⟩, by simp [height]⟩
  left_inv z := Subtype.ext (ZM.ext' (Complex.ext (by rw [h.line _ z.1.1.2, ofReal_re]) (by rw [ofReal_im]; exact z.2.symm)) rfl)
  right_inv _ := rfl

theorem Mirrored.finite_centre (h : Mirrored Λ c w) : Finite (Zero (height Λ)) := Finite.of_equiv _ h.centre.symm

/-- **The zeros always have the mirror with `J² = 1`.** -/
theorem real_always (h : Mirrored Λ c w) :
    ∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = a :=
  mirror_plus h.flip h.flip_flip h.height_flip

/-- **The zeros have a mirror with `J² = −1` exactly when the order at the centre is even.** -/
theorem quaternion_iff_even (h : Mirrored Λ c w) :
    (∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = -a) ↔
      Even (analyticOrderNatAt Λ c) := by
  have := h.finite_centre
  rw [mirror_minus_iff h.flip h.flip_flip h.height_flip, Nat.card_congr h.centre, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- With nothing at the centre there is one. -/
theorem quaternion_of_ne_zero (h : Mirrored Λ c w) (h0 : Λ c ≠ 0) :
    ∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = -a :=
  (quaternion_iff_even h).2 (by rw [analyticOrderNatAt, (h.entire.analyticAt (c : ℂ)).analyticOrderAt_eq_zero.2 h0]; exact ⟨0, rfl⟩)

end Zeros

end RH.NightQuantum.ZeroMirror

#print axioms RH.NightQuantum.ZeroMirror.mirror_plus
#print axioms RH.NightQuantum.ZeroMirror.mirror_minus_iff
#print axioms RH.NightQuantum.ZeroMirror.real_always
#print axioms RH.NightQuantum.ZeroMirror.quaternion_iff_even
#print axioms RH.NightQuantum.ZeroMirror.quaternion_of_ne_zero
