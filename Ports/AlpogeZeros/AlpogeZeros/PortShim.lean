module

public import OAI.PortShim
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# PORT: names that project-zeros' pin (Lean v4.34.1, Mathlib d13f23b7) has and this repository's (v4.33.1, 0df444a) lacks

openai/math is on the same pin as project-zeros, so `OAI.PortShim` already states most of these names. It is re-exported
here, so the tree holds one copy of each. The names it lacks are below. Each is stated as its uses in the copied files
require, and proved from the lemma our pin has under another name.
-/

@[expose] public section

-- PORT: their core `dite_eq_left_of_eq_true`, our `dif_pos`.
theorem dite_eq_left_of_eq_true {α : Sort*} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α} (h : c = True) :
    @dite α c inst t e = t (of_eq_true h) :=
  @dif_pos c inst (of_eq_true h) α t e

-- PORT: their core `dite_eq_right_of_eq_false`, our `dif_neg`.
theorem dite_eq_right_of_eq_false {α : Sort*} {c : Prop} {inst : Decidable c} {t : c → α} {e : ¬c → α}
    (h : c = False) : @dite α c inst t e = e (of_eq_false h) :=
  @dif_neg c inst (of_eq_false h) α t e

-- PORT: their core `ite_eq_left_of_eq_true`, our `if_pos`.
theorem ite_eq_left_of_eq_true {α : Sort*} {c : Prop} {inst : Decidable c} {a b : α} (h : c = True) :
    @ite α c inst a b = a :=
  @if_pos c inst (of_eq_true h) α a b

-- PORT: their core `ite_eq_right_of_eq_false`, our `if_neg`.
theorem ite_eq_right_of_eq_false {α : Sort*} {c : Prop} {inst : Decidable c} {a b : α} (h : c = False) :
    @ite α c inst a b = b :=
  @if_neg c inst (of_eq_false h) α a b

-- PORT: their `Ideal.mem_inertia`; ours is `AddSubgroup.mem_inertia`, `Ideal.inertia` being an `abbrev` of it.
theorem Ideal.mem_inertia {α : Type*} [Ring α] {G : Type*} [Group G] [MulAction G α] {I : Ideal α} {σ : G} :
    σ ∈ I.inertia G ↔ ∀ x, σ • x - x ∈ I :=
  Iff.rfl

-- PORT: their `Measurable.of_eval`, our `measurable_pi_lambda` with its function explicit.
theorem Measurable.of_eval {α δ : Type*} {X : δ → Type*} [MeasurableSpace α] [∀ a, MeasurableSpace (X a)]
    {f : α → ∀ a, X a} (h : ∀ a, Measurable fun c => f c a) : Measurable f :=
  measurable_pi_lambda f h

-- PORT: their `Ideal.isMaximal_of_isIntegral_of_isMaximal_under`, our `…_isMaximal_comap` (`under` is `comap`).
theorem Ideal.isMaximal_of_isIntegral_of_isMaximal_under {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (I : Ideal S) [I.IsPrime] (hI : (I.under R).IsMaximal) : I.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_comap I hI

-- PORT: their `Ideal.eq_bot_of_under_eq_bot`, our `Ideal.eq_bot_of_comap_eq_bot` (`under` is `comap`).
theorem Ideal.eq_bot_of_under_eq_bot {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial R] [IsDomain S]
    [Algebra.IsIntegral R S] {I : Ideal S} (hI : I.under R = ⊥) : I = ⊥ :=
  Ideal.eq_bot_of_comap_eq_bot hI

-- PORT: their `logDeriv_prod` is for the product of functions `∏ i ∈ s, f i`; ours (their `logDeriv_fun_prod`) is for
-- `fun x => ∏ i ∈ s, f i x`. The copied files' uses of the former are renamed to this.
theorem logDeriv_prod_pi {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜} (hf : ∀ i ∈ s, f i x ≠ 0)
    (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (∏ i ∈ s, f i) x = ∑ i ∈ s, logDeriv (f i) x := by
  have h : (∏ i ∈ s, f i) = fun y => ∏ i ∈ s, f i y := funext fun y => Finset.prod_apply y s f
  rw [h]
  exact logDeriv_prod hf hd

end
