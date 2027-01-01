import YmGapWick.SpecialUnitary
import YmGapWick.LetterCoupling

/-!
# Products of disjoint loops: one kinetic step, and the Haar mean

`E` is a finite set of links, `l a 0, …, l a 3` the links of the loop `a`, all different. `rt a Y` is the normalised trace round the loop `a` and
`loops S Y` the product over the loops of `S`.

* **`kinetic_loops`**: the kinetic step sends `loops S` to `linkZ^|E| letter^(4|S|) loops S`, for a group whose defining representation is
  irreducible (`ScalarCommutant`, every `SU(N)`). `YmGapWick.PlaquetteLetter.kinetic_loop` is the case of one loop.
* **`integral_loops`**: under Haar measure the products are orthogonal, with square `q^|S|`, `q = ∫ (Re tr g/d)² dg > 0`, when the trace has mean zero.

Both by writing a function of the links of `S` as a finite sum of products of one-link functions (`Mono`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedNetwork

open MeasureTheory YM Finset YangMills.LatticeLetter YangMills.PlaquetteLetter
open scoped BigOperators ComplexConjugate

variable (G : Gauge)

section mono

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Product Haar measure on the links. -/
abbrev hM (E : Type) [Fintype E] : Measure (E → G.El) := Measure.pi fun _ : E => G.probHaar

theorem int_cont {X : Type*} [NormedAddCommGroup X] {f : (E → G.El) → X} (hf : Continuous f) : Integrable f (hM G E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem int_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

/-- A finite sum of products of one-link functions from `V`, over the links of `S`. -/
def Mono (V : Set (G.El → ℂ)) (S : Finset E) (f : (E → G.El) → ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ) (u : κ → E → G.El → ℂ), (∀ k p, u k p ∈ V) ∧ ∀ Y, f Y = ∑ k, c k * ∏ p ∈ S, u k p (Y p)

variable {G}

theorem Mono.mul_disj {V : Set (G.El → ℂ)} {S T : Finset E} {f g : (E → G.El) → ℂ} (hf : Mono G V S f) (hg : Mono G V T g) (h : Disjoint S T) :
    Mono G V (S ∪ T) fun Y => f Y * g Y := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  obtain ⟨κ', _, c', u', hu', hg⟩ := hg
  refine ⟨κ × κ', inferInstance, fun k => c k.1 * c' k.2, fun k p => if p ∈ S then u k.1 p else u' k.2 p, fun k p => ?_, fun Y => ?_⟩
  · show (if p ∈ S then u k.1 p else u' k.2 p) ∈ V
    split_ifs
    · exact hu _ _
    · exact hu' _ _
  · show f Y * g Y = _
    rw [hf, hg, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.prod_union h]
    have e1 : ∏ p ∈ S, (if p ∈ S then u k p else u' k' p) (Y p) = ∏ p ∈ S, u k p (Y p) := Finset.prod_congr rfl fun p hp => by rw [if_pos hp]
    have e2 : ∏ p ∈ T, (if p ∈ S then u k p else u' k' p) (Y p) = ∏ p ∈ T, u' k' p (Y p) :=
      Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.disjoint_right.1 h hp)]
    simp only []
    rw [e1, e2]; ring

theorem Mono.add {V : Set (G.El → ℂ)} {S : Finset E} {f g : (E → G.El) → ℂ} (hf : Mono G V S f) (hg : Mono G V S g) :
    Mono G V S fun Y => f Y + g Y := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  obtain ⟨κ', _, c', u', hu', hg⟩ := hg
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim u u', fun k p => ?_, fun Y => ?_⟩
  · cases k
    · exact hu _ _
    · exact hu' _ _
  · show f Y + g Y = _
    rw [hf, hg, Fintype.sum_sum_type]; rfl

theorem Mono.const_mul {V : Set (G.El → ℂ)} {S : Finset E} {f : (E → G.El) → ℂ} (hf : Mono G V S f) (z : ℂ) : Mono G V S fun Y => z * f Y := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  refine ⟨κ, inferInstance, fun k => z * c k, u, hu, fun Y => ?_⟩
  show z * f Y = _
  rw [hf, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

theorem Mono.conj {V : Set (G.El → ℂ)} (hV : ∀ u ∈ V, (fun g => conj (u g)) ∈ V) {S : Finset E} {f : (E → G.El) → ℂ} (hf : Mono G V S f) :
    Mono G V S fun Y => conj (f Y) := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  refine ⟨κ, inferInstance, fun k => conj (c k), fun k p g => conj (u k p g), fun k p => hV _ (hu k p), fun Y => ?_⟩
  show conj (f Y) = _
  rw [hf, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_prod]

theorem Mono.subset {V W : Set (G.El → ℂ)} (h : V ⊆ W) {S : Finset E} {f : (E → G.El) → ℂ} (hf : Mono G V S f) : Mono G W S f := by
  obtain ⟨κ, i, c, u, hu, hf⟩ := hf
  exact ⟨κ, i, c, u, fun k p => h (hu k p), hf⟩

variable (G)

/-- The continuous functions of one link. -/
def Cts : Set (G.El → ℂ) := {u | Continuous u}

variable {G}

theorem Mono.mul_same {S : Finset E} {f g : (E → G.El) → ℂ} (hf : Mono G (Cts G) S f) (hg : Mono G (Cts G) S g) :
    Mono G (Cts G) S fun Y => f Y * g Y := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  obtain ⟨κ', _, c', u', hu', hg⟩ := hg
  refine ⟨κ × κ', inferInstance, fun k => c k.1 * c' k.2, fun k p g => u k.1 p g * u' k.2 p g, fun k p => (hu k.1 p).mul (hu' k.2 p), fun Y => ?_⟩
  show f Y * g Y = _
  rw [hf, hg, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem mono_one (S : Finset E) : Mono G (Cts G) S fun _ => 1 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ _ _ => 1, fun _ _ => continuous_const, fun _ => by simp⟩

theorem prod_ite_one (S : Finset E) (x : E → ℂ) : ∏ p, (if p ∈ S then x p else 1) = ∏ p ∈ S, x p := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The Haar mean of a product of one-link functions. -/
theorem integral_monomial (S : Finset E) (u : E → G.El → ℂ) : ∫ Y, ∏ p ∈ S, u p (Y p) ∂hM G E = ∏ p ∈ S, ∫ g, u p g ∂G.probHaar := by
  have e : ∀ Y : E → G.El, ∏ p ∈ S, u p (Y p) = ∏ p, (if p ∈ S then u p else fun _ => 1) (Y p) := fun Y => by
    rw [← prod_ite_one]; exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun p => if p ∈ S then u p else fun _ => 1), ← prod_ite_one S fun p => ∫ g, u p g ∂G.probHaar]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h : p ∈ S
  · simp only [if_pos h]
  · simp only [if_neg h]; simp

theorem continuous_monomial {S : Finset E} {u : E → G.El → ℂ} (hu : ∀ p, Continuous (u p)) : Continuous fun Y : E → G.El => ∏ p ∈ S, u p (Y p) :=
  continuous_finsetProd _ fun p _ => (hu p).comp (continuous_apply p)

/-- **Functions of disjoint sets of links are uncorrelated.** -/
theorem Mono.integral_mul {S T : Finset E} {f g : (E → G.El) → ℂ} (hf : Mono G (Cts G) S f) (hg : Mono G (Cts G) T g) (h : Disjoint S T) :
    ∫ Y, f Y * g Y ∂hM G E = (∫ Y, f Y ∂hM G E) * ∫ Y, g Y ∂hM G E := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  obtain ⟨κ', _, c', u', hu', hg⟩ := hg
  have i1 : ∀ k, Integrable (fun Y => c k * ∏ p ∈ S, u k p (Y p)) (hM G E) := fun k => (int_cont G (continuous_monomial (hu k))).const_mul _
  have i2 : ∀ k, Integrable (fun Y => c' k * ∏ p ∈ T, u' k p (Y p)) (hM G E) := fun k => (int_cont G (continuous_monomial (hu' k))).const_mul _
  have e : ∀ Y, f Y * g Y = ∑ k, ∑ k', c k * c' k' * ∏ p ∈ S ∪ T, (if p ∈ S then u k p else u' k' p) (Y p) := fun Y => by
    rw [hf, hg, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.prod_union h]
    have e1 : ∏ p ∈ S, (if p ∈ S then u k p else u' k' p) (Y p) = ∏ p ∈ S, u k p (Y p) := Finset.prod_congr rfl fun p hp => by rw [if_pos hp]
    have e2 : ∏ p ∈ T, (if p ∈ S then u k p else u' k' p) (Y p) = ∏ p ∈ T, u' k' p (Y p) :=
      Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.disjoint_right.1 h hp)]
    rw [e1, e2]; ring
  have i3 : ∀ k k', Integrable (fun Y : E → G.El => c k * c' k' * ∏ p ∈ S ∪ T, (if p ∈ S then u k p else u' k' p) (Y p)) (hM G E) := fun k k' =>
    (int_cont G (continuous_monomial fun p => by split_ifs; exacts [hu k p, hu' k' p])).const_mul _
  have ef : ∫ Y, f Y ∂hM G E = ∑ k, c k * ∏ p ∈ S, ∫ g, u k p g ∂G.probHaar := by
    simp_rw [hf]
    rw [integral_finsetSum _ fun k _ => i1 k]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_monomial]
  have eg : ∫ Y, g Y ∂hM G E = ∑ k, c' k * ∏ p ∈ T, ∫ g, u' k p g ∂G.probHaar := by
    simp_rw [hg]
    rw [integral_finsetSum _ fun k _ => i2 k]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_monomial]
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => i3 k k', ef, eg, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ => i3 k k']
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [integral_const_mul, integral_monomial, Finset.prod_union h]
  have e1 : ∏ p ∈ S, ∫ g, (if p ∈ S then u k p else u' k' p) g ∂G.probHaar = ∏ p ∈ S, ∫ g, u k p g ∂G.probHaar :=
    Finset.prod_congr rfl fun p hp => by rw [if_pos hp]
  have e2 : ∏ p ∈ T, ∫ g, (if p ∈ S then u k p else u' k' p) g ∂G.probHaar = ∏ p ∈ T, ∫ g, u' k' p g ∂G.probHaar :=
    Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.disjoint_right.1 h hp)]
  rw [e1, e2]; ring

/-! ## The kinetic step -/

variable (G)

/-- The eigenfunctions of the one-link step with the value `linkZ · letter`. -/
def Eig (β : ℝ) : Set (G.El → ℂ) :=
  {u | Continuous u ∧ ∀ h, ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * u g ∂G.probHaar = ((linkZ G β * letter G β : ℝ) : ℂ) * u h}

variable {G}

theorem eig_conj {β : ℝ} : ∀ u ∈ Eig G β, (fun g => conj (u g)) ∈ Eig G β := fun u hu => by
  refine ⟨Complex.continuous_conj.comp hu.1, fun h => ?_⟩
  have key : ∀ g : G.El, (linkWeight G β (h * g⁻¹) : ℂ) * conj (u g) = conj ((linkWeight G β (h * g⁻¹) : ℂ) * u g) := fun g => by
    rw [map_mul, Complex.conj_ofReal]
  simp_rw [key]
  rw [integral_conj, hu.2 h, map_mul, Complex.conj_ofReal]

/-- **The kinetic step on a sum of products of eigenfunctions.** -/
theorem Mono.kinetic {β : ℝ} {S : Finset E} {f : (E → G.El) → ℂ} (hf : Mono G (Eig G β) S f) (h : E → G.El) :
    ∫ Y, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * f Y ∂hM G E =
      (linkZ G β : ℂ) ^ Fintype.card E * (letter G β : ℂ) ^ S.card * f h := by
  obtain ⟨κ, _, c, u, hu, hf⟩ := hf
  have hw : Continuous fun Y : E → G.El => ∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ) := continuous_finsetProd _ fun p _ =>
    Complex.continuous_ofReal.comp ((continuous_linkWeight G β).comp (continuous_const.mul (continuous_apply p).inv))
  have e : ∀ Y, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * f Y =
      ∑ k, c k * ((∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, u k p (Y p)) := fun Y => by
    rw [hf, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have i1 : ∀ k, Integrable (fun Y : E → G.El => c k * ((∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, u k p (Y p))) (hM G E) := fun k =>
    (int_cont G (hw.mul (continuous_monomial fun p => (hu k p).1))).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => i1 k, hf h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, kinetic_monomial]
  simp_rw [(hu k _).2]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hp : (linkZ G β : ℂ) ^ Fintype.card E = (linkZ G β : ℂ) ^ (Fintype.card E - S.card) * (linkZ G β : ℂ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)]
  rw [hp]; push_cast; ring

/-! ## Loops -/

variable {A : Type} [Fintype A] [DecidableEq A] (l : A → Fin 4 → E)

/-- The transport round the loop `a`. -/
def lp (a : A) (Y : E → G.El) : G.El := Y (l a 0) * Y (l a 1) * (Y (l a 2))⁻¹ * (Y (l a 3))⁻¹

/-- The normalised trace round the loop `a`. -/
def rt (a : A) (Y : E → G.El) : ℝ := ret G (lp l a Y)

/-- The product over the loops of `S`. -/
def loops (S : Finset A) (Y : E → G.El) : ℝ := ∏ a ∈ S, rt l a Y

theorem continuous_lp (a : A) : Continuous (lp (G := G) l a) := by unfold lp; fun_prop

theorem continuous_rt (a : A) : Continuous (rt (G := G) l a) := (continuous_ret G).comp (continuous_lp l a)

theorem continuous_loops (S : Finset A) : Continuous (loops (G := G) l S) := continuous_finsetProd _ fun a _ => continuous_rt l a

theorem abs_loops_le (S : Finset A) (Y : E → G.El) : |loops l S Y| ≤ 1 := by
  unfold loops
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun a _ => abs_le.2 (ret_mem G _)

/-- The links of the loop `a`. -/
def lk (a : A) : Finset E := {l a 0, l a 1, l a 2, l a 3}

variable {l} (hl : Function.Injective fun q : A × Fin 4 => l q.1 q.2)
include hl

theorem lne (a : A) {i j : Fin 4} (h : i ≠ j) : l a i ≠ l a j := fun e => h (Prod.ext_iff.1 (hl (a₁ := (a, i)) (a₂ := (a, j)) e)).2

theorem lk_card (a : A) : (lk l a).card = 4 := by
  unfold lk
  rw [Finset.card_insert_of_notMem (by simp [lne hl a]), Finset.card_insert_of_notMem (by simp [lne hl a]),
    Finset.card_insert_of_notMem (by simp [lne hl a]), Finset.card_singleton]

theorem lk_disj {a b : A} (h : a ≠ b) : Disjoint (lk l a) (lk l b) := by
  rw [Finset.disjoint_left]
  have key : ∀ i j, l a i ≠ l b j := fun i j e => h (Prod.ext_iff.1 (hl (a₁ := (a, i)) (a₂ := (b, j)) e)).1
  intro e h1 h2
  simp only [lk, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> exact key _ _ (h1.symm.trans h2)

theorem mono_rt (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : A) : Mono G (Eig G β) (lk l a) fun Y => (rt (G := G) l a Y : ℂ) := by
  have h1 : Mono G (Eig G β) (lk l a) (loopTr G (l a 0) (l a 1) (l a 2) (l a 3)) :=
    ⟨Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim, inferInstance, fun _ => 1, fun x p => loopEntry G (l a 0) (l a 1) (l a 2) x p,
      fun x p => ⟨continuous_loopEntry G _ _ _ x p, kinetic_loopEntry G hirr hβ _ _ _ x p⟩, fun Y => by
        rw [loopTr_expand G (lne hl a (by decide)) (lne hl a (by decide)) (lne hl a (by decide)) (lne hl a (by decide)) (lne hl a (by decide))
          (lne hl a (by decide))]
        exact Finset.sum_congr rfl fun x _ => by rw [one_mul]; rfl⟩
  have h2 := (h1.add (h1.conj eig_conj)).const_mul (((2 * G.repDim : ℝ) : ℂ)⁻¹)
  have e : (fun Y => (rt (G := G) l a Y : ℂ)) = fun Y => ((2 * G.repDim : ℝ) : ℂ)⁻¹ *
      (loopTr G (l a 0) (l a 1) (l a 2) (l a 3) Y + conj (loopTr G (l a 0) (l a 1) (l a 2) (l a 3) Y)) := by
    funext Y
    rw [Complex.add_conj]
    unfold rt lp loopTr
    rw [ret_eq]
    have hd : (G.repDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [e]; exact h2

theorem mono_loops (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (S : Finset A) :
    Mono G (Eig G β) (S.biUnion (lk l)) fun Y => (loops (G := G) l S Y : ℂ) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ _ => 0, fun _ _ => ⟨continuous_const, fun h => by simp⟩, fun Y => by simp [loops]⟩
  | insert a S ha ih =>
    have hd : Disjoint (lk l a) (S.biUnion (lk l)) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb => lk_disj hl fun e => ha (e ▸ hb)
    have h := (mono_rt hl hirr hβ a).mul_disj ih hd
    rw [Finset.biUnion_insert]
    have e : (fun Y => (loops (G := G) l (insert a S) Y : ℂ)) = fun Y => (rt (G := G) l a Y : ℂ) * (loops (G := G) l S Y : ℂ) := by
      funext Y; unfold loops; rw [Finset.prod_insert ha]; push_cast; rfl
    rw [e]; exact h

theorem card_biUnion_lk (S : Finset A) : (S.biUnion (lk l)).card = 4 * S.card := by
  rw [Finset.card_biUnion fun a _ b _ h => lk_disj hl h, Finset.sum_congr rfl fun a _ => lk_card hl a, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **One kinetic step of a product of disjoint loops.** -/
theorem kinetic_loops (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (S : Finset A) (h : E → G.El) :
    ∫ Y, (∏ p, linkWeight G β (h p * (Y p)⁻¹)) * loops l S Y ∂hM G E =
      linkZ G β ^ Fintype.card E * letter G β ^ (4 * S.card) * loops l S h := by
  have h1 := (mono_loops hl hirr hβ S).kinetic h
  rw [card_biUnion_lk hl] at h1
  apply Complex.ofReal_injective
  rw [← int_ofReal]
  push_cast
  exact h1

/-! ## The Haar mean -/

/-- **The transport round a loop is Haar distributed.** -/
theorem integral_lp (a : A) {φ : G.El → ℝ} (hφ : Continuous φ) : ∫ Y, φ (lp l a Y) ∂hM G E = ∫ g, φ g ∂G.probHaar := by
  have h1 : ∀ g : G.El, ∫ Y, φ (lp l a Y) ∂hM G E = ∫ Y, φ (g * lp l a Y) ∂hM G E := fun g => by
    have mp : MeasurePreserving (fun (Y : E → G.El) p => (if p = l a 0 then g else 1) * Y p) (hM G E) (hM G E) :=
      measurePreserving_pi _ _ fun p => measurePreserving_mul_left G.probHaar _
    have hc : Continuous fun Y : E → G.El => φ (lp l a Y) := hφ.comp (continuous_lp l a)
    have h : ∫ Y, φ (lp l a Y) ∂hM G E = ∫ Y, φ (lp l a fun p => (if p = l a 0 then g else 1) * Y p) ∂hM G E := by
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable hc.aestronglyMeasurable
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show φ (lp l a fun p => (if p = l a 0 then g else 1) * Y p) = φ (g * lp l a Y)
    unfold lp
    beta_reduce
    rw [if_pos rfl, if_neg (lne hl a (by decide)), if_neg (lne hl a (by decide)), if_neg (lne hl a (by decide))]
    simp only [one_mul, mul_assoc]
  have hc2 : Continuous fun p : G.El × (E → G.El) => φ (p.1 * lp l a p.2) := hφ.comp (continuous_fst.mul ((continuous_lp l a).comp continuous_snd))
  have hi : Integrable (Function.uncurry fun (g : G.El) (Y : E → G.El) => φ (g * lp l a Y)) (G.probHaar.prod (hM G E)) :=
    Continuous.integrable_of_hasCompactSupport hc2 (HasCompactSupport.of_compactSpace _)
  calc ∫ Y, φ (lp l a Y) ∂hM G E = ∫ _g : G.El, ∫ Y, φ (lp l a Y) ∂hM G E ∂G.probHaar := by simp
    _ = ∫ g, ∫ Y, φ (g * lp l a Y) ∂hM G E ∂G.probHaar := integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ Y, ∫ g, φ (g * lp l a Y) ∂G.probHaar ∂hM G E := integral_integral_swap hi
    _ = ∫ _Y : E → G.El, ∫ g, φ g ∂G.probHaar ∂hM G E :=
        integral_congr_ae (Filter.Eventually.of_forall fun Y => integral_mul_right_eq_self (μ := G.probHaar) φ _)
    _ = _ := by simp

end mono

/-- The Haar mean of the square of the normalised trace. -/
def qq : ℝ := ∫ g, ret G g ^ 2 ∂G.probHaar

theorem qq_pos : 0 < qq G := by
  unfold qq
  refine ((continuous_ret G).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun g => sq_nonneg _) (x := 1) ?_
  show ret G 1 ^ 2 ≠ 0
  simp [ret]

theorem qq_le_one : qq G ≤ 1 := by
  unfold qq
  have h := integral_mono (integrable_of_continuous G ((continuous_ret G).pow 2)) (integrable_const (1 : ℝ)) fun g => by
    have := ret_mem G g
    show ret G g ^ 2 ≤ 1
    nlinarith [this.1, this.2]
  simpa using h

section ortho

variable {G}
variable {E : Type} [Fintype E] [DecidableEq E] {A : Type} [Fintype A] [DecidableEq A] {l : A → Fin 4 → E}
  (hl : Function.Injective fun q : A × Fin 4 => l q.1 q.2)
include hl

/-- The mean of a product over disjoint loops. -/
theorem integral_prod_lk {φ : A → (E → G.El) → ℂ} (hφ : ∀ a, Mono G (Cts G) (lk l a) (φ a)) (U : Finset A) :
    Mono G (Cts G) (U.biUnion (lk l)) (fun Y => ∏ a ∈ U, φ a Y) ∧ ∫ Y, ∏ a ∈ U, φ a Y ∂hM G E = ∏ a ∈ U, ∫ Y, φ a Y ∂hM G E := by
  induction U using Finset.induction_on with
  | empty => exact ⟨by simpa using mono_one (G := G) (∅ : Finset E), by simp⟩
  | insert a U ha ih =>
    have hd : Disjoint (lk l a) (U.biUnion (lk l)) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb => lk_disj hl fun e => ha (e ▸ hb)
    simp_rw [Finset.prod_insert ha]
    rw [Finset.biUnion_insert]
    exact ⟨(hφ a).mul_disj ih.1 hd, by rw [(hφ a).integral_mul ih.1 hd, ih.2]⟩

/-- **Products of disjoint loops are orthogonal under Haar measure**, when the trace has mean zero. -/
theorem integral_loops (hirr : ScalarCommutant G) (h0 : letter G 0 = 0) (S T : Finset A) :
    ∫ Y, loops (G := G) l S Y * loops l T Y ∂hM G E = if S = T then qq G ^ S.card else 0 := by
  have hm : ∀ a, Mono G (Cts G) (lk l a) fun Y => (rt (G := G) l a Y : ℂ) := fun a => (mono_rt hl hirr le_rfl a).subset fun u hu => hu.1
  set φ : A → (E → G.El) → ℂ := fun a Y => (if a ∈ S then (rt l a Y : ℂ) else 1) * (if a ∈ T then (rt l a Y : ℂ) else 1) with hφ
  have hφm : ∀ a, Mono G (Cts G) (lk l a) (φ a) := fun a => by
    have h1 : ∀ R : Finset A, Mono G (Cts G) (lk l a) fun Y => if a ∈ R then (rt (G := G) l a Y : ℂ) else 1 := fun R => by
      by_cases h : a ∈ R
      · simpa only [if_pos h] using hm a
      · simpa only [if_neg h] using mono_one (G := G) (lk l a)
    exact (h1 S).mul_same (h1 T)
  have h1 := (integral_prod_lk hl hφm Finset.univ).2
  have e : ∀ Y, ∏ a, φ a Y = ((loops (G := G) l S Y * loops l T Y : ℝ) : ℂ) := fun Y => by
    rw [hφ]; simp only []
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]
    unfold loops; push_cast; rfl
  have m1 : ∀ a, ∫ Y, (rt (G := G) l a Y : ℂ) ∂hM G E = 0 := fun a => by
    rw [int_ofReal]
    have := integral_lp hl a (continuous_ret G)
    rw [← letter_zero, h0] at this
    unfold rt; rw [this, Complex.ofReal_zero]
  have m2 : ∀ a, ∫ Y, (rt (G := G) l a Y : ℂ) * (rt l a Y : ℂ) ∂hM G E = (qq G : ℂ) := fun a => by
    have : ∫ Y, ret G (lp l a Y) ^ 2 ∂hM G E = ∫ g, ret G g ^ 2 ∂G.probHaar := integral_lp hl a ((continuous_ret G).pow 2)
    unfold qq
    rw [← this, ← int_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show (rt (G := G) l a Y : ℂ) * (rt l a Y : ℂ) = ((ret G (lp l a Y) ^ 2 : ℝ) : ℂ)
    unfold rt; push_cast; ring
  simp_rw [e] at h1
  rw [int_ofReal] at h1
  apply Complex.ofReal_injective
  refine h1.trans ?_
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have : ∀ a, ∫ Y, φ a Y ∂hM G E = if a ∈ S then (qq G : ℂ) else 1 := fun a => by
      rw [hφ]; simp only []
      by_cases h : a ∈ S
      · simp only [if_pos h]; exact m2 a
      · simp only [if_neg h]; simp
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]; push_cast; rfl
  · rw [if_neg hST, Complex.ofReal_zero]
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ S ↔ a ∈ T) := by
      by_contra hcon; push Not at hcon; exact hST (Finset.ext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [hφ]; simp only []
    by_cases h : a ∈ S
    · have h' : a ∉ T := fun h2 => ha ⟨fun _ => h2, fun _ => h⟩
      simp only [if_pos h, if_neg h', mul_one]; exact m1 a
    · have h' : a ∈ T := by by_contra h2; exact ha ⟨fun h3 => absurd h3 h, fun h3 => absurd h3 h2⟩
      simp only [if_neg h, if_pos h', one_mul]; exact m1 a

end ortho

end RH.FixedNetwork
