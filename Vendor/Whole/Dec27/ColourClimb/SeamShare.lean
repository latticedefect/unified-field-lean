import Vendor.Whole.Dec27.ColourClimb.GasChain
import Vendor.Whole.Dec25.ToricCode.TwistDeletion

/-!
# What a seam costs: a quark link for each of its plaquettes, in every box

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

The box `(m+2) × (a+1) × b × c`, the centre element `z` on the faces of the plane (time, first direction) over one place `(t₀, a₀)`.

* `seamF_time`, `seamF_layer`: central factors on the links of one slice, or on the time links of one step, move the seam to the next place. `gasT_seam`: so a set of faces does not know where the seam is, and `gasT_free`: it does not feel a seam that can be put where it has no face.
* `inner_card`: a set that feels the seam has a time face in every layer at every time, so at least `(a+1) m` of the faces that pay a quark link.
* **`seam_share`**: `Z - Z_z ≤ 2 (33 M/32)^{b c} ρ^{(a+1) m} Z`, if `M^33 δ ≤ κ₀` and `M^33 u ≤ κ₀ ρ`. The thickness `b c` is paid once, not in every step.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- An import makes these instances everywhere; `Rooted` and `PrimeOrbits` are stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 Finset RH.OneBox
open RH.PrimeOrbits (One)
open RH.CubeGlue (Pair)

theorem pair_cases : ∀ q : Pair, q = tp 0 ∨ q = tp 1 ∨ q = tp 2 ∨ q = sp ⟨(0, 1), by decide⟩ ∨ q = sp ⟨(0, 2), by decide⟩ ∨ q = sp ⟨(1, 2), by decide⟩ := by decide

section seam

variable {N : ℕ} [NeZero N] {n a b c : ℕ}

/-- The sites of the box. -/
abbrev Bx (n a b c : ℕ) : Type := ZMod n × Fin (a + 1) × Fin b × Fin c

/-- The shifts of the box. -/
abbrev bsh (n a b c : ℕ) : Fin 4 → Bx n a b c → Bx n a b c := timeSh n (sliceSh (a + 1) b c)

/-- `z` on the faces of the plane (time, first direction) over the place `(t₀, a₀)`. -/
def seamF (z : SUN N) (t₀ : ZMod n) (a₀ : Fin (a + 1)) (p : Bx n a b c × Pair) : SUN N := if p.1.1 = t₀ ∧ p.1.2.1 = a₀ ∧ p.2 = tp 0 then z else 1

theorem bsh_inj (μ : Fin 4) : Function.Injective (bsh n a b c μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · rintro ⟨t, i₁, j₁, k₁⟩ ⟨t', i₂, j₂, k₂⟩ h
    have h' : (t + 1, i₁, j₁, k₁) = (t' + 1, i₂, j₂, k₂) := h
    simpa using h'
  · rintro ⟨t, i₁, j₁, k₁⟩ ⟨t', i₂, j₂, k₂⟩ h
    fin_cases i
    · have h' : (t, finRotate _ i₁, j₁, k₁) = (t', finRotate _ i₂, j₂, k₂) := h
      simpa using h'
    · have h' : (t, i₁, finRotate _ j₁, k₁) = (t', i₂, finRotate _ j₂, k₂) := h
      simpa using h'
    · have h' : (t, i₁, j₁, finRotate _ k₁) = (t', i₂, j₂, finRotate _ k₂) := h
      simpa using h'

/-- The factors that move the seam one step in time. -/
def cTime (z : SUN N) (t₀ : ZMod n) (a₀ : Fin (a + 1)) (x : Bx n a b c) (μ : Fin 4) : SUN N := if (x.1 = t₀ + 1 ∧ x.2.1 = a₀) ∧ μ = 1 then z else 1

/-- The factors that move the seam one layer. -/
def cLayer (z : SUN N) (t₀ : ZMod n) (a₀ : Fin (a + 1)) (x : Bx n a b c) (μ : Fin 4) : SUN N := if (x.1 = t₀ ∧ x.2.1 = a₀ + 1) ∧ μ = 0 then z⁻¹ else 1

theorem seamF_time (z : SUN N) (t₀ : ZMod n) (a₀ : Fin (a + 1)) (p : Bx n a b c × Pair) : seamF z t₀ a₀ p = seamF z (t₀ + 1) a₀ p * dface (bsh n a b c) (cTime z t₀ a₀) p := by
  obtain ⟨⟨t, i, j, k⟩, q⟩ := p
  have c1 : ∀ (x : Bx n a b c) (μ : Fin 4), μ ≠ 1 → cTime z t₀ a₀ x μ = 1 := fun x μ h => if_neg fun h' => h h'.2
  rcases pair_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), tp 0) = cTime z t₀ a₀ (t, i, j, k) 0 * cTime z t₀ a₀ (t + 1, i, j, k) 1 * (cTime z t₀ a₀ (t, finRotate _ i, j, k) 0)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 1)⁻¹ := rfl
    rw [h1, c1 _ 0 (by decide), c1 _ 0 (by decide)]
    unfold cTime seamF
    simp only [add_left_inj, and_true, one_mul, inv_one, mul_one]
    split_ifs <;> simp
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), tp 1) = cTime z t₀ a₀ (t, i, j, k) 0 * cTime z t₀ a₀ (t + 1, i, j, k) 2 * (cTime z t₀ a₀ (t, i, finRotate _ j, k) 0)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 2)⁻¹ := rfl
    rw [h1, c1 _ 0 (by decide), c1 _ 0 (by decide), c1 _ 2 (by decide), c1 _ 2 (by decide)]
    simp [seamF, show (tp 1 : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), tp 2) = cTime z t₀ a₀ (t, i, j, k) 0 * cTime z t₀ a₀ (t + 1, i, j, k) 3 * (cTime z t₀ a₀ (t, i, j, finRotate _ k) 0)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 0 (by decide), c1 _ 0 (by decide), c1 _ 3 (by decide), c1 _ 3 (by decide)]
    simp [seamF, show (tp 2 : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), sp ⟨(0, 1), by decide⟩) = cTime z t₀ a₀ (t, i, j, k) 1 * cTime z t₀ a₀ (t, finRotate _ i, j, k) 2 * (cTime z t₀ a₀ (t, i, finRotate _ j, k) 1)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 2)⁻¹ := rfl
    rw [h1, c1 _ 2 (by decide), c1 _ 2 (by decide), show cTime z t₀ a₀ (t, i, finRotate _ j, k) 1 = cTime z t₀ a₀ (t, i, j, k) 1 from rfl]
    simp [seamF, show (sp ⟨(0, 1), by decide⟩ : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), sp ⟨(0, 2), by decide⟩) = cTime z t₀ a₀ (t, i, j, k) 1 * cTime z t₀ a₀ (t, finRotate _ i, j, k) 3 * (cTime z t₀ a₀ (t, i, j, finRotate _ k) 1)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 3 (by decide), c1 _ 3 (by decide), show cTime z t₀ a₀ (t, i, j, finRotate _ k) 1 = cTime z t₀ a₀ (t, i, j, k) 1 from rfl]
    simp [seamF, show (sp ⟨(0, 2), by decide⟩ : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cTime z t₀ a₀) ((t, i, j, k), sp ⟨(1, 2), by decide⟩) = cTime z t₀ a₀ (t, i, j, k) 2 * cTime z t₀ a₀ (t, i, finRotate _ j, k) 3 * (cTime z t₀ a₀ (t, i, j, finRotate _ k) 2)⁻¹ * (cTime z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 2 (by decide), c1 _ 2 (by decide), c1 _ 3 (by decide), c1 _ 3 (by decide)]
    simp [seamF, show (sp ⟨(1, 2), by decide⟩ : Pair) ≠ tp 0 by decide]

theorem seamF_layer (z : SUN N) (t₀ : ZMod n) (a₀ : Fin (a + 1)) (p : Bx n a b c × Pair) : seamF z t₀ a₀ p = seamF z t₀ (a₀ + 1) p * dface (bsh n a b c) (cLayer z t₀ a₀) p := by
  obtain ⟨⟨t, i, j, k⟩, q⟩ := p
  have c1 : ∀ (x : Bx n a b c) (μ : Fin 4), μ ≠ 0 → cLayer z t₀ a₀ x μ = 1 := fun x μ h => if_neg fun h' => h h'.2
  rcases pair_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), tp 0) = cLayer z t₀ a₀ (t, i, j, k) 0 * cLayer z t₀ a₀ (t + 1, i, j, k) 1 * (cLayer z t₀ a₀ (t, finRotate _ i, j, k) 0)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 1)⁻¹ := rfl
    rw [h1, c1 _ 1 (by decide), c1 _ 1 (by decide)]
    unfold cLayer seamF
    simp only [finRotate_apply, add_left_inj, and_true, inv_one, mul_one]
    split_ifs <;> simp
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), tp 1) = cLayer z t₀ a₀ (t, i, j, k) 0 * cLayer z t₀ a₀ (t + 1, i, j, k) 2 * (cLayer z t₀ a₀ (t, i, finRotate _ j, k) 0)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 2)⁻¹ := rfl
    rw [h1, c1 _ 2 (by decide), c1 _ 2 (by decide), show cLayer z t₀ a₀ (t, i, finRotate _ j, k) 0 = cLayer z t₀ a₀ (t, i, j, k) 0 from rfl]
    simp [seamF, show (tp 1 : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), tp 2) = cLayer z t₀ a₀ (t, i, j, k) 0 * cLayer z t₀ a₀ (t + 1, i, j, k) 3 * (cLayer z t₀ a₀ (t, i, j, finRotate _ k) 0)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 3 (by decide), c1 _ 3 (by decide), show cLayer z t₀ a₀ (t, i, j, finRotate _ k) 0 = cLayer z t₀ a₀ (t, i, j, k) 0 from rfl]
    simp [seamF, show (tp 2 : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), sp ⟨(0, 1), by decide⟩) = cLayer z t₀ a₀ (t, i, j, k) 1 * cLayer z t₀ a₀ (t, finRotate _ i, j, k) 2 * (cLayer z t₀ a₀ (t, i, finRotate _ j, k) 1)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 2)⁻¹ := rfl
    rw [h1, c1 _ 1 (by decide), c1 _ 1 (by decide), c1 _ 2 (by decide), c1 _ 2 (by decide)]
    simp [seamF, show (sp ⟨(0, 1), by decide⟩ : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), sp ⟨(0, 2), by decide⟩) = cLayer z t₀ a₀ (t, i, j, k) 1 * cLayer z t₀ a₀ (t, finRotate _ i, j, k) 3 * (cLayer z t₀ a₀ (t, i, j, finRotate _ k) 1)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 1 (by decide), c1 _ 1 (by decide), c1 _ 3 (by decide), c1 _ 3 (by decide)]
    simp [seamF, show (sp ⟨(0, 2), by decide⟩ : Pair) ≠ tp 0 by decide]
  · have h1 : dface (bsh n a b c) (cLayer z t₀ a₀) ((t, i, j, k), sp ⟨(1, 2), by decide⟩) = cLayer z t₀ a₀ (t, i, j, k) 2 * cLayer z t₀ a₀ (t, i, finRotate _ j, k) 3 * (cLayer z t₀ a₀ (t, i, j, finRotate _ k) 2)⁻¹ * (cLayer z t₀ a₀ (t, i, j, k) 3)⁻¹ := rfl
    rw [h1, c1 _ 2 (by decide), c1 _ 2 (by decide), c1 _ 3 (by decide), c1 _ 3 (by decide)]
    simp [seamF, show (sp ⟨(1, 2), by decide⟩ : Pair) ≠ tp 0 by decide]

variable [NeZero n] (w : C(SUN N, ℝ)) {z : SUN N}

/-- **A set of faces does not know where the seam is.** -/
theorem gasT_seam (hz : ∀ g, z * g = g * z) (Y : Finset (Bx n a b c × Pair)) (t₀ t₁ : ZMod n) (a₀ a₁ : Fin (a + 1)) : gasT (bsh n a b c) w (seamF z t₀ a₀) Y = gasT (bsh n a b c) w (seamF z t₁ a₁) Y := by
  have hz' : ∀ g, z⁻¹ * g = g * z⁻¹ := fun g => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]
  have h1 : ∀ (t : ZMod n) (i : Fin (a + 1)), gasT (bsh n a b c) w (seamF z t i) Y = gasT (bsh n a b c) w (seamF z (t + 1) i) Y := fun t i =>
    gasT_move _ w (c := cTime z t i) (fun x μ g => by unfold cTime; split_ifs <;> simp [hz]) fun p _ => seamF_time z t i p
  have h2 : ∀ (t : ZMod n) (i : Fin (a + 1)), gasT (bsh n a b c) w (seamF z t i) Y = gasT (bsh n a b c) w (seamF z t (i + 1)) Y := fun t i =>
    gasT_move _ w (c := cLayer z t i) (fun x μ g => by unfold cLayer; split_ifs <;> simp [hz']) fun p _ => seamF_layer z t i p
  exact (RH.ToricCode.zmod_eq_of_step (f := fun t => gasT (bsh n a b c) w (seamF z t a₀) Y) (fun t => h1 t a₀) t₀ t₁).trans
    (RH.ToricCode.zmod_eq_of_step (L := a + 1) (f := fun i : ZMod (a + 1) => gasT (bsh n a b c) w (seamF z t₁ (i : Fin (a + 1))) Y) (fun i => h2 t₁ i) a₀ a₁)

/-- **A set that leaves one place of the plane free does not feel the seam.** -/
theorem gasT_free (hz : ∀ g, z * g = g * z) {Y : Finset (Bx n a b c × Pair)} (t₀ : ZMod n) (a₀ : Fin (a + 1)) {t₁ : ZMod n} {a₁ : Fin (a + 1)} (h : ∀ r, ((t₁, a₁, r), tp 0) ∉ Y) :
    gasT (bsh n a b c) w (seamF z t₀ a₀) Y = gasT (bsh n a b c) w (fun _ => 1) Y := by
  rw [gasT_seam w hz Y t₀ t₁ a₀ a₁]
  refine gasT_congr _ w fun p hp => if_neg ?_
  rintro ⟨h1, h2, h3⟩
  obtain ⟨⟨t, i, r⟩, q⟩ := p
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact h r hp

end seam

/-! ### The count -/

section share

variable {N : ℕ} [NeZero N] {m a b c : ℕ}

/-- The faces that pay a quark link. -/
def Inner (p : Bx (m + 2) a b c × Pair) : Prop := p.2.1.1 = 0 ∧ p.1.1 ≠ 0 ∧ p.1.1 + 1 ≠ 0

instance : DecidablePred (Inner (m := m) (a := a) (b := b) (c := c)) := fun p => by unfold Inner; infer_instance

theorem inner_times : m ≤ (univ.filter fun t : ZMod (m + 2) => t ≠ 0 ∧ t + 1 ≠ 0).card := by
  have h1 : (univ : Finset (ZMod (m + 2))) ⊆ (univ.filter fun t : ZMod (m + 2) => t ≠ 0 ∧ t + 1 ≠ 0) ∪ {0, -1} := fun t _ => by
    by_cases h : t ≠ 0 ∧ t + 1 ≠ 0
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · refine mem_union_right _ ?_
      rw [mem_insert, mem_singleton]
      by_contra h2
      push Not at h2
      exact h ⟨h2.1, fun h3 => h2.2 (eq_neg_of_add_eq_zero_left h3)⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_univ, ZMod.card] at h2
  have h3 : ({0, -1} : Finset (ZMod (m + 2))).card ≤ 2 := card_le_two
  omega

/-- **A set that feels the seam has a quark link in every layer at every inner time.** -/
theorem inner_card {Y : Finset (Bx (m + 2) a b c × Pair)} (h : ∀ t i, ∃ r, ((t, i, r), tp 0) ∈ Y) : (a + 1) * m ≤ (Y.filter Inner).card := by
  have h1 : ((univ.filter fun t : ZMod (m + 2) => t ≠ 0 ∧ t + 1 ≠ 0) ×ˢ (univ : Finset (Fin (a + 1)))).card ≤ (Y.filter Inner).card := by
    refine card_le_card_of_surjOn (fun p : Bx (m + 2) a b c × Pair => (p.1.1, p.1.2.1)) ?_
    rintro ⟨t, i⟩ hti
    have ht := (mem_filter.1 (mem_product.1 (mem_coe.1 hti)).1).2
    obtain ⟨r, hr⟩ := h t i
    exact ⟨((t, i, r), tp 0), mem_coe.2 (mem_filter.2 ⟨hr, rfl, ht.1, ht.2⟩), rfl⟩
  rw [card_product, card_univ, Fintype.card_fin] at h1
  calc (a + 1) * m = m * (a + 1) := mul_comm _ _
    _ ≤ _ := (Nat.mul_le_mul_right _ inner_times).trans h1

/-- The weight of one face for which the sets on the seam are summed. -/
def κ₀ : ℝ := 1 / 33 * (1 - 1 / 33) ^ 32

theorem κ₀_pos : 0 < κ₀ := by unfold κ₀; positivity

/-- What a set that feels the seam weighs. -/
theorem fac_pow {u δ B ρ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h2 : B * δ ≤ κ₀) (h3 : B * u ≤ κ₀ * ρ) {Y : Finset (Bx (m + 2) a b c × Pair)} (h : ∀ t i, ∃ r, ((t, i, r), tp 0) ∈ Y) :
    B ^ Y.card * ∏ p ∈ Y, fac u δ p ≤ κ₀ ^ Y.card * ρ ^ ((a + 1) * m) := by
  have e1 : B ^ Y.card * ∏ p ∈ Y, fac u δ p = ∏ p ∈ Y, B * fac u δ p := by rw [prod_mul_distrib, prod_const]
  have e2 : ∏ p ∈ Y, κ₀ * (if Inner p then ρ else 1) = κ₀ ^ Y.card * ρ ^ (Y.filter Inner).card := by rw [prod_mul_distrib, prod_const, ← prod_filter, prod_const]
  rw [e1]
  calc ∏ p ∈ Y, B * fac u δ p ≤ ∏ p ∈ Y, κ₀ * (if Inner p then ρ else 1) := by
        refine prod_le_prod (fun p _ => mul_nonneg hB (by unfold fac; split_ifs <;> assumption)) fun p _ => ?_
        unfold fac
        by_cases hp : Inner p
        · rw [if_pos hp, if_pos (show p.2.1.1 = 0 ∧ p.1.1 ≠ 0 ∧ p.1.1 + 1 ≠ 0 from hp)]; exact h3
        · rw [if_neg hp, if_neg (show ¬(p.2.1.1 = 0 ∧ p.1.1 ≠ 0 ∧ p.1.1 + 1 ≠ 0) from hp), mul_one]; exact h2
    _ = κ₀ ^ Y.card * ρ ^ (Y.filter Inner).card := e2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (inner_card h)) (pow_nonneg κ₀_pos.le _)

/-- The faces of the seam. -/
def seamQ (m a b c : ℕ) : Finset (Bx (m + 2) a b c × Pair) := univ.filter fun p => p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ p.2 = tp 0

theorem seamQ_card : (seamQ m a b c).card ≤ b * c := by
  have h : (seamQ m a b c).card ≤ (univ : Finset (Fin b × Fin c)).card := by
    refine card_le_card_of_injOn (fun p => p.1.2.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    rintro ⟨⟨t, i, r⟩, q⟩ hp ⟨⟨t', i', r'⟩, q'⟩ hp' h
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨-, h1', h2', h3'⟩ := mem_filter.1 (mem_coe.1 hp')
    simp only at h h1 h2 h3 h1' h2' h3'
    rw [h, h1, h2, h3, h1', h2', h3']
  rwa [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h

variable {w : C(SUN N, ℝ)} {z : SUN N}

/-- **What a seam costs**, in every box: the thickness is paid once, and a quark link for each layer at each inner time. -/
theorem seam_share {u δ M ρ : ℝ} (hw : ∫ g, w g ∂sunHaar N = 1) (h1 : One (sunHaar N) w u) (hu : 0 ≤ u) (hδ : ∀ g, |w g - 1| ≤ δ) (hM : 1 ≤ M) (hw0 : ∀ g, 0 ≤ w g) (hMw : ∀ g, 1 ≤ M * w g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h2 : M ^ 33 * δ ≤ κ₀) (h3 : M ^ 33 * u ≤ κ₀ * ρ) (hz : ∀ g, z * g = g * z) :
    gasW (bsh (m + 2) a b c) w (fun _ => 1) univ - gasW (bsh (m + 2) a b c) w (seamF z 0 0) univ ≤ 2 * (33 / 32 * M) ^ (b * c) * ρ ^ ((a + 1) * m) * gasW (bsh (m + 2) a b c) w (fun _ => 1) univ := by
  set sh := bsh (m + 2) a b c with hsh
  set Q := seamQ m a b c with hQ
  set Z := gasW sh w (fun _ => 1) univ with hZ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 1)
  have hM0 : 0 ≤ M := by linarith
  have hZ0 : 0 ≤ Z := gasW_nonneg sh _ hw0 _
  have hρ : 0 ≤ ρ ^ ((a + 1) * m) := pow_nonneg hρ0 _
  have hD := deg_le sh (bsh_inj (n := m + 2) (a := a) (b := b) (c := c))
  have e1 := gas_expand sh w (fun _ => 1) Q fun _ _ => rfl
  have e2 := gas_expand sh w (seamF z 0 0) Q fun p hp => if_neg fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩)
  have term : ∀ Y ∈ rooted (Adj4 sh) Q, gasT sh w (fun _ => 1) Y * gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) - gasT sh w (seamF z 0 0) Y * gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) ≤
      2 * M ^ Q.card * ρ ^ ((a + 1) * m) * Z * κ₀ ^ Y.card := fun Y _ => by
    have hW0 : 0 ≤ gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) := gasW_nonneg sh _ hw0 _
    by_cases hY : ∀ t i, ∃ r, ((t, i, r), tp 0) ∈ Y
    · have hW : gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) ≤ M ^ (33 * Y.card + Q.card) * Z := by
        refine gasW_le sh _ hM hw0 hMw _ ?_
        have := card_rim (Adj := Adj4 sh) (Q := Q) hD Y
        omega
      have b1 := (abs_le.1 (gasT_le (sliceSh (a + 1) b c) hw h1 hu hδ (fun _ => 1) Y)).2
      have b2 := (abs_le.1 (gasT_le (sliceSh (a + 1) b c) hw h1 hu hδ (seamF z 0 0) Y)).1
      have hP : 0 ≤ ∏ p ∈ Y, fac u δ p := prod_nonneg fun p _ => by unfold fac; split_ifs <;> assumption
      have b3 : gasT sh w (fun _ => 1) Y - gasT sh w (seamF z 0 0) Y ≤ 2 * ∏ p ∈ Y, fac u δ p := by
        have b1' : gasT sh w (fun _ => 1) Y ≤ ∏ p ∈ Y, fac u δ p := b1
        have b2' : -∏ p ∈ Y, fac u δ p ≤ gasT sh w (seamF z 0 0) Y := b2
        linarith
      have b4 := fac_pow (B := M ^ 33) hu hδ0 (pow_nonneg hM0 _) hρ0 hρ1 h2 h3 hY
      rw [← sub_mul]
      calc _ ≤ (2 * ∏ p ∈ Y, fac u δ p) * (M ^ (33 * Y.card + Q.card) * Z) := mul_le_mul b3 hW hW0 (by linarith)
        _ = 2 * M ^ Q.card * Z * ((M ^ 33) ^ Y.card * ∏ p ∈ Y, fac u δ p) := by rw [pow_add, pow_mul]; ring
        _ ≤ 2 * M ^ Q.card * Z * (κ₀ ^ Y.card * ρ ^ ((a + 1) * m)) := mul_le_mul_of_nonneg_left b4 (by positivity)
        _ = _ := by ring
    · push Not at hY
      obtain ⟨t, i, h⟩ := hY
      rw [show gasT sh w (seamF z 0 0) Y = gasT sh w (fun _ => 1) Y from gasT_free w hz 0 0 h, sub_self]
      have := κ₀_pos
      positivity
  have hsum := rooted_weight (Adj := Adj4 sh) (Q := Q) hD (g := 1 / 33) (by norm_num) (by norm_num)
  have hC : 0 ≤ 2 * M ^ Q.card * ρ ^ ((a + 1) * m) * Z := by positivity
  calc Z - gasW sh w (seamF z 0 0) univ = ∑ Y ∈ rooted (Adj4 sh) Q, (gasT sh w (fun _ => 1) Y * gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y) - gasT sh w (seamF z 0 0) Y * gasW sh w (fun _ => 1) (out (Adj4 sh) Q Y)) := by
        rw [sum_sub_distrib, ← e1, ← e2]
    _ ≤ ∑ Y ∈ rooted (Adj4 sh) Q, 2 * M ^ Q.card * ρ ^ ((a + 1) * m) * Z * κ₀ ^ Y.card := sum_le_sum term
    _ = 2 * M ^ Q.card * ρ ^ ((a + 1) * m) * Z * ∑ Y ∈ rooted (Adj4 sh) Q, κ₀ ^ Y.card := by rw [mul_sum]
    _ ≤ 2 * M ^ Q.card * ρ ^ ((a + 1) * m) * Z * ((1 - 1 / 33) ^ Q.card)⁻¹ := mul_le_mul_of_nonneg_left hsum hC
    _ = 2 * (33 / 32 * M) ^ Q.card * ρ ^ ((a + 1) * m) * Z := by
        rw [mul_pow, ← inv_pow, show ((1 : ℝ) - 1 / 33)⁻¹ = 33 / 32 by norm_num]; ring
    _ ≤ 2 * (33 / 32 * M) ^ (b * c) * ρ ^ ((a + 1) * m) * Z := by
        have h4 : (33 / 32 * M) ^ Q.card ≤ (33 / 32 * M) ^ (b * c) := pow_le_pow_right₀ (by linarith) seamQ_card
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρ) hZ0

end share

end RH.ColourClimb

end
