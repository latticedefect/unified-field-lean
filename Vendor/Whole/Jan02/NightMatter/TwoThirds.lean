import Vendor.Whole.Dec31.FamilyCoupling.Broken
import Vendor.Whole.Dec30.ThesisCh7.TopPair

/-!
# Koide's two thirds and the diagonal's two thirds: one third over one half, from the two halves of the same twelve contacts

Plan: `dag/plans/2027-01-01_derivation_chain_work_list.md`, G 30 ("Koide and the colour diagonal as one theorem on one crystal").

**Tom's sentence** (thesis, chapter 7, line 1770): "The 2/3 itself is the FCC body-diagonal projection, appearing four independent ways: K = 2/3 (Koide); cos²(arccos 1/√3) = (1+1+0)²/(3·2) = 2/3 (the [111] time axis onto a [110] color plane, the magic angle) …".

**Corrected.** The two numbers are not one projection. Each of the twelve contacts either stays in its layer or leaves it. Let `s` be the share that stays. Then
* the cosine squared of a contact that leaves, against the time axis `[111]`, is `1/(3(1 − s))` (**`leaving_angle`**): it is fixed by the contacts that **leave**;
* Koide's quotient, with the shares of `RH.FamilyCoupling.koide_of_contacts`, is `1/(3s)` (**`koide_share`**): it is fixed by the contacts that **stay**.
They agree exactly when `s = ½` (**`agree_iff`**), and the crystal has six of each (`halves`). So both are one third over one half (**`two_thirds`**): what they share is the third, one of the three directions of space, and that the crystal splits its contacts evenly.

**What the tree had**, used by name: the twelve contacts and their heights (`RH.ColourStack.steps`, `height`, `twelve_neighbours`); `restE` (`RH.TurnCost`); `RH.FamilyCoupling.koide_of_contacts`; `RH.ThesisCh7.colour_time_two_thirds`.

* `frame`: the contacts are the same in every direction, `∑ xᵢ xⱼ = 8 δᵢⱼ`. So the mean of the cosine squared against any axis is `⅓` (`mean_third`), and the layer's contacts give nothing to it. That is the whole reason for `leaving_angle`; no number of contacts is put into its proof.

**What it teaches.** A crystal with the same balance in all directions and more contacts inside its layers would have steeper contacts between them and a smaller Koide quotient: the two would move apart.

**What is put in.** That the common part of the three square roots of the masses is the share that stays and the turn the share that goes up: as in `koide_of_contacts`, a reading, with no reason for it in the tree. So this is no derivation of Koide's rule for the measured masses.

**Triviality check.** A tight frame and a mean. The content is the correction.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.TwoThirds

open Finset RH.ColourStack RH.TurnCost

/-! ## The twelve contacts -/

/-- The contacts that stay in their layer. -/
def stay : Finset Disp := steps.filter fun x => height x = 0

/-- The contacts that leave it, up or down. -/
def leave : Finset Disp := steps.filter fun x => ¬height x = 0

/-- The share of the contacts that stay. -/
def stayShare : ℝ := stay.card / steps.card

/-- The share that leave. -/
def leaveShare : ℝ := leave.card / steps.card

/-- The cosine squared of the angle between a step and the time axis `[111]`. -/
def cosSq (x : Disp) : ℝ := ((x 0 + x 1 + x 2 : ℤ) : ℝ) ^ 2 / (((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 : ℤ) : ℝ) * 3)

theorem steps_pos : (0 : ℝ) < steps.card := by rw [twelve_neighbours.1]; norm_num

/-- Every contact does one or the other. -/
theorem shares : stayShare + leaveShare = 1 := by
  have h : (stay.card : ℝ) + leave.card = steps.card := by exact_mod_cast card_filter_add_card_filter_not (s := steps) fun x => height x = 0
  rw [stayShare, leaveShare, ← add_div, h, div_self steps_pos.ne']

/-- **The contacts are alike in every direction.** -/
theorem frame : ∀ i j : Fin 3, ∑ x ∈ steps, x i * x j = if i = j then 8 else 0 := by decide

theorem length_two : ∀ x ∈ steps, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 := by decide

theorem stay_flat : ∀ x ∈ stay, x 0 + x 1 + x 2 = 0 := by decide

theorem leave_alike : ∀ x ∈ leave, ∀ y ∈ leave, (x 0 + x 1 + x 2) ^ 2 = (y 0 + y 1 + y 2) ^ 2 := by decide

/-- **The mean over the contacts is one third**, as it would be over any set that is alike in the three directions. -/
theorem mean_third : ∑ x ∈ steps, cosSq x = steps.card / 3 := by
  have a : ∑ x ∈ steps, (x 0 + x 1 + x 2) ^ 2 = 24 := by
    have e : ∀ x : Disp, (x 0 + x 1 + x 2) ^ 2 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 2 * (x 0 * x 1) + 2 * (x 0 * x 2) + 2 * (x 1 * x 2) := fun x => by ring
    simp only [e, sum_add_distrib, ← mul_sum, frame]
    decide
  have b : ∀ x ∈ steps, cosSq x = ((x 0 + x 1 + x 2 : ℤ) : ℝ) ^ 2 / 6 := fun x hx => by
    rw [cosSq, length_two x hx]; norm_num
  rw [sum_congr rfl b, ← sum_div, twelve_neighbours.1]
  have c : ∑ x ∈ steps, ((x 0 + x 1 + x 2 : ℤ) : ℝ) ^ 2 = 24 := by exact_mod_cast a
  rw [c]; norm_num

/-- **The angle of a contact that leaves is fixed by how many leave**: `cos² · (share that leave) = ⅓`. -/
theorem leaving_angle {x : Disp} (hx : x ∈ leave) : cosSq x * leaveShare = 1 / 3 := by
  have up : ∀ y ∈ leave, cosSq y = cosSq x := fun y hy => by
    have h := leave_alike y hy x hx
    have h' : ((y 0 + y 1 + y 2 : ℤ) : ℝ) ^ 2 = ((x 0 + x 1 + x 2 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    rw [cosSq, cosSq, length_two y (mem_filter.1 hy).1, length_two x (mem_filter.1 hx).1, h']
  have flat : ∀ y ∈ stay, cosSq y = 0 := fun y hy => by rw [cosSq, stay_flat y hy]; simp
  have s : ∑ y ∈ steps, cosSq y = leave.card * cosSq x := by
    rw [← sum_filter_add_sum_filter_not steps (fun y => height y = 0)]
    show ∑ y ∈ stay, cosSq y + ∑ y ∈ leave, cosSq y = _
    rw [sum_congr rfl flat, sum_congr rfl up, sum_const, sum_const, smul_zero, zero_add, nsmul_eq_mul]
  rw [mean_third] at s
  have p := steps_pos.ne'
  rw [leaveShare]
  field_simp
  linear_combination (-3 : ℝ) * s

/-! ## Koide's quotient -/

/-- The sum of the masses over the square of the sum of their roots, for the roots `a + E_j`. -/
def quotient (a : ℝ) (μ : ℂ) : ℝ := (∑ j : Fin 3, (a + restE μ j) ^ 2) / (∑ j : Fin 3, (a + restE μ j)) ^ 2

/-- **The quotient is fixed by the share of the common part**: `⅓ (1 + 2|μ|²/a²)`. -/
theorem quotient_eq {a : ℝ} (ha : a ≠ 0) (μ : ℂ) : quotient a μ = (a ^ 2 + 2 * Complex.normSq μ) / (3 * a ^ 2) := by
  have n : ∑ j : Fin 3, (a + restE μ j) ^ 2 = 3 * (a ^ 2 + 2 * Complex.normSq μ) := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, restE_zero, restE_one, restE_two, Complex.normSq_apply]
    linear_combination (2 * μ.im ^ 2) * sq3
  have d : ∑ j : Fin 3, (a + restE μ j) = 3 * a := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, restE_zero, restE_one, restE_two]; ring
  rw [quotient, n, d]
  field_simp

/-- **Koide's quotient is fixed by how many stay**: with `a²` the share that stays and `2|μ|²` the rest, `Q · (share that stays) = ⅓`. -/
theorem koide_share {a s : ℝ} {μ : ℂ} (hs : s ≠ 0) (ha : a ^ 2 = s) (hμ : 2 * Complex.normSq μ = 1 - s) : quotient a μ * s = 1 / 3 := by
  have a0 : a ≠ 0 := fun h => hs (by rw [← ha, h]; ring)
  rw [quotient_eq a0, ha, hμ]
  field_simp
  ring

/-! ## The two together -/

/-- **The two agree exactly when as many stay as leave.** -/
theorem agree_iff {s c Q : ℝ} (h0 : 0 < s) (h1 : s < 1) (hc : c * (1 - s) = 1 / 3) (hQ : Q * s = 1 / 3) : Q = c ↔ s = 1 / 2 := by
  constructor
  · rintro rfl
    have q0 : Q ≠ 0 := fun h => by rw [h, zero_mul] at hQ; norm_num at hQ
    have e : Q * (2 * s - 1) = 0 := by linear_combination hQ - hc
    linarith [(mul_eq_zero.1 e).resolve_left q0]
  · rintro rfl; linarith

/-- The crystal has six of each. -/
theorem halves : stayShare = 1 / 2 ∧ leaveShare = 1 / 2 := by
  have h : stayShare = 1 / 2 := by
    rw [stayShare, show stay.card = 6 from twelve_neighbours.2.2.1, twelve_neighbours.1]; norm_num
  exact ⟨h, by linarith [shares]⟩

/-- **One third over one half, twice**: with the shares of `koide_of_contacts` the quotient is `⅔` because half of the contacts stay, and every contact that leaves makes the angle with cosine squared `⅔` with the time axis because half of them leave. -/
theorem two_thirds {a : ℝ} {μ : ℂ} (ha : a ^ 2 = (steps.filter fun x => height x = 0).card / steps.card)
    (hμ : Complex.normSq μ = (steps.filter fun x => height x = 1).card / steps.card) :
    (quotient a μ * stayShare = 1 / 3 ∧ ∀ x ∈ leave, cosSq x * leaveShare = 1 / 3) ∧ quotient a μ = 2 / 3 ∧ ∀ x ∈ leave, cosSq x = 2 / 3 := by
  obtain ⟨hs, hl⟩ := halves
  have m : 2 * Complex.normSq μ = 1 - stayShare := by
    rw [hμ, hs, twelve_neighbours.2.2.2.2.1, twelve_neighbours.1]; norm_num
  have k := koide_share (s := stayShare) (by rw [hs]; norm_num) ha m
  refine ⟨⟨k, fun x hx => leaving_angle hx⟩, ?_, fun x hx => ?_⟩
  · rw [hs] at k; linarith
  · have := leaving_angle hx
    rw [hl] at this; linarith

/-- The quotient is that of `RH.FamilyCoupling.koide_of_contacts`: the same rule, written as a quotient. -/
theorem quotient_is_koide {a : ℝ} {μ : ℂ} (ha0 : a ≠ 0) (ha : a ^ 2 = (steps.filter fun x => height x = 0).card / steps.card)
    (hμ : Complex.normSq μ = (steps.filter fun x => height x = 1).card / steps.card) : quotient a μ = 2 / 3 := by
  have h := RH.FamilyCoupling.koide_of_contacts ha hμ
  have d : ∑ j : Fin 3, (a + restE μ j) = 3 * a := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, restE_zero, restE_one, restE_two]; ring
  rw [quotient, h, mul_div_assoc, div_self (by rw [d]; positivity), mul_one]

/-- The contact `[110]` is the angle of `RH.ThesisCh7.colour_time_two_thirds`. -/
theorem diagonal_is_contact : ![1, 1, 0] ∈ leave ∧ cosSq ![1, 1, 0] = 2 / 3 := by
  refine ⟨by decide, ?_⟩
  have h := RH.ThesisCh7.colour_time_two_thirds
  simp only [dotProduct, Fin.sum_univ_three] at h
  have e : cosSq ![1, 1, 0] = (1 + 1 : ℝ) ^ 2 / ((1 + 1) * 3) := by
    show (((1 + 1 + 0 : ℤ)) : ℝ) ^ 2 / (((1 ^ 2 + 1 ^ 2 + 0 ^ 2 : ℤ) : ℝ) * 3) = _
    norm_num
  rw [e]
  simp at h
  rw [div_eq_div_iff (by norm_num) (by norm_num)]
  linarith

end RH.NightMatter.TwoThirds

end

#print axioms RH.NightMatter.TwoThirds.mean_third
#print axioms RH.NightMatter.TwoThirds.leaving_angle
#print axioms RH.NightMatter.TwoThirds.koide_share
#print axioms RH.NightMatter.TwoThirds.agree_iff
#print axioms RH.NightMatter.TwoThirds.two_thirds
#print axioms RH.NightMatter.TwoThirds.quotient_is_koide
#print axioms RH.NightMatter.TwoThirds.diagonal_is_contact
