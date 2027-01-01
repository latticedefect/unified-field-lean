import Vendor.Whole.Jan01.CuspDressing.Price

/-!
# Why light's unit counts the steps inside and matter's does not: light can come back, and matter cannot

Tom, 2027-01-01: "Chase the unit", "it is the math, number theory that supports".

**In plain words.** One law holds for both: what comes into a place goes out by its ways. A quantum at the place can go out by a way `v`, with the weight `w v`; or go inside, walk there by `K`, and come
back to the place, with any weights `q` in and `r` back (`cell`).

* **What shares a place** may be there again and again. Its sum over all walks is the inverse of the matrix, and each round inside comes back to the start: the ways get `Σ w / (1 − back)`
  (**`out_sharing`**). So nothing is lost exactly if the ways and the rounds inside add up to one (**`law_sharing`**). That is light, and with the network at 167 inside it is the equation for `α`
  (**`light_law`**).
* **What excludes** has one open way and, beside it, closed ways that never meet it: where it is, nothing else is. That is the cofactor (`one_hop_and_the_loops`, `sea_is_cofactor`). Then the rounds through
  the place are not there, whatever `q`, `r` and `K` are (**`no_return`**), and beside its sea the ways get `Σ w` (**`out_excluding`**). So nothing is lost exactly if the ways alone add up to one
  (**`law_excluding`**). That is matter, and with the roots of `E₈` for its ways each has `1/240` (**`matter_law`**).
* **`matter_delta`**: and `δ` is the same number whatever way in and back there is between the place and the sea.

**What it teaches.** That the one unit counts the steps inside and the other does not is no second rule. It is one law, and the difference between the two kinds of quanta. In `Price.lean` it stood as put in.

**Put in, and not derived.** That matter's weight is compared with that of the sea beside it, `det K`, and not with all closed ways, those through the place too; that is what it is for the place to be taken. And what
`Sea.lean` and `Price.lean` have: that matter goes by the roots, that hop and sea are one walk, and that a hop comes with one step of the whole sea.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspDressing

open Matrix RH.GapSurvival RH.Thesis.PackingE8
open RH.DressedLight (Dressed steps)

section cell
variable {F : Type*} [Field F] {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]

/-- A place with its ways out, each with its weight. -/
def place (w : V → F) : Matrix (Unit ⊕ V) (Unit ⊕ V) F := fromBlocks 1 (of fun _ v => -w v) 0 1

theorem place_det (w : V → F) : (place w).det = 1 := by rw [place, det_fromBlocks_zero₂₁, det_one, det_one, one_mul]

theorem place_way (w : V → F) (v : V) : (place w).adjugate (Sum.inl ()) (Sum.inr v) = w v := by
  let B : Matrix (Unit ⊕ V) (Unit ⊕ V) F := fromBlocks 1 (of fun _ v => w v) 0 1
  have h : place w * B = 1 := by
    rw [place, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp
    · ext i j; simp
    · simp
    · simp
  have a : (place w).adjugate = B := by
    calc (place w).adjugate = (place w).adjugate * (place w * B) := by rw [h, Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc, adjugate_mul, place_det, one_smul, Matrix.one_mul]
  rw [a]; rfl

/-- **The place, its ways out, and the inside**: `q` the weights to go in, `K` the inside (one less its steps), `r` the weights to come back. -/
def cell (w : V → F) (q r : κ → F) (K : Matrix κ κ F) : Matrix ((Unit ⊕ V) ⊕ κ) ((Unit ⊕ V) ⊕ κ) F :=
  fromBlocks (place w) (of fun i j => if i = Sum.inl () then -q j else 0) (of fun i j => if j = Sum.inl () then -r i else 0) K

/-- **One open way, and closed ways that do not meet it: no round through the place is in it.** -/
theorem no_return (w : V → F) (q r : κ → F) (K : Matrix κ κ F) (v : V) :
    (cell w q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) = w v * K.det := by
  let Q : Matrix (Unit ⊕ V) κ F := of fun i j => if i = Sum.inl () then -q j else 0
  let P := (place w).updateRow (Sum.inr v) (Pi.single (Sum.inl ()) 1)
  let L : Matrix ((Unit ⊕ V) ⊕ κ) ((Unit ⊕ V) ⊕ κ) F := fromBlocks 1 0 (of fun i j => if j = Sum.inr v then -r i else 0) 1
  have e : (cell w q r K).updateRow (Sum.inl (Sum.inr v)) (Pi.single (Sum.inl (Sum.inl ())) 1) = L * fromBlocks P Q 0 K := by
    rw [fromBlocks_multiply]
    ext (i | i) (j | j)
    · by_cases h : i = Sum.inr v
      · subst h; simp [P, Pi.single_apply]
      · rw [updateRow_ne (by simpa using h)]; simp [cell, P, updateRow_ne h]
    · by_cases h : i = Sum.inr v
      · subst h; simp [Q]
      · rw [updateRow_ne (by simpa using h)]; simp [cell, Q]
    · have row : P (Sum.inr v) = Pi.single (Sum.inl ()) 1 := updateRow_self
      rw [updateRow_ne (by simp), cell, fromBlocks_apply₂₁, fromBlocks_apply₂₁, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single (Sum.inr v) (fun k _ hk => by rw [of_apply, if_neg hk, zero_mul]) fun h => absurd (Finset.mem_univ _) h, row]
      simp [Pi.single_apply]
    · rw [updateRow_ne (by simp)]
      simp [cell, Matrix.mul_apply, Q]
  rw [adjugate_apply, e, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, one_mul, ← place_way w v, adjugate_apply]

/-- All rounds inside that begin and end at the place, once. -/
def back (q r : κ → F) (K : Matrix κ κ F) : F := ∑ i, ∑ j, q i * K⁻¹ i j * r j

theorem cell_det (w : V → F) (q r : κ → F) {K : Matrix κ κ F} (hK : K.det ≠ 0) : (cell w q r K).det = K.det * (1 - back q r K) := by
  have := invertibleOfIsUnitDet K (isUnit_iff_ne_zero.2 hK)
  rw [cell, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  congr 1
  have e : place w - (of fun i j => if i = Sum.inl () then -q j else 0) * K⁻¹ * (of fun i j => if j = Sum.inl () then -r i else 0) =
      fromBlocks (of fun _ _ => 1 - back q r K) (of fun _ v => -w v) 0 1 := by
    ext (i | i) (j | j)
    · simp only [place, Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.mul_apply, of_apply, if_true, Matrix.one_apply, back]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp [place, Matrix.mul_apply]
    · simp [place, Matrix.mul_apply]
    · simp [place, Matrix.mul_apply]
  rw [e, det_fromBlocks_zero₂₁, det_one, mul_one, det_unique]; rfl

/-- **What excludes: beside its sea the ways get their own weights**, and no step inside is counted. -/
theorem out_excluding (w : V → F) (q r : κ → F) {K : Matrix κ κ F} (hK : K.det ≠ 0) :
    ∑ v, (cell w q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) / K.det = ∑ v, w v :=
  Finset.sum_congr rfl fun v _ => by rw [no_return, mul_div_cancel_right₀ _ hK]

/-- **What shares: each round inside brings it back to the start.** -/
theorem out_sharing (w : V → F) (q r : κ → F) {K : Matrix κ κ F} (hK : K.det ≠ 0) :
    ∑ v, (cell w q r K)⁻¹ (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) = (∑ v, w v) / (1 - back q r K) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, no_return, cell_det w q r hK, Ring.inverse_eq_inv', mul_inv]
  field_simp

/-- **Nothing is lost of what excludes exactly if its ways add up to one.** -/
theorem law_excluding (w : V → F) (q r : κ → F) {K : Matrix κ κ F} (hK : K.det ≠ 0) :
    ∑ v, (cell w q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) / K.det = 1 ↔ ∑ v, w v = 1 := by rw [out_excluding w q r hK]

/-- **Nothing is lost of what shares exactly if its ways and its rounds inside add up to one.** -/
theorem law_sharing (w : V → F) (q r : κ → F) {K : Matrix κ κ F} (hK : K.det ≠ 0) (hw : ∑ v, w v ≠ 0) :
    ∑ v, (cell w q r K)⁻¹ (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) = 1 ↔ ∑ v, w v + back q r K = 1 := by
  rw [out_sharing w q r hK]
  by_cases h : 1 - back q r K = 0
  · rw [h, div_zero]
    exact ⟨fun k => absurd k zero_ne_one, fun k => absurd (by linear_combination k + h) hw⟩
  · rw [div_eq_one_iff_eq h]; exact ⟨fun k => by rw [k]; ring, fun k => by rw [← k]; ring⟩

end cell

/-! ## Light -/

/-- The inside for light: the fifteen waves of the network at 167, with the price `1/β` for each step. -/
def lightInside (β : ℝ) : Matrix (Fin 15) (Fin 15) ℝ := diagonal fun i => 1 - spec167 i / β

/-- **Light's law is the equation for `α`.** Its ways have the weight `1/β` each, `bare` of them in all; inside it takes any of the network's waves and walks, `1/β` for each step. Nothing is lost exactly if `β` is the
dressed strength. -/
theorem light_law {V : Type*} [Fintype V] [DecidableEq V] {bare β : ℝ} (hβ : 3 < β) (hb : 0 < bare) {w : V → ℝ} (hw : ∑ v, w v = bare / β) :
    ∑ v, (cell w (fun _ => 1 / β) (fun i => spec167 i / β) (lightInside β))⁻¹ (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) = 1 ↔ Dressed bare β := by
  have b0 : β ≠ 0 := by linarith
  have pos : ∀ i, β - spec167 i ≠ 0 := fun i => (RH.OneUnit.hop_pos hβ i).ne'
  have n : ∀ i, 1 - spec167 i / β ≠ 0 := fun i => by
    have : 1 - spec167 i / β = (β - spec167 i) / β := by field_simp
    rw [this]; exact div_ne_zero (pos i) b0
  have hK : (lightInside β).det ≠ 0 := by rw [lightInside, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => n i
  have inv : (lightInside β)⁻¹ = diagonal fun i => (1 - spec167 i / β)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [lightInside, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (n i)
  have bk : back (fun _ => 1 / β) (fun i => spec167 i / β) (lightInside β) = steps β / β := by
    rw [back, inv, steps, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ h => by rw [diagonal_apply_ne _ (Ne.symm h)]; ring) fun h => absurd (Finset.mem_univ _) h, diagonal_apply_eq]
    have := pos i; have := n i
    have e : (1 - spec167 i / β)⁻¹ = β / (β - spec167 i) := by rw [inv_eq_one_div, div_eq_div_iff (n i) (pos i)]; field_simp
    rw [e]; field_simp
  rw [law_sharing w _ _ hK (by rw [hw]; exact (div_pos hb (by linarith)).ne'), hw, bk, ← add_div, div_eq_one_iff_eq b0, Dressed]
  exact ⟨fun h => ⟨hβ, h.symm⟩, fun h => h.2.symm⟩

/-! ## Matter -/

/-- The roots of `E₈`, as ways. -/
abbrev RootWay := {v // v ∈ e8RootsDbl}

/-- **Matter's law gives each way `1/240`.** Its ways are the roots of `E₈`, treated alike. Whatever there is inside, and whatever the weights to go in and come back, nothing is lost exactly if each way has `1/240`. -/
theorem matter_law {κ : Type*} [Fintype κ] [DecidableEq κ] {w : (Fin 8 → ℤ) → ℝ} (h : Alike w) (q r : κ → ℝ) {K : Matrix κ κ ℝ} (hK : K.det ≠ 0) :
    ∑ v : RootWay, (cell (fun v : RootWay => w v.1) q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) / K.det = 1 ↔ ∀ v ∈ e8RootsDbl, w v = 1 / 240 := by
  rw [law_excluding _ q r hK, Finset.sum_coe_sort e8RootsDbl w]
  refine ⟨fun one v hv => chance_240 h one hv, fun k => ?_⟩
  rw [Finset.sum_congr rfl k, Finset.sum_const, e8RootsDbl_card, nsmul_eq_mul]; norm_num

/-- **`δ` is the same whatever way there is between the place and the sea.** -/
theorem matter_delta {L : Fin 15} (hL : spec167 L = 3) (q r : Matter L ⊕ Matter L → ℂ) (v : RootWay) :
    (cell (fun _ : RootWay => ((1 / 240 : ℝ) : ℂ)) q r (1 - ((1 / 240 : ℝ) : ℂ) • matterWalk L)).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) = ((deltaRule : ℚ) : ℂ) := by
  have c : (1 / 240 : ℝ) = ((1 / 240 : ℚ) : ℝ) := by norm_num
  rw [no_return, matterWalk_det, c, sea_det hL (by norm_num), deltaRule]
  push_cast; ring

end RH.CuspDressing

end

#print axioms RH.CuspDressing.no_return
#print axioms RH.CuspDressing.cell_det
#print axioms RH.CuspDressing.out_excluding
#print axioms RH.CuspDressing.out_sharing
#print axioms RH.CuspDressing.law_excluding
#print axioms RH.CuspDressing.law_sharing
#print axioms RH.CuspDressing.light_law
#print axioms RH.CuspDressing.matter_law
#print axioms RH.CuspDressing.matter_delta
