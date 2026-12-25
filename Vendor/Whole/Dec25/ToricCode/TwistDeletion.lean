import Vendor.Whole.Dec25.ToricCode.SeamWord
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.SignFlip

/-!
# The twist deficit is carried by the sets of faces on which the seam cannot be undone

`wilsonPartitionFunction 2 L β` is the partition function of the 4D `SU(2)` Wilson lattice on `(ℤ/L)⁴` and
`RH.CentreFlux.seamZ 2 L negOne β` the same with the faces of one seam multiplied by `-1`. For `β ≥ 0`:

* **`twist_deficit_le`**: if every set of faces on which no link signs undo the seam (`Undoes`) contains a member of the
  family `𝒲`, then `Z - Z_seam ≤ Z * ∑ A ∈ 𝒲, (1 - e^{-2β}) ^ |A|`.

* **`word_deficit_le`**: the same for any word `w` on the faces in place of the seam, with `wordZ w β` for the partition
  function with the faces of `w` multiplied by `-1` (`wordZ_zero`: no face; `wordZ_seamWord`: the seam) and `UndoesW w`
  for `Undoes`. The bound for the seam is the case `w = seamWord L`.

* **`wordZ_eq_of_sub_eq`**: `wordZ w β` depends only on the class of `w` modulo the words that link signs make.
  **`wordZ_planeSeam`**: so the seam of a pair of directions may stand at any place; `seamZ_eq_wordZ_planeSeam` is this
  for the twisted seam. On ym_gap's lattice the first is `YangMills.twistedPartition_add_coboundary`.

How it goes. The weight of a face lies between `e^{-β}` and `e^{β}`, so it is `e^{-β}` plus a remainder that is
nonnegative and at most `1 - e^{-2β}` times the weight (`exp_neg_le_plaqWeight`, `plaqWeight_sub_le`). Multiplying out
gives a sum over the sets `S` of faces that carry the remainder (`openTerm`, `prod_eq_sum_openTerm`), with and without
the word. If link signs undo the word on `S`, the two terms of `S` have the same integral
(`integral_openTerm_of_undoesW`). If none do, the word's term is nonnegative and is dropped, and the other is counted
under a member of `𝒲` inside `S`; the terms of the sets that contain `A` add up to at most `(1 - e^{-2β}) ^ |A|` of the
whole (`sum_superset_prod_le`, `sum_superset_openTerm_le`).

On which theorems of the tree: `RH.CubeGlue.wilson_weight` and `RH.CentreFlux.seam_weight` (the weights face by face);
`YMCentre.Twist.ElectricRP.flipConfig`, `plaquetteHolonomy_flipConfig` and `integral_flipConfig` (link signs multiply a
face by the sum of its four signs and preserve the Haar measure); `YMCentre.Toy2D.abs_halfReTr_le`. The deletion step has
the shape of `RH.TransferOperator.LocalWeight.sum_term_le`, for one copy of the links instead of two.

Why it is here: it is the weight half of an area law for the twist. Every term is nonnegative, so no expansion with signs
is needed, and what is left is to choose `𝒲` and count its members by size.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue YMCentre.Toy2D YMCentre.Twist.ElectricRP

/-! ## Deletion -/

/-- **Deletion.** If `0 ≤ r p ≤ q (r p + c)` for every `p`, then in the expansion of `∏ p, (r p + c)` over the sets `S`
that carry `r`, the sets that contain `A` add up to at most `q ^ |A|` of the whole product. -/
theorem sum_superset_prod_le {P : Type*} [Fintype P] [DecidableEq P] {r : P → ℝ} {c q : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ p, 0 ≤ r p) (h1 : ∀ p, r p ≤ q * (r p + c)) (A : Finset P) :
    ∑ S ∈ (Finset.univ : Finset P).powerset, (if A ⊆ S then (∏ p ∈ S, r p) * c ^ (Finset.univ \ S).card else 0) ≤
      q ^ A.card * ∏ p, (r p + c) := by
  have e1 : ∑ S ∈ (Finset.univ : Finset P).powerset,
      (if A ⊆ S then (∏ p ∈ S, r p) * c ^ (Finset.univ \ S).card else 0) =
      ∏ p, (r p + if p ∈ A then 0 else c) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hA : A ⊆ S
    · rw [if_pos hA, ← Finset.prod_const]
      congr 1
      exact Finset.prod_congr rfl fun p hp => (if_neg fun h => (Finset.mem_sdiff.1 hp).2 (hA h)).symm
    · obtain ⟨p, hpA, hpS⟩ := Finset.not_subset.1 hA
      have h : ∏ p ∈ Finset.univ \ S, (if p ∈ A then 0 else c) = 0 :=
        Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hpS⟩) (if_pos hpA)
      rw [if_neg hA, h, mul_zero]
  have e2 : q ^ A.card * ∏ p, (r p + c) = ∏ p, ((if p ∈ A then q else 1) * (r p + c)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [e1, e2]
  refine Finset.prod_le_prod (fun p _ => ?_) fun p _ => ?_
  · split_ifs
    · simpa using h0 p
    · exact add_nonneg (h0 p) hc
  · split_ifs
    · simpa using h1 p
    · simp

/-! ## One face -/

/-- The weight of a face is at least `e^{-β}`. -/
theorem exp_neg_le_plaqWeight {β : ℝ} (hβ : 0 ≤ β) (g : SUN 2) : Real.exp (-β) ≤ plaqWeight β g := by
  have h := (abs_le.1 (abs_halfReTr_le g)).1
  exact Real.exp_le_exp.2 (by nlinarith)

/-- What the weight of a face has above `e^{-β}` is at most `1 - e^{-2β}` of the weight. -/
theorem plaqWeight_sub_le {β : ℝ} (hβ : 0 ≤ β) (g : SUN 2) :
    plaqWeight β g - Real.exp (-β) ≤ (1 - Real.exp (-(2 * β))) * plaqWeight β g := by
  have h := (abs_le.1 (abs_halfReTr_le g)).2
  have h2 : Real.exp (-(2 * β)) * plaqWeight β g ≤ Real.exp (-β) := by
    rw [plaqWeight, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  linarith

/-! ## The two partition functions as products over the faces -/

variable {L : ℕ} [NeZero L]

/-- The seam's group element on a face is the centre sign of the seam word. -/
theorem seamSig_eq_cs (p : Face L) :
    RH.CentreFlux.seamSig RH.OneBox.negOne p.1 p.2.1.1 p.2.1.2 = cs (seamWord L p) := by
  unfold RH.CentreFlux.seamSig seamWord
  split_ifs
  · rw [cs_one, RH.CentreFlux.negOne_eq]
  · rw [cs_zero]

/-- The partition function as the integral of the product of the face weights. -/
theorem wilsonZ_eq_prod (β : ℝ) :
    wilsonPartitionFunction 2 L β =
      Real.exp (-β) ^ Fintype.card (Face L) * ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
  rw [wilsonPartitionFunction, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U => wilson_weight β U)

/-- The partition function with the seam as the integral of the product of the face weights. -/
theorem seamZ_eq_prod (β : ℝ) :
    RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β = Real.exp (-β) ^ Fintype.card (Face L) *
      ∫ U, ∏ p, plaqWeight β (cs (seamWord L p) * hol U p) ∂latticeHaar 2 L := by
  rw [RH.CentreFlux.seamZ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [RH.CentreFlux.seam_weight, seamSig_eq_cs]

/-- With no face multiplied, `wordZ` is the partition function. -/
theorem wordZ_zero (β : ℝ) : wordZ (0 : Face L → ZMod 2) β = wilsonPartitionFunction 2 L β := by
  rw [wilsonZ_eq_prod]
  simp only [wordZ, Pi.zero_apply, cs_zero, one_mul]

/-- With the faces of the seam multiplied, `wordZ` is the partition function with a twisted seam. -/
theorem wordZ_seamWord (β : ℝ) : wordZ (seamWord L) β = RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β :=
  (seamZ_eq_prod β).symm

theorem wordZ_nonneg {β : ℝ} (w : Face L → ZMod 2) : 0 ≤ wordZ w β :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (plaqWeight_pos β _).le)

/-! ## Link signs -/

/-- The coboundary of link signs on a face is their sum over the links the face meets. -/
theorem cobd_eq_sum_meets (z : Link L → ZMod 2) (p : Face L) :
    cobd (fun x μ => z (x, μ)) p.1 p.2.1.1 p.2.1.2 = ∑ l, (meets p l : ZMod 2) * z l := by
  simp only [cobd, meets, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Link signs multiply the holonomy of a face by the sign of their sum over its links. -/
theorem hol_flipConfig (z : Link L → ZMod 2) (U : LatticeConfig 2 L) (p : Face L) :
    hol (flipConfig (fun x μ => z (x, μ)) U) p = cs (∑ l, (meets p l : ZMod 2) * z l) * hol U p := by
  rw [← cobd_eq_sum_meets]
  exact plaquetteHolonomy_flipConfig _ U _ _ _

/-! ## The expansion over sets of faces -/

/-- The term of the set `S` in the expansion of the face weights with the signs `s` on the faces: the faces of `S` carry
the weight above `e^{-β}`, the others carry `e^{-β}`. -/
def openTerm (β : ℝ) (s : Face L → ZMod 2) (S : Finset (Face L)) (U : LatticeConfig 2 L) : ℝ :=
  (∏ p ∈ S, (plaqWeight β (cs (s p) * hol U p) - Real.exp (-β))) * Real.exp (-β) ^ (Finset.univ \ S).card

theorem continuous_openTerm (β : ℝ) (s : Face L → ZMod 2) (S : Finset (Face L)) : Continuous (openTerm β s S) :=
  (continuous_finsetProd _ fun p _ => ((continuous_plaqWeight β).comp
    (continuous_const.mul (continuous_face p))).sub continuous_const).mul continuous_const

theorem openTerm_nonneg {β : ℝ} (hβ : 0 ≤ β) (s : Face L → ZMod 2) (S : Finset (Face L)) (U : LatticeConfig 2 L) :
    0 ≤ openTerm β s S U :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (exp_neg_le_plaqWeight hβ _)) (by positivity)

theorem prod_eq_sum_openTerm (β : ℝ) (s : Face L → ZMod 2) (U : LatticeConfig 2 L) :
    ∏ p, plaqWeight β (cs (s p) * hol U p) = ∑ S ∈ Finset.univ.powerset, openTerm β s S U := by
  unfold openTerm
  simp only [← Finset.prod_const]
  rw [← Finset.prod_add]
  exact Finset.prod_congr rfl fun p _ => (sub_add_cancel _ _).symm

theorem integral_prod_eq_sum (β : ℝ) (s : Face L → ZMod 2) :
    ∫ U, ∏ p, plaqWeight β (cs (s p) * hol U p) ∂latticeHaar 2 L =
      ∑ S ∈ Finset.univ.powerset, ∫ U, openTerm β s S U ∂latticeHaar 2 L := by
  simp only [prod_eq_sum_openTerm]
  exact integral_finsetSum _ fun S _ => integrable_of_continuous_of_compact _ (continuous_openTerm β s S)

/-- **Where link signs undo a word, the word does not change the term.** -/
theorem integral_openTerm_of_undoesW (β : ℝ) {w : Face L → ZMod 2} {z : Link L → ZMod 2} {S : Finset (Face L)}
    (h : UndoesW w z S) : ∫ U, openTerm β w S U ∂latticeHaar 2 L = ∫ U, openTerm β 0 S U ∂latticeHaar 2 L := by
  rw [← integral_flipConfig L (fun x μ => z (x, μ)) (openTerm β 0 S) (continuous_openTerm β 0 S)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [openTerm]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hol_flipConfig, h p hp, Pi.zero_apply, cs_zero, one_mul]

/-- Where link signs undo the seam, the seam does not change the term. -/
theorem integral_openTerm_of_undoes (β : ℝ) {z : Link L → ZMod 2} {S : Finset (Face L)} (h : Undoes z S) :
    ∫ U, openTerm β (seamWord L) S U ∂latticeHaar 2 L = ∫ U, openTerm β 0 S U ∂latticeHaar 2 L :=
  integral_openTerm_of_undoesW β h

/-- The terms of the sets that contain `A` add up to at most `(1 - e^{-2β}) ^ |A|` of the whole integral. -/
theorem sum_superset_openTerm_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Face L)) :
    ∑ S ∈ Finset.univ.powerset, (if A ⊆ S then ∫ U, openTerm β 0 S U ∂latticeHaar 2 L else 0) ≤
      (1 - Real.exp (-(2 * β))) ^ A.card * ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
  have hi : ∀ S : Finset (Face L), Integrable (fun U => if A ⊆ S then openTerm β 0 S U else 0) (latticeHaar 2 L) :=
    fun S => by
      split_ifs
      · exact integrable_of_continuous_of_compact _ (continuous_openTerm β 0 S)
      · exact integrable_zero _ _ _
  have e : ∀ S : Finset (Face L), (if A ⊆ S then ∫ U, openTerm β 0 S U ∂latticeHaar 2 L else 0) =
      ∫ U, (if A ⊆ S then openTerm β 0 S U else 0) ∂latticeHaar 2 L := fun S => by
    split_ifs <;> simp
  simp only [e]
  rw [← integral_finsetSum _ fun S _ => hi S, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun S _ => hi S)
    (integrable_of_continuous_of_compact _ (continuous_const.mul (continuous_finsetProd _ fun p _ =>
      (continuous_plaqWeight β).comp (continuous_face p)))) fun U => ?_
  have h := sum_superset_prod_le (r := fun p : Face L => plaqWeight β (hol U p) - Real.exp (-β))
    (q := 1 - Real.exp (-(2 * β))) (Real.exp_pos (-β)).le (fun p => sub_nonneg.2 (exp_neg_le_plaqWeight hβ _))
    (fun p => by rw [sub_add_cancel]; exact plaqWeight_sub_le hβ _) A
  simpa only [openTerm, Pi.zero_apply, cs_zero, one_mul, sub_add_cancel] using h

/-! ## The bound -/

/-- **The deficit of a word is carried by the sets of faces on which the word cannot be undone.** If every such set
contains a member of `𝒲`, the partition function exceeds the one with the faces of `w` multiplied by `-1` by at most
`∑ A ∈ 𝒲, (1 - e^{-2β}) ^ |A|` of itself. -/
theorem word_deficit_le (w : Face L → ZMod 2) {β : ℝ} (hβ : 0 ≤ β) (𝒲 : Finset (Finset (Face L)))
    (h𝒲 : ∀ S : Finset (Face L), (¬∃ z : Link L → ZMod 2, UndoesW w z S) → ∃ A ∈ 𝒲, A ⊆ S) :
    wilsonPartitionFunction 2 L β - wordZ w β
      ≤ wilsonPartitionFunction 2 L β * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card := by
  have h0 : ∀ (s : Face L → ZMod 2) (S : Finset (Face L)), 0 ≤ ∫ U, openTerm β s S U ∂latticeHaar 2 L := fun s S =>
    integral_nonneg fun U => openTerm_nonneg hβ s S U
  have key : ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L -
      ∫ U, ∏ p, plaqWeight β (cs (w p) * hol U p) ∂latticeHaar 2 L ≤
      (∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L) * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card := by
    have e0 := integral_prod_eq_sum (L := L) β 0
    simp only [Pi.zero_apply, cs_zero, one_mul] at e0
    calc _ = ∑ S ∈ Finset.univ.powerset, (∫ U, openTerm β 0 S U ∂latticeHaar 2 L -
          ∫ U, openTerm β w S U ∂latticeHaar 2 L) := by
          rw [e0, integral_prod_eq_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ S ∈ Finset.univ.powerset, ∑ A ∈ 𝒲, (if A ⊆ S then ∫ U, openTerm β 0 S U ∂latticeHaar 2 L else 0) := by
          refine Finset.sum_le_sum fun S _ => ?_
          have hn : ∀ A ∈ 𝒲, 0 ≤ (if A ⊆ S then ∫ U, openTerm β 0 S U ∂latticeHaar 2 L else 0) := fun A _ => by
            split_ifs
            · exact h0 0 S
            · exact le_rfl
          by_cases hz : ∃ z : Link L → ZMod 2, UndoesW w z S
          · obtain ⟨z, hz⟩ := hz
            rw [integral_openTerm_of_undoesW β hz, sub_self]
            exact Finset.sum_nonneg hn
          · obtain ⟨A, hA, hAS⟩ := h𝒲 S hz
            refine (sub_le_self _ (h0 _ S)).trans ?_
            exact (if_pos hAS).symm.le.trans (Finset.single_le_sum hn hA)
      _ ≤ ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card * ∫ U, ∏ p, plaqWeight β (hol U p) ∂latticeHaar 2 L := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun A _ => sum_superset_openTerm_le hβ A
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  rw [wilsonZ_eq_prod, wordZ, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **The twist deficit is carried by the sets of faces on which the seam cannot be undone.** If every such set contains
a member of `𝒲`, the partition function exceeds the one with the seam by at most `∑ A ∈ 𝒲, (1 - e^{-2β}) ^ |A|` of
itself. -/
theorem twist_deficit_le {β : ℝ} (hβ : 0 ≤ β) (𝒲 : Finset (Finset (Face L)))
    (h𝒲 : ∀ S : Finset (Face L), (¬∃ z : Link L → ZMod 2, Undoes z S) → ∃ A ∈ 𝒲, A ⊆ S) :
    wilsonPartitionFunction 2 L β - RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β
      ≤ wilsonPartitionFunction 2 L β * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card := by
  rw [← wordZ_seamWord]
  exact word_deficit_le (seamWord L) hβ 𝒲 h𝒲

/-! ## Moving a seam -/

/-- **The partition function of a word depends only on its class modulo link signs.** If the signs `z` on the links add
up to `w - w'` on every face, the words `w` and `w'` have the same partition function. -/
theorem wordZ_eq_of_sub_eq (β : ℝ) {w w' : Face L → ZMod 2} {z : Link L → ZMod 2}
    (h : ∀ p, ∑ l, (meets p l : ZMod 2) * z l = w p - w' p) : wordZ w β = wordZ w' β := by
  have hc : Continuous fun U : LatticeConfig 2 L => ∏ p, plaqWeight β (cs (w' p) * hol U p) :=
    continuous_finsetProd _ fun p _ => (continuous_plaqWeight β).comp (continuous_const.mul (continuous_face p))
  unfold wordZ
  congr 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun U => ?_)) (integral_flipConfig L (fun x μ => z (x, μ)) _ hc)
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hol_flipConfig, h p, ← mul_assoc, ← cs_add, add_sub_cancel]

omit [NeZero L] in
/-- Signs on the links in the second direction of `q` at one place move the seam one step in the first direction. -/
theorem cobd_step_fst (q : Pair) (a b : ZMod L) (p : Face L) :
    cobd (fun x i => if i = q.1.2 ∧ x q.1.1 = a + 1 ∧ x q.1.2 = b then 1 else 0) p.1 p.2.1.1 p.2.1.2 =
      planeSeam q a b p - planeSeam q (a + 1) b p := by
  obtain ⟨⟨μ, ν⟩, hq⟩ := q
  obtain ⟨x, ⟨⟨m, n⟩, h⟩⟩ := p
  have hq' : μ < ν := hq
  have h' : m < n := h
  simp only [cobd, planeSeam, Subtype.mk.injEq, Prod.mk.injEq, shift_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  by_cases hn : n = ν
  · subst hn
    by_cases hm : m = μ
    · subst hm
      simp [h'.ne, h'.ne']
    · simp [h'.ne, h'.ne', hm, Ne.symm hm, CharTwo.add_self_eq_zero]
  · by_cases hm : m = ν
    · subst hm
      simp [h'.ne, h'.ne', hq'.ne, hq'.ne', (hq'.trans h').ne, CharTwo.add_self_eq_zero]
    · simp [hn, hm]

omit [NeZero L] in
/-- Signs on the links in the first direction of `q` at one place move the seam one step in the second direction. -/
theorem cobd_step_snd (q : Pair) (a b : ZMod L) (p : Face L) :
    cobd (fun x i => if i = q.1.1 ∧ x q.1.1 = a ∧ x q.1.2 = b + 1 then 1 else 0) p.1 p.2.1.1 p.2.1.2 =
      planeSeam q a b p - planeSeam q a (b + 1) p := by
  obtain ⟨⟨μ, ν⟩, hq⟩ := q
  obtain ⟨x, ⟨⟨m, n⟩, h⟩⟩ := p
  have hq' : μ < ν := hq
  have h' : m < n := h
  simp only [cobd, planeSeam, Subtype.mk.injEq, Prod.mk.injEq, shift_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  by_cases hm : m = μ
  · subst hm
    by_cases hn : n = ν
    · subst hn
      simp [h'.ne, h'.ne', add_comm]
    · simp [h'.ne, h'.ne', hn, Ne.symm hn, CharTwo.add_self_eq_zero]
  · by_cases hn : n = μ
    · subst hn
      simp [h'.ne, h'.ne', hq'.ne, hq'.ne', (h'.trans hq').ne', CharTwo.add_self_eq_zero]
    · simp [hn, hm]

/-- A function on `ℤ/L` that does not change under `+ 1` is constant. -/
theorem zmod_eq_of_step {α : Type*} {f : ZMod L → α} (h : ∀ a, f a = f (a + 1)) (a a' : ZMod L) : f a = f a' := by
  have hn : ∀ n : ℕ, f a = f (a + (n : ZMod L)) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih => rw [ih, h, Nat.cast_succ, add_assoc]
  have h1 := hn (a' - a).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

/-- **The seam of a pair of directions may stand at any place**: its partition function is the same. -/
theorem wordZ_planeSeam (q : Pair) (β : ℝ) (a b a' b' : ZMod L) :
    wordZ (planeSeam q a b) β = wordZ (planeSeam q a' b') β := by
  have h1 : ∀ a b : ZMod L, wordZ (planeSeam q a b) β = wordZ (planeSeam q (a + 1) b) β := fun a b =>
    wordZ_eq_of_sub_eq β
      (z := fun l => if l.2 = q.1.2 ∧ l.1 q.1.1 = a + 1 ∧ l.1 q.1.2 = b then 1 else 0)
      fun p => by rw [← cobd_eq_sum_meets]; exact cobd_step_fst q a b p
  have h2 : ∀ a b : ZMod L, wordZ (planeSeam q a b) β = wordZ (planeSeam q a (b + 1)) β := fun a b =>
    wordZ_eq_of_sub_eq β
      (z := fun l => if l.2 = q.1.1 ∧ l.1 q.1.1 = a ∧ l.1 q.1.2 = b + 1 then 1 else 0)
      fun p => by rw [← cobd_eq_sum_meets]; exact cobd_step_snd q a b p
  exact (zmod_eq_of_step (f := fun a => wordZ (planeSeam q a b) β) (fun a => h1 a b) a a').trans
    (zmod_eq_of_step (f := fun b => wordZ (planeSeam q a' b) β) (fun b => h2 a' b) b b')

/-- The partition function with a twisted seam, with the seam at any place of the directions `0, 1`. -/
theorem seamZ_eq_wordZ_planeSeam (β : ℝ) (a b : ZMod L) :
    RH.CentreFlux.seamZ 2 L RH.OneBox.negOne β = wordZ (planeSeam (⟨(0, 1), by decide⟩ : Pair) a b) β := by
  rw [← wordZ_seamWord, seamWord_eq_planeSeam]
  exact wordZ_planeSeam _ β _ _ a b

end RH.ToricCode
