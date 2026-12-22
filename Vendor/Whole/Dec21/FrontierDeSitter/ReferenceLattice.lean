import Vendor.Whole.Dec21.FrontierDeSitter.WindingTail
import Vendor.Whole.Dec21.FrontierDeSitter.ReferencePotential

/-!
# The winding sum over a sixteenth of the lattice

The squared winding length is even in `u`, `v`, `z` and under the joint reversal of `(t, s)`. So the sum over `(ℤ + ½)⁵` is
sixteen times the sum over `ℕ × ℕ × ℕ × ℕ × ℤ`, with `t = s − k` (`windSum_eq`); there the squared length is
`RH.ReferenceWell.redSq` with the shift `−(s + ½)/6 − d w (s + ½)/f`.

Why it is here: it puts the paper's winding sum on the index set of the finite sums and of the tail bound.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-- `n` or `−n − 1`. -/
def sg (b : Bool) (n : ℕ) : ℤ := if b then n else -n - 1

/-- The size of an integer: `n` or `−n − 1`. -/
def sz (n : ℤ) : ℕ := if 0 ≤ n then n.toNat else (-n - 1).toNat

theorem sg_sign (b : Bool) (n : ℕ) : decide (0 ≤ sg b n) = b := by
  cases b <;> simp [sg] <;> omega

theorem sz_sg (b : Bool) (n : ℕ) : sz (sg b n) = n := by
  cases b <;> simp only [sg, sz, Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega

theorem sg_sz (n : ℤ) : sg (decide (0 ≤ n)) (sz n) = n := by
  by_cases h : 0 ≤ n <;> simp only [sg, sz, h, decide_true, decide_false, Bool.false_eq_true, if_true, if_false] <;> omega

theorem sg_sq (b : Bool) (n : ℕ) (c : ℝ) : (c * ((sg b n : ℤ) + 1 / 2)) ^ 2 = (c * ((n : ℝ) + 1 / 2)) ^ 2 := by
  cases b <;> simp only [sg, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> ring

/-- The lattice as sixteen copies of the reduced windings. -/
def fold : (Bool × Bool × Bool × Bool) × (ℕ × ℕ × ℕ × ℕ × ℤ) ≃ ℤ × ℤ × ℤ × ℤ × ℤ where
  toFun p := (sg p.1.1 p.2.1, sg p.1.2.1 p.2.2.1,
    if p.1.2.2.2 then (p.2.2.2.2.1 : ℤ) - p.2.2.2.2.2 else -((p.2.2.2.2.1 : ℤ) - p.2.2.2.2.2) - 1,
    sg p.1.2.2.2 p.2.2.2.2.1, sg p.1.2.2.1 p.2.2.2.1)
  invFun j := ((decide (0 ≤ j.1), decide (0 ≤ j.2.1), decide (0 ≤ j.2.2.2.2), decide (0 ≤ j.2.2.2.1)),
    (sz j.1, sz j.2.1, sz j.2.2.2.2, sz j.2.2.2.1, if 0 ≤ j.2.2.2.1 then j.2.2.2.1 - j.2.2.1 else j.2.2.1 - j.2.2.2.1))
  left_inv := by
    rintro ⟨⟨a, b, c, d⟩, u, v, z, s, k⟩
    simp only [sg_sign, sz_sg]
    cases d
    · have : ¬ (0 ≤ sg false s) := by simp only [sg, Bool.false_eq_true, if_false]; omega
      simp only [this, if_false, Bool.false_eq_true, sg]
      congr 6
      omega
    · have : 0 ≤ sg true s := by simp only [sg, if_true]; omega
      simp only [this, if_true, sg]
      congr 6
      omega
  right_inv := by
    rintro ⟨a, b, t, s, z⟩
    simp only [sg_sz]
    by_cases h : 0 ≤ s
    · have : (sz s : ℤ) = s := by simp only [sz, h, if_true]; omega
      simp only [h, decide_true, if_true, this]
      congr 3
      omega
    · have : (sz s : ℤ) = -s - 1 := by simp only [sz, h, if_false]; omega
      simp only [h, decide_false, if_false, Bool.false_eq_true, this]
      congr 3
      omega

/-- The shift of the fifth component. -/
noncomputable def shift (f w d : ℝ) (s : ℕ) : ℝ := -((s : ℝ) + 1 / 2) / 6 - d * w * ((s : ℝ) + 1 / 2) / f

theorem windSq_fold {f : ℝ} (hf : f ≠ 0) (u v w z d : ℝ) (b : Bool × Bool × Bool × Bool) (j : ℕ × ℕ × ℕ × ℕ × ℤ) :
    windSq u v f w z d (fold (b, j)) = redSq u v z w f (shift f w d) j := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨n1, n2, n3, s, k⟩ := j
  have hT : (f * (((if b4 then (s : ℤ) - k else -((s : ℤ) - k) - 1 : ℤ) : ℝ) + 1 / 2 - 5 / 6 * ((sg b4 s : ℤ) + 1 / 2)) +
      d * w * ((sg b4 s : ℤ) + 1 / 2)) ^ 2 = (f * ((k : ℝ) + shift f w d s)) ^ 2 := by
    cases b4 <;> simp only [sg, shift, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> field_simp <;> ring
  show (u * ((sg b1 n1 : ℤ) + 1 / 2)) ^ 2 + (v * ((sg b2 n2 : ℤ) + 1 / 2)) ^ 2 + (f * (((if b4 then (s : ℤ) - k else
      -((s : ℤ) - k) - 1 : ℤ) : ℝ) + 1 / 2 - 5 / 6 * ((sg b4 s : ℤ) + 1 / 2)) + d * w * ((sg b4 s : ℤ) + 1 / 2)) ^ 2 +
      (w * ((sg b4 s : ℤ) + 1 / 2)) ^ 2 + (z * ((sg b3 n3 : ℤ) + 1 / 2)) ^ 2 = _
  rw [hT, sg_sq, sg_sq, sg_sq, sg_sq]
  unfold redSq
  ring

/-- **The winding sum is sixteen times the reduced one.** -/
theorem windSum_eq {u v f w z d : ℝ} (hf : f ≠ 0)
    (hs : Summable fun j => ((√(redSq u v z w f (shift f w d) j)) ^ 11)⁻¹) :
    windSum u v f w z d = 16 * ∑' j, ((√(redSq u v z w f (shift f w d) j)) ^ 11)⁻¹ := by
  set g : ℕ × ℕ × ℕ × ℕ × ℤ → ℝ := fun j => ((√(redSq u v z w f (shift f w d) j)) ^ 11)⁻¹ with hg
  have h0 : ∀ p : (Bool × Bool × Bool × Bool) × (ℕ × ℕ × ℕ × ℕ × ℤ),
      ((√(windSq u v f w z d (fold p))) ^ 11)⁻¹ = g p.2 := by
    rintro ⟨b, j⟩
    rw [windSq_fold hf]
  have hsum : Summable fun p : (Bool × Bool × Bool × Bool) × (ℕ × ℕ × ℕ × ℕ × ℤ) => g p.2 := by
    rw [summable_prod_of_nonneg fun p => by simp only [hg, Pi.zero_apply]; positivity]
    exact ⟨fun _ => hs, (hasSum_fintype _).summable⟩
  unfold windSum
  rw [← fold.tsum_eq]
  simp only [h0]
  rw [hsum.tsum_prod, tsum_fintype]
  simp only [Finset.sum_const, nsmul_eq_mul]
  norm_num [Fintype.card_prod]

end RH.ReferenceWell
