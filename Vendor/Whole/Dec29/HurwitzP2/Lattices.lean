import Vendor.Whole.Dec29.HurwitzP2.Cosets

/-!
# The superlattices of index `p` on which a form is integral

Tom, 2026-12-29: "Prove TowerShape". For a form `g = (a, b, c)` of discriminant `−p²N`, `p` an odd prime, the number
`sCount p g` of the `p + 1` superlattices of index `p` of `ℤ²` on which `g` is integral (`IntAt`) is
**`1 + (−N/p)·[p ∣ g] + (p − (−N/p))·[p² ∣ g]`** (`sCount_eq`):

* `p ∤ g`: exactly one. If `p ∤ a` it is the line `j ≡ b/2a`; then `p² ∣ aj² − bj + c` holds by itself, since
  `4a(aj² − bj + c) = (2aj − b)² + p²N`. If `p ∣ a`, then `p ∣ b`, `p ∤ c`, and only `(p 0; 0 1)` works (`p² ∣ a`).
* `g = p g₁`, `p ∤ g₁`: the projective roots of `g₁` mod `p`, `1 + (disc g₁ / p) = 1 + (−N/p)` (`root_count`, from
  Mathlib's `quadraticChar_card_sqrts`).
* `p² ∣ g`: all `p + 1`.
-/

set_option autoImplicit false

open scoped MatrixGroups

namespace RH.HurwitzP2

variable (p : ℕ) [hp : Fact p.Prime]

/-- `k` divides every coefficient of `g`. -/
def DvdAll (k : ℤ) (g : ℤ × ℤ × ℤ) : Prop := k ∣ g.1 ∧ k ∣ g.2.1 ∧ k ∣ g.2.2

instance (k : ℤ) (g : ℤ × ℤ × ℤ) : Decidable (DvdAll k g) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The number of superlattices of index `p` on which `g` is integral. -/
def sCount (g : ℤ × ℤ × ℤ) : ℕ := (Finset.univ.filter fun o : Option (ZMod p) => IntAt p o g).card

theorem sCount_eq_sum (g : ℤ × ℤ × ℤ) :
    (sCount p g : ℤ) = (if IntAt p none g then 1 else 0) + ∑ i : ZMod p, (if IntAt p (some i) g then 1 else 0) := by
  rw [sCount, Finset.card_filter]
  push_cast
  rw [Fintype.sum_option]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  exact Ring.two_ne_zero hF

/-- **Projective roots of a binary quadratic form mod `p`**: `[A = 0] + #{x : Ax² − Bx + C = 0} = 1 + χ(B² − 4AC)`
for `(A, B, C) ≠ 0`. -/
theorem root_count (hp2 : p ≠ 2) (A B C : ZMod p) (h : ¬(A = 0 ∧ B = 0 ∧ C = 0)) :
    (if A = 0 then 1 else 0 : ℤ) + ∑ x : ZMod p, (if A * x ^ 2 - B * x + C = 0 then 1 else 0 : ℤ) =
      1 + quadraticChar (ZMod p) (B ^ 2 - 4 * A * C) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 := two_ne_zero_zmod p hp2
  rw [Finset.sum_boole]
  by_cases hA : A = 0
  · subst hA
    rw [if_pos rfl]
    by_cases hB : B = 0
    · subst hB
      have hC : C ≠ 0 := fun hC => h ⟨rfl, rfl, hC⟩
      have e : (Finset.univ.filter fun x : ZMod p => 0 * x ^ 2 - 0 * x + C = 0) = ∅ := by
        ext x; simp [hC]
      rw [e]
      simp
    · have e : (Finset.univ.filter fun x : ZMod p => 0 * x ^ 2 - B * x + C = 0) = {C / B} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zero_mul, zero_sub]
        constructor
        · intro hx; field_simp; linear_combination -hx
        · rintro rfl; field_simp; ring
      rw [e, show B ^ 2 - 4 * 0 * C = B ^ 2 by ring, quadraticChar_sq_one' hB]
      simp
  · rw [if_neg hA]
    have e : (Finset.univ.filter fun x : ZMod p => A * x ^ 2 - B * x + C = 0).card =
        (Finset.univ.filter fun y : ZMod p => y ^ 2 = B ^ 2 - 4 * A * C).card := by
      refine Finset.card_nbij' (fun x => 2 * A * x - B) (fun y => (y + B) / (2 * A)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        linear_combination 4 * A * hx
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
        have h4A : 4 * A ≠ 0 := by
          have : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) hA
        have h4 : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
        have key : A * ((y + B) / (2 * A)) ^ 2 - B * ((y + B) / (2 * A)) + C =
            (y ^ 2 - (B ^ 2 - 4 * A * C)) / (4 * A) := by
          field_simp; ring
        rw [key, hy, sub_self, zero_div]
      · intro x _
        simp only
        have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
        field_simp
        ring
      · intro y _
        simp only
        have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
        field_simp
        ring
    rw [zero_add, e]
    have hs := quadraticChar_card_sqrts hF (B ^ 2 - 4 * A * C)
    rw [Set.toFinset_ofPred] at hs
    rw [hs]
    ring

/-- `p ∤ 4`. -/
theorem not_dvd_four (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have h' : p ∣ 2 ^ 2 := by exact_mod_cast h
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h')
  exact hp2 this

theorem dvd_iff_cast (x : ℤ) : (p : ℤ) ∣ x ↔ (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).symm

/-- **The superlattice count.** -/
theorem sCount_eq (hp2 : p ≠ 2) (N : ℤ) (g : ℤ × ℤ × ℤ) (hg : disc g = -((p : ℤ) ^ 2 * N)) :
    (sCount p g : ℤ) = 1 + legendreSym p (-N) * (if DvdAll p g then 1 else 0) +
      ((p : ℤ) - legendreSym p (-N)) * (if DvdAll ((p : ℤ) ^ 2) g then 1 else 0) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp4 := not_dvd_four p hp2
  have hpp : ∀ x : ℤ, (p : ℤ) ^ 2 ∣ p * x ↔ (p : ℤ) ∣ x := fun x => by
    rw [pow_two]; exact mul_dvd_mul_iff_left hp0
  obtain ⟨a, b, c⟩ := g
  simp only [disc] at hg
  rw [sCount_eq_sum]
  by_cases hD : DvdAll p (a, b, c)
  · obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩, ⟨c₁, rfl⟩⟩ := hD
    have hg₁ : b₁ ^ 2 - 4 * a₁ * c₁ = -N := by
      have : (p : ℤ) ^ 2 * (b₁ ^ 2 - 4 * a₁ * c₁) = (p : ℤ) ^ 2 * (-N) := by linear_combination hg
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
    have hnone : IntAt p none (p * a₁, p * b₁, p * c₁) ↔ (a₁ : ZMod p) = 0 := by
      simp only [IntAt]
      rw [hpp, dvd_iff_cast]
      exact ⟨fun h => h.1, fun h => ⟨h, dvd_mul_right _ _⟩⟩
    have hsome : ∀ i : ZMod p, IntAt p (some i) (p * a₁, p * b₁, p * c₁) ↔
        (a₁ : ZMod p) * i ^ 2 - (b₁ : ZMod p) * i + (c₁ : ZMod p) = 0 := by
      intro i
      simp only [IntAt]
      have e1 : (p : ℤ) * b₁ - 2 * (p * a₁) * (i.val : ℤ) = p * (b₁ - 2 * a₁ * i.val) := by ring
      have e2 : (p : ℤ) * a₁ * (i.val : ℤ) ^ 2 - p * b₁ * (i.val : ℤ) + p * c₁ =
          p * (a₁ * (i.val : ℤ) ^ 2 - b₁ * i.val + c₁) := by ring
      rw [e1, e2, hpp]
      have e3 : (p : ℤ) ∣ a₁ * (i.val : ℤ) ^ 2 - b₁ * i.val + c₁ ↔
          (a₁ : ZMod p) * i ^ 2 - (b₁ : ZMod p) * i + (c₁ : ZMod p) = 0 := by
        rw [dvd_iff_cast]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [e3]
      exact ⟨fun h => h.2, fun h => ⟨dvd_mul_right _ _, h⟩⟩
    have hD2 : DvdAll ((p : ℤ) ^ 2) (p * a₁, p * b₁, p * c₁) ↔
        (a₁ : ZMod p) = 0 ∧ (b₁ : ZMod p) = 0 ∧ (c₁ : ZMod p) = 0 := by
      simp only [DvdAll]
      rw [hpp, hpp, hpp, dvd_iff_cast, dvd_iff_cast, dvd_iff_cast]
    have hD1 : DvdAll (p : ℤ) (p * a₁, p * b₁, p * c₁) :=
      ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
    rw [if_pos hD1]
    simp only [hnone, hsome]
    have hleg : legendreSym p (-N) = quadraticChar (ZMod p) ((b₁ : ZMod p) ^ 2 - 4 * (a₁ : ZMod p) * c₁) := by
      unfold legendreSym
      congr 1
      rw [← hg₁]
      push_cast
      ring
    by_cases h0 : (a₁ : ZMod p) = 0 ∧ (b₁ : ZMod p) = 0 ∧ (c₁ : ZMod p) = 0
    · rw [if_pos (hD2.2 h0), if_pos h0.1]
      obtain ⟨ha, hb, hc⟩ := h0
      simp only [ha, hb, hc, zero_mul, sub_zero, add_zero, if_true, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      ring
    · rw [if_neg (fun h => h0 (hD2.1 h)), root_count p hp2 _ _ _ h0, hleg]
      ring
  · have hD2 : ¬ DvdAll ((p : ℤ) ^ 2) (a, b, c) := fun h =>
      hD ⟨dvd_trans (dvd_pow_self _ two_ne_zero) h.1, dvd_trans (dvd_pow_self _ two_ne_zero) h.2.1,
        dvd_trans (dvd_pow_self _ two_ne_zero) h.2.2⟩
    rw [if_neg hD, if_neg hD2]
    simp only [mul_zero, add_zero]
    have hgZ : (b : ZMod p) ^ 2 - 4 * (a : ZMod p) * c = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) hg
      push_cast at this
      rw [this, ZMod.natCast_self]; ring
    by_cases ha : (a : ZMod p) = 0
    · -- `p ∣ a`, so `p ∣ b`, `p ∤ c`: only `(p 0; 0 1)`
      have hb : (b : ZMod p) = 0 := by
        rw [ha] at hgZ; simpa using hgZ
      have hc : (c : ZMod p) ≠ 0 := fun hc =>
        hD ⟨(dvd_iff_cast p a).2 ha, (dvd_iff_cast p b).2 hb, (dvd_iff_cast p c).2 hc⟩
      have hnone : IntAt p none (a, b, c) := by
        refine ⟨?_, (dvd_iff_cast p b).2 hb⟩
        obtain ⟨b', hb'⟩ := (dvd_iff_cast p b).2 hb
        have h4 : (p : ℤ) ^ 2 ∣ 4 * c * a := ⟨b' ^ 2 + N, by rw [hb'] at hg; linear_combination -hg⟩
        refine hpZ.pow_dvd_of_dvd_mul_left 2 ?_ h4
        intro h
        rcases hpZ.dvd_or_dvd h with h | h
        · exact hp4 h
        · exact hc ((dvd_iff_cast p c).1 h)
      have hsome : ∀ i : ZMod p, ¬ IntAt p (some i) (a, b, c) := by
        rintro i ⟨-, h⟩
        have h' := (dvd_iff_cast p _).1 (dvd_trans (dvd_pow_self _ two_ne_zero) h)
        push_cast at h'
        rw [ha, hb] at h'
        exact hc (by simpa using h')
      rw [if_pos hnone]
      simp [hsome]
    · -- `p ∤ a`: only the line `j ≡ b/2a`
      have h2 := two_ne_zero_zmod p hp2
      have hnone : ¬ IntAt p none (a, b, c) := fun h =>
        ha ((dvd_iff_cast p a).1 (dvd_trans (dvd_pow_self _ two_ne_zero) h.1))
      have hsome : ∀ i : ZMod p, IntAt p (some i) (a, b, c) ↔ (b : ZMod p) - 2 * (a : ZMod p) * i = 0 := by
        intro i
        simp only [IntAt]
        constructor
        · intro h
          have h' := (dvd_iff_cast p _).1 h.1
          push_cast at h'
          rwa [ZMod.natCast_zmod_val] at h'
        · intro h
          have h1 : (p : ℤ) ∣ b - 2 * a * (i.val : ℤ) := by
            rw [dvd_iff_cast]; push_cast; rw [ZMod.natCast_zmod_val]; exact h
          refine ⟨h1, ?_⟩
          obtain ⟨t, ht⟩ := h1
          have h4 : (p : ℤ) ^ 2 ∣ 4 * a * (a * (i.val : ℤ) ^ 2 - b * i.val + c) :=
            ⟨t ^ 2 + N, by linear_combination (b - 2 * a * (i.val : ℤ) + p * t) * ht - hg⟩
          refine hpZ.pow_dvd_of_dvd_mul_left 2 ?_ h4
          intro h
          rcases hpZ.dvd_or_dvd h with h | h
          · exact hp4 h
          · exact ha ((dvd_iff_cast p a).1 h)
      rw [if_neg hnone, zero_add]
      simp only [hsome]
      rw [Finset.sum_boole]
      have e : (Finset.univ.filter fun i : ZMod p => (b : ZMod p) - 2 * (a : ZMod p) * i = 0) =
          {(b : ZMod p) / (2 * a)} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha
        constructor
        · intro hi; field_simp; linear_combination -hi
        · rintro rfl; field_simp; ring
      rw [e]
      simp

end RH.HurwitzP2
