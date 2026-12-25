import Mathlib

/-!
# The quadratic character `(· / D)` of an odd squarefree `D`

`jacobiChar D` is the Jacobi symbol `(· / D)` as a Dirichlet character mod `D` with values in `ℂ`. It has `χ² = 1`
(`jacobiChar_sq`, so `χ⁻¹ = χ`, `jacobiChar_inv`), it is primitive when `D` is odd and squarefree (`jacobiChar_isPrimitive`:
if it factored through a proper divisor `c`, a prime `q ∣ D/c` and a non-residue mod `q` that is `1` mod `D/q` would have
`χ = 1` and `χ = −1`), so its Gauss sum is not zero (`gaussSum_jacobiChar_ne_zero`; for any primitive character, `gaussSum_ne_zero_of_isPrimitive`).

**Reciprocity for a discriminant** (`jacobiSym_disc`): for `d ≡ 1 mod 4` and an odd prime `p ∤ d`, `(d / p) = (p / |d|)`,
so `χ(p)` is the Legendre symbol of `d` at `p`.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

/-- The Jacobi symbol `(· / D)` as a Dirichlet character mod `D`, with values in `ℂ`. -/
noncomputable def jacobiChar (D : ℕ) (hD : 1 < D) : DirichletCharacter ℂ D where
  toFun a := (jacobiSym (a.val : ℤ) D : ℂ)
  map_one' := by
    have : (1 : ZMod D).val = 1 := by
      have : Fact (1 < D) := ⟨hD⟩
      exact ZMod.val_one D
    rw [this]; simp [jacobiSym.one_left]
  map_mul' a b := by
    have : jacobiSym ((a * b).val : ℤ) D = jacobiSym ((a.val : ℤ) * b.val) D := by
      apply jacobiSym.mod_left'
      rw [ZMod.val_mul]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
    simp only [this, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have : NeZero D := ⟨by omega⟩
    have h0 : jacobiSym (a.val : ℤ) D = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro h
      apply ha
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      rw [Int.gcd_natCast_natCast] at h
      exact h
    show ((jacobiSym (a.val : ℤ) D : ℤ) : ℂ) = 0
    rw [h0]; simp

theorem jacobiChar_apply (D : ℕ) (hD : 1 < D) (a : ZMod D) :
    jacobiChar D hD a = (jacobiSym (a.val : ℤ) D : ℂ) := rfl

theorem jacobiChar_natCast (D : ℕ) (hD : 1 < D) (n : ℕ) :
    jacobiChar D hD (n : ZMod D) = (jacobiSym (n : ℤ) D : ℂ) := by
  show ((jacobiSym ((n : ZMod D).val : ℤ) D : ℤ) : ℂ) = _
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_natCast]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem jacobiChar_intCast (D : ℕ) (hD : 1 < D) (n : ℤ) :
    jacobiChar D hD (n : ZMod D) = (jacobiSym n D : ℂ) := by
  have : NeZero D := ⟨by omega⟩
  rw [jacobiChar_apply]
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_intCast]; exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem jacobiChar_sq (D : ℕ) (hD : 1 < D) : jacobiChar D hD ^ 2 = 1 := by
  have : NeZero D := ⟨by omega⟩
  ext u
  rw [MulChar.pow_apply' _ two_ne_zero, MulChar.one_apply u.isUnit, jacobiChar_apply]
  have hc : ((u : ZMod D).val : ℤ).gcd D = 1 := by
    have hu := u.isUnit
    rw [← ZMod.natCast_zmod_val (u : ZMod D), ZMod.isUnit_iff_coprime] at hu
    rw [Int.gcd_natCast_natCast]; exact hu
  rw [← Int.cast_pow, jacobiSym.sq_one hc, Int.cast_one]

theorem jacobiChar_inv (D : ℕ) (hD : 1 < D) : (jacobiChar D hD)⁻¹ = jacobiChar D hD :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, jacobiChar_sq])

/-- **`(· / D)` is primitive** for `D` odd and squarefree. -/
theorem jacobiChar_isPrimitive {D : ℕ} (hD : 1 < D) (hodd : Odd D) (hsq : Squarefree D) :
    (jacobiChar D hD).IsPrimitive := by
  have : NeZero D := ⟨by omega⟩
  by_contra hne
  obtain ⟨h, χ₀, hχ⟩ := (jacobiChar D hD).factorsThrough_conductor
  obtain ⟨k, hk⟩ := id h
  have hk1 : k ≠ 1 := by rintro rfl; exact hne (by rw [DirichletCharacter.isPrimitive_def]; omega)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨l, hl⟩ := hqk
  have hDqm : D = q * ((jacobiChar D hD).conductor * l) := by conv_lhs => rw [hk]
                                                              rw [hl]; ring
  have hqm : ¬ q ∣ ((jacobiChar D hD).conductor * l) := by
    intro hdvd
    obtain ⟨j, hj⟩ := hdvd
    have := hsq q ⟨j, by conv_lhs => rw [hDqm, hj]
                         ring⟩
    exact hq.one_lt.ne' (Nat.isUnit_iff.1 this)
  have hcm : (jacobiChar D hD).conductor ∣ ((jacobiChar D hD).conductor * l) := dvd_mul_right _ l
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (by rw [hDqm]; exact even_two_mul _)
  have hcop : q.Coprime ((jacobiChar D hD).conductor * l) := (Nat.Prime.coprime_iff_not_dvd hq).2 hqm
  have hm0 : ((jacobiChar D hD).conductor * l) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hDqm; omega
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  set a := (Nat.chineseRemainder hcop r.val 1 : ℕ)
  have ha1 := (Nat.chineseRemainder hcop r.val 1).2.1
  have ha2 := (Nat.chineseRemainder hcop r.val 1).2.2
  have hJq : jacobiSym (a : ℤ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    have : ((a : ℤ) : ZMod q) = r := by
      push_cast
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ha1, ZMod.natCast_zmod_val]
    rw [this]; exact hr
  have hJm : jacobiSym (a : ℤ) ((jacobiChar D hD).conductor * l) = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by exact_mod_cast ha2), jacobiSym.one_left]
  have hJ : jacobiSym (a : ℤ) D = -1 := by
    have : NeZero q := ⟨hq.ne_zero⟩
    have : NeZero ((jacobiChar D hD).conductor * l) := ⟨hm0⟩
    rw [hDqm, jacobiSym.mul_right, hJq, hJm]; norm_num
  have hcopD : IsCoprime (a : ℤ) (D : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    have := jacobiSym.eq_zero_iff_not_coprime.2 hg
    rw [hJ] at this; norm_num at this
  have hχa : jacobiChar D hD ((a : ℤ) : ZMod D) = 1 := by
    rw [hχ, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcopD]
    have : ((a : ℤ) : ZMod (jacobiChar D hD).conductor) = 1 := by
      push_cast
      rw [show (1 : ZMod (jacobiChar D hD).conductor) = ((1 : ℕ) : ZMod _) by simp, ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.of_dvd hcm ha2
    rw [this, map_one]
  have : jacobiChar D hD ((a : ℤ) : ZMod D) = -1 := by
    rw [show ((a : ℤ) : ZMod D) = (a : ZMod D) by push_cast; rfl, jacobiChar_natCast, hJ]
    simp
  rw [hχa] at this
  norm_num at this

/-- **The Gauss sum of a primitive character is not zero**: otherwise every shifted sum vanishes, and summing against
`ψ(−k)` gives `D χ(1) = 0`. -/
theorem gaussSum_ne_zero_of_isPrimitive {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h0
  set ψ := (ZMod.stdAddChar : AddChar (ZMod D) ℂ)
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar D
  have key (k : ZMod D) : ∑ a : ZMod D, χ a * ψ (k * a) = 0 := by
    have := gaussSum_mulShift_of_isPrimitive ψ hχ k
    simp only [gaussSum, AddChar.mulShift_apply] at this
    rw [this]
    have : ∑ a : ZMod D, χ a * ψ a = 0 := h0
    rw [this, mul_zero]
  have hsum : ∑ k : ZMod D, ψ (-k) * ∑ a : ZMod D, χ a * ψ (k * a) = 0 := by
    simp [key]
  have hsum2 : ∑ k : ZMod D, ψ (-k) * ∑ a : ZMod D, χ a * ψ (k * a) =
      ∑ a : ZMod D, χ a * ∑ k : ZMod D, ψ (k * (a - 1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show k * (a - 1) = -k + k * a by ring, AddChar.map_add_eq_mul]
    ring
  rw [hsum2] at hsum
  simp_rw [AddChar.sum_mulShift _ hψ] at hsum
  rw [Finset.sum_eq_single 1 (fun b _ hb => by rw [if_neg (sub_ne_zero.2 hb), Nat.cast_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos (sub_self 1), map_one, one_mul, ZMod.card] at hsum
  exact NeZero.ne D (by exact_mod_cast hsum)

/-- The Gauss sum of `(· / D)` is not zero. -/
theorem gaussSum_jacobiChar_ne_zero {D : ℕ} [NeZero D] (hD : 1 < D) (hodd : Odd D) (hsq : Squarefree D) :
    gaussSum (jacobiChar D hD) ZMod.stdAddChar ≠ 0 :=
  gaussSum_ne_zero_of_isPrimitive (jacobiChar_isPrimitive hD hodd hsq)

/-- **Reciprocity for a discriminant `d ≡ 1 mod 4`**: `(d / p) = (p / |d|)` for odd `p`. -/
theorem jacobiSym_disc {d : ℤ} (hd : d % 4 = 1) {p : ℕ} (hp : Odd p) :
    jacobiSym d p = jacobiSym p d.natAbs := by
  rcases Int.natAbs_eq d with h | h
  · rw [h]
    have hD : d.natAbs % 4 = 1 := by omega
    exact_mod_cast jacobiSym.quadratic_reciprocity_one_mod_four hD hp
  · rw [h]
    have hD : d.natAbs % 4 = 3 := by omega
    have hDodd : Odd d.natAbs := Nat.odd_iff.2 (by omega)
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hp,
      jacobiSym.quadratic_reciprocity' hDodd hp, qrSign.neg_one_pow hp hDodd, ← mul_assoc]
    have hD2 : Odd (d.natAbs / 2) := Nat.odd_iff.2 (by omega)
    have hχ : (ZMod.χ₄ p : ℤ) = (-1) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.1 hp)
    have hpow : (-1 : ℤ) ^ (p / 2 * (d.natAbs / 2)) = (-1) ^ (p / 2) := by
      rw [pow_mul]
      rcases neg_one_pow_eq_or ℤ (p / 2) with h1 | h1 <;> rw [h1]
      · simp
      · exact hD2.neg_one_pow
    rw [hχ, hpow, ← pow_add, ← two_mul, pow_mul]
    simp [Int.natAbs_abs]

end RH.CongruentNumber
