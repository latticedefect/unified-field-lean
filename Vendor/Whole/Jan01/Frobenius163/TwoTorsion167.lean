import Vendor.Whole.Jan01.Frobenius163.Frob167Deuring

/-!
# The Frobenius at 167 fixes the 2-torsion: `φ + 3` kills `Ē[2]`

Tom, 2027-01-02: "Identify the lift", "Prove the 2-torsion piece".

On the curve at 167, `y² = x³ + 87x + 54` (`model167`, join 971), the cubic splits over `𝔽₁₆₇`:
`x³ + 87x + 54 = (x − 85)(x − 102)(x − 147)` (**`cubic_splits`**, in every field of characteristic 167). A point of order
dividing 2 has `y = 0` and `x` a root, so its coordinates are numbers of `𝔽₁₆₇`, and the Frobenius `φ` fixes it
(**`frobenius_fixes_two_torsion`**). Then `(φ + 3)P = 4P = 0` (**`frobenius_add_three_kills`**).

**What it gives.** `φ + 3 = 2 · (1 + √−163)/2` in `ℤ[√−163]`, with `φ = −2 + √−163` (join 971). So `φ + 3` kills `Ē[2]`: the step
needed for `(φ + 3)/2 = (1 + √−163)/2` to be an endomorphism, which would make `End(Ē)` the whole ring of integers of
`ℚ(√−163)` and not only `ℤ[√−163]`. That is the property of the reduction of the curve 26569.a1 (complex multiplication by
the ring of integers).

**What it is not.** The division by 2: an isogeny that kills `E[2]` factors through multiplication by 2, which neither Mathlib
nor the tree has. Nor the form the tree's Deuring lattice gives this class, nor `j((1 + √−163)/2) = −640320³`; with those the
Deuring lift of join 971 is the curve 26569.a1.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Frobenius163

open WeierstrassCurve RH.DeuringQ RH.DeuringCount

/-- The points of the curve at 167 over `𝔽̄₁₆₇`. -/
abbrev Pt167 := ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Point

theorem char167 : (167 : kbar 167) = 0 := by exact_mod_cast CharP.cast_eq_zero (kbar 167) 167

/-- **The cubic splits over `𝔽₁₆₇`**, in every field of characteristic 167: `x³ + 87x + 54 = (x − 85)(x − 102)(x − 147)`. -/
theorem cubic_splits {K : Type*} [CommRing K] (h : (167 : K) = 0) (x : K) :
    x ^ 3 + 87 * x + 54 = (x - 85) * (x - 102) * (x - 147) := by
  linear_combination (2 * x ^ 2 - 216 * x + 7632) * h

/-- The equation of the curve at 167 over `𝔽̄₁₆₇`. -/
theorem equation_kbar (x y : kbar 167) :
    ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 87 * x + 54 := by
  rw [Affine.equation_iff]
  simp [curveF, model167, RH.TowerCancellation.shortW, WeierstrassCurve.baseChange, map_ofNat]

/-- A point of order dividing 2 is `0` or `(x, 0)` with `x` one of `85, 102, 147`. -/
theorem two_torsion_points {x y : kbar 167} (h : ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Nonsingular x y)
    (hP : 2 • (Affine.Point.some x y h : Pt167) = 0) : y = 0 ∧ (x = 85 ∨ x = 102 ∨ x = 147) := by
  have hneg : (Affine.Point.some x y h : Pt167) = -Affine.Point.some x y h := by
    rw [two_nsmul] at hP; exact eq_neg_of_add_eq_zero_left hP
  rw [Affine.Point.neg_some] at hneg
  simp only [Affine.Point.some.injEq, true_and] at hneg
  have hy : y = 0 := by
    have h2 := two_ne_zero_kbar 167 (by norm_num)
    simp [Affine.negY, curveF, model167, RH.TowerCancellation.shortW, WeierstrassCurve.baseChange] at hneg
    have : (2 : kbar 167) * y = 0 := by linear_combination hneg
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨hy, ?_⟩
  have he := (equation_kbar x y).1 h.1
  rw [hy, cubic_splits char167] at he
  have he' : (x - 85) * (x - 102) * (x - 147) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 he' with h12 | h3
  · rcases mul_eq_zero.1 h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
  · exact Or.inr (Or.inr (sub_eq_zero.1 h3))

/-- The numbers of `𝔽₁₆₇` are fixed by `x ↦ x¹⁶⁷` in `𝔽̄₁₆₇`. -/
theorem pow_card_fixed (a : ZMod 167) :
    (algebraMap (ZMod 167) (kbar 167) a) ^ 167 = algebraMap (ZMod 167) (kbar 167) a := by
  rw [← map_pow, ZMod.pow_card]

/-- The coordinates of a point of order dividing 2 are numbers of `𝔽₁₆₇`. -/
theorem two_torsion_rational {x y : kbar 167}
    (h : ((curveF (ZMod 167) model167).baseChange (kbar 167)).toAffine.Nonsingular x y)
    (hP : 2 • (Affine.Point.some x y h : Pt167) = 0) :
    y = 0 ∧ ∃ a : ZMod 167, x = algebraMap (ZMod 167) (kbar 167) a := by
  obtain ⟨hy, hx⟩ := two_torsion_points h hP
  refine ⟨hy, ?_⟩
  rcases hx with hx | hx | hx
  · exact ⟨85, by rw [hx, map_ofNat]⟩
  · exact ⟨102, by rw [hx, map_ofNat]⟩
  · exact ⟨147, by rw [hx, map_ofNat]⟩

/-- **The Frobenius fixes every point of order dividing 2.** -/
theorem frobenius_fixes_two_torsion (P : Pt167) (hP : 2 • P = 0) : frobAt 0 P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [frobAt, frobShiftF]; rfl
  · obtain ⟨rfl, a, rfl⟩ := two_torsion_rational h hP
    simp only [frobAt, frobShiftF, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, zero_smul,
      add_zero, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨AlgHom.commutes _ a, map_zero _⟩

/-- **`φ + 3` kills `Ē[2]`**: `(φ + 3)P = 4P = 0` for every point of order dividing 2. -/
theorem frobenius_add_three_kills (P : Pt167) (hP : 2 • P = 0) : frobAt 3 P = 0 := by
  have h0 : Affine.Point.map (FiniteField.frobeniusAlgHom (ZMod 167) (kbar 167)) P = P := by
    simpa [frobAt, frobShiftF] using frobenius_fixes_two_torsion P hP
  simp only [frobAt, frobShiftF, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, h0]
  have e : P + (3 : ℤ) • P = (2 : ℕ) • ((2 : ℕ) • P) := by abel
  rw [e, hP, nsmul_zero]

end RH.Frobenius163

#print axioms RH.Frobenius163.cubic_splits
#print axioms RH.Frobenius163.two_torsion_points
#print axioms RH.Frobenius163.frobenius_fixes_two_torsion
#print axioms RH.Frobenius163.frobenius_add_three_kills
