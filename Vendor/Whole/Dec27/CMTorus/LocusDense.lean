import Vendor.Whole.Dec27.CMTorus.HodgeLocus

/-!
# The Hodge locus is countable and dense

Tom, 2026-12-27: "prove as much as you can". The shapes where `NS(E_τ × E_τ)` has rank 4 (`hodge_locus`) form the
classical picture of a Hodge locus: a countable set, dense in `ℍ`.

* **`isCM_gaussian`**: every `a + it` with `a, t` rational and `t ≠ 0` has complex multiplication:
  `(qs)²σ² − 2pqs²σ + (p²s² + r²q²) = 0` for `a = p/q`, `t = r/s`.
* **`hodge_locus_dense`**: every shape `τ ∈ ℍ` is within any `ε > 0` of an imaginary quadratic shape.
* **`hodge_locus_countable`**: the imaginary quadratic numbers are countable (each is a root of one of countably many
  integer quadratics, each with finitely many roots).
* **`gowdy_locus_dense`**: on the Gowdy family, at every point the shape `Q + ie^{−P}` is a limit of shapes on the locus.

**Triviality check.** Density uses only the Gaussian rationals; countability is the countability of `ℤ³` and the
finiteness of roots. Both are classical; the content is that the rank-4 locus of `hodge_locus` has this shape.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open Complex

/-- **Every Gaussian rational off the real line has complex multiplication.** -/
theorem isCM_gaussian (a t : ℚ) : IsCM ((a : ℂ) + (t : ℂ) * Complex.I) := by
  refine ⟨(a.den : ℤ) ^ 2 * (t.den : ℤ) ^ 2, -2 * a.num * a.den * (t.den : ℤ) ^ 2,
    a.num ^ 2 * (t.den : ℤ) ^ 2 + t.num ^ 2 * (a.den : ℤ) ^ 2, ?_, ?_⟩
  · have h1 : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
    have h2 : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
    positivity
  · have ha : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have ht' : (t : ℂ) = (t.num : ℂ) / (t.den : ℂ) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hqa : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_nz
    have hqt : (t.den : ℂ) ≠ 0 := by exact_mod_cast t.den_nz
    rw [ha, ht']
    push_cast
    field_simp
    linear_combination ((t.num : ℂ) ^ 2 * (a.den : ℂ) ^ 2) * Complex.I_sq

/-- **The Hodge locus is dense in `ℍ`.** -/
theorem hodge_locus_dense {τ : ℂ} (hτ : 0 < τ.im) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℂ, 0 < σ.im ∧ IsImagQuad σ ∧ ‖σ - τ‖ < ε := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show τ.re - ε / 2 < τ.re + ε / 2 by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max (τ.im - ε / 2) (τ.im / 2) < τ.im + ε / 2 by
    rw [max_lt_iff]; constructor <;> linarith)
  have htpos : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_right _ _) ht1)
  refine ⟨(a : ℂ) + (t : ℂ) * Complex.I, by simpa using htpos, ?_, ?_⟩
  · have hz : ((a : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simpa using htpos.ne'
    exact (isCM_iff_imagQuad hz).1 (isCM_gaussian a t)
  · have hre : |((a : ℂ) + (t : ℂ) * Complex.I - τ).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.ratCast_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [abs_lt]; constructor <;> linarith
    have him : |((a : ℂ) + (t : ℂ) * Complex.I - τ).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ratCast_re, Complex.mul_im, Complex.ratCast_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      rw [abs_lt]; constructor <;> linarith [le_max_left (τ.im - ε / 2) (τ.im / 2)]
    calc ‖(a : ℂ) + (t : ℂ) * Complex.I - τ‖
        ≤ |((a : ℂ) + (t : ℂ) * Complex.I - τ).re| + |((a : ℂ) + (t : ℂ) * Complex.I - τ).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by linarith

/-- **The Hodge locus is countable.** -/
theorem hodge_locus_countable : {τ : ℂ | IsImagQuad τ}.Countable := by
  have hsub : {τ : ℂ | IsImagQuad τ} ⊆ ⋃ abc : {p : ℤ × ℤ × ℤ // p.1 ≠ 0},
      {z : ℂ | (abc.1.1 : ℂ) * z ^ 2 + abc.1.2.1 * z + abc.1.2.2 = 0} := by
    rintro τ ⟨a, b, c, ha, -, h⟩
    exact Set.mem_iUnion.2 ⟨⟨(a, b, c), ha⟩, h⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun abc => ?_)
  apply Set.Finite.countable
  set p : Polynomial ℂ := Polynomial.C (abc.1.1 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (abc.1.2.1 : ℂ) * Polynomial.X +
    Polynomial.C (abc.1.2.2 : ℂ) with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial ℂ => q.coeff 2) h0
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at this
    norm_num at this
    exact abc.2 this
  refine (p.finite_setOfPred_isRoot hp0).subset fun z hz => ?_
  show p.IsRoot z
  simp [hp, Polynomial.IsRoot]
  exact hz

open RH.GravityLaw RH.GravityLaw.Root in
/-- **On the Gowdy family the locus is dense**: at every point the torus's shape `Q + ie^{−P}` is within any `ε > 0` of a
shape where `NS(E × E)` has rank 4. -/
theorem gowdy_locus_dense (P Q : Coord 2 → ℝ) (r : Coord 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℂ, 0 < σ.im ∧ nsRank σ = 4 ∧ ‖σ - (gowdyPt P Q r : ℂ)‖ < ε := by
  obtain ⟨σ, hσ, hq, hd⟩ := hodge_locus_dense (UpperHalfPlane.im_pos (gowdyPt P Q r)) hε
  exact ⟨σ, hσ, (nsRank_eq_four_iff hσ.ne').2 hq, hd⟩

end RH.CMTorus.HodgeLocus
