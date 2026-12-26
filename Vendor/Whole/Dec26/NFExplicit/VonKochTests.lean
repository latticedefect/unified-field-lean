import Vendor.Whole.Dec26.NFExplicit.RieszVonKoch
import Vendor.Whole.Dec25.InputJoins.DedekindFERat
import Vendor.Whole.Dec12.VonKoch.VonKoch
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Von Koch for every number field, tested on three fields (2026-12-26)

Tom: "lets test it". `psiBoundK_all` (`RieszVonKoch.lean`) on three fields:
* **`ℚ`**: with `Λ_ℚ = Λ` (`RH.InputJoins.DedekindFE.vonMangoldtK_rat`) it is von Koch's `RH.VonKoch.PsiBound`
  (`psiBound_of_numberFields`), and von Koch's converse (`RH.VonKoch.riemannHypothesis_of_psiBound`) turns it back into
  Mathlib's `RiemannHypothesis` (`riemannHypothesis_of_numberFields`): the theorem has the full strength of RH at `ℚ`.
* **`ℚ(i)`**: with `Λ_{ℚ(i)} = Λ + Λ χ₄` (`vonMangoldtK_gaussian`), von Koch over `ℚ(i)` minus von Koch over `ℚ` is the
  prime race mod 4, `|Σ_{n ≤ x} Λ(n) χ₄(n)| ≤ C √x log² x` (`prime_race_four`): GRH strength for `L(s, χ₄)`.
* **`ℚ(∛2)`**, `AdjoinRoot (X³ − 2)`: not Galois (`not_isGalois_cbrt2`: if it were normal, `X³ − 2` would split and the
  ratio of two roots would be a cube root of unity, of degree `2`, which does not divide `3`), so `psiBoundK_galois` does
  not reach it; `psiBoundK_all` does (`psiBoundK_cbrt2`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NFExplicit

open NumberField Polynomial RH.NFIdeals RH.NFVonKoch
open scoped ArithmeticFunction.vonMangoldt

/-! ### `ℚ` -/

theorem Icc_one_eq_Ioc_zero (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- `ψ_ℚ` is Chebyshev's `ψ`. -/
theorem psiK_rat (x : ℝ) : psiK ℚ x = Chebyshev.psi x := by
  simp only [psiK, Chebyshev.psi, ← Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact RH.InputJoins.DedekindFE.vonMangoldtK_rat (by have := (Finset.mem_Icc.mp hn).1; omega)

/-- **At `K = ℚ`: von Koch's bound** `|ψ(x) − x| ≤ C √x log² x`. -/
theorem psiBound_of_numberFields : RH.VonKoch.PsiBound := by
  obtain ⟨C, X₀, h⟩ := psiBoundK_all ℚ
  exact ⟨C, X₀, fun x hx => by rw [← psiK_rat]; exact h x hx⟩

/-- **The test at `ℚ`: the number-field theorem gives RH back**, through von Koch's converse. -/
theorem riemannHypothesis_of_numberFields : RiemannHypothesis :=
  RH.VonKoch.riemannHypothesis_of_psiBound psiBound_of_numberFields

/-! ### `ℚ(i)` -/

/-- `ψ_{ℚ(i)}(x) = ψ(x) + Σ_{n ≤ x} Λ(n) χ₄(n)`. -/
theorem psiK_gaussian (x : ℝ) : psiK (CyclotomicField 4 ℚ) x =
    Chebyshev.psi x + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * RH.Plans.DedekindGaussian.chi4 n := by
  rw [← psiK_rat]
  simp only [psiK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [RH.InputJoins.DedekindFE.vonMangoldtK_gaussian hn0, RH.InputJoins.DedekindFE.vonMangoldtK_rat hn0]

/-- **The prime race mod 4**: `|Σ_{n ≤ x} Λ(n) χ₄(n)| ≤ C √x log² x`, von Koch over `ℚ(i)` minus von Koch over `ℚ`. -/
theorem prime_race_four : ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * RH.Plans.DedekindGaussian.chi4 n| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C₁, X₁, h₁⟩ := psiBoundK_all (CyclotomicField 4 ℚ)
  obtain ⟨C₂, X₂, h₂⟩ := psiBoundK_all ℚ
  refine ⟨C₁ + C₂, max X₁ X₂, fun x hx => ?_⟩
  have a := h₁ x (le_of_max_le_left hx)
  have b := h₂ x (le_of_max_le_right hx)
  rw [psiK_gaussian] at a
  rw [psiK_rat] at b
  set S := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * RH.Plans.DedekindGaussian.chi4 n
  calc |S| = |(Chebyshev.psi x + S - x) - (Chebyshev.psi x - x)| := by ring_nf
    _ ≤ |Chebyshev.psi x + S - x| + |Chebyshev.psi x - x| := abs_sub _ _
    _ ≤ C₁ * Real.sqrt x * Real.log x ^ 2 + C₂ * Real.sqrt x * Real.log x ^ 2 := add_le_add a b
    _ = (C₁ + C₂) * Real.sqrt x * Real.log x ^ 2 := by ring

/-! ### `ℚ(∛2)`, not Galois -/

/-- `X³ − 2`. -/
abbrev cubeTwo : ℚ[X] := X ^ 3 - C 2

theorem not_cube_two (b : ℚ) : b ^ 3 ≠ 2 := by
  intro h
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  have := congrArg (padicValRat 2) h
  rw [padicValRat.pow, h2] at this
  push_cast at this
  omega

theorem irreducible_cubeTwo : Irreducible cubeTwo :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_three not_cube_two

instance : Fact (Irreducible cubeTwo) := ⟨irreducible_cubeTwo⟩

theorem finrank_cbrt2 : Module.finrank ℚ (AdjoinRoot cubeTwo) = 3 := by
  have hf : cubeTwo ≠ 0 := irreducible_cubeTwo.ne_zero
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim hf, natDegree_X_pow_sub_C]

/-- **`ℚ(∛2)` is not Galois.** If it were normal, `X³ − 2` would split, `(X − α)(X² + αX + α²)` with `α = ∛2`; a root
`β` of the quadratic gives `ω = β/α` with `ω² + ω + 1 = 0`, whose minimal polynomial has degree `2`, and `2 ∤ 3`. -/
theorem not_isGalois_cbrt2 : ¬ IsGalois ℚ (AdjoinRoot cubeTwo) := by
  intro hG
  set α := AdjoinRoot.root cubeTwo with hα
  have hf : cubeTwo ≠ 0 := irreducible_cubeTwo.ne_zero
  -- `ℚ`-algebra structures on `AdjoinRoot` agree only propositionally; ring homs `ℚ →+* L` are unique
  have hof : algebraMap ℚ (AdjoinRoot cubeTwo) = AdjoinRoot.of cubeTwo := Subsingleton.elim _ _
  have haev : aeval α cubeTwo = 0 := by
    rw [aeval_def, hof]
    exact AdjoinRoot.eval₂_root cubeTwo
  have hmin : minpoly ℚ α = cubeTwo :=
    (minpoly.eq_of_irreducible_of_monic irreducible_cubeTwo haev (monic_X_pow_sub_C 2 (by norm_num))).symm
  have hα3 : α ^ 3 = 2 := by
    have h0 : AdjoinRoot.mk cubeTwo (X ^ 3 - C 2) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat] at h0
    rw [hα]
    linear_combination h0
  have hα0 : α ≠ 0 := by
    rintro h; rw [h] at hα3; norm_num at hα3
  have hsplit := Normal.splits hG.to_normal α
  rw [hmin] at hsplit
  set q : (AdjoinRoot cubeTwo)[X] := C 1 * X ^ 2 + C α * X + C (α ^ 2) with hq
  have h2 : (algebraMap ℚ (AdjoinRoot cubeTwo)) 2 = α ^ 3 := by rw [hα3, map_ofNat]
  have hfac : cubeTwo.map (algebraMap ℚ (AdjoinRoot cubeTwo)) = q * (X - C α) := by
    rw [hq]
    simp only [cubeTwo, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, h2, C_pow, C_1]
    ring
  have hqs : Splits q := hsplit.of_dvd (Polynomial.map_ne_zero hf) ⟨X - C α, hfac⟩
  have hqdeg : q.degree ≠ 0 := by rw [hq, degree_quadratic one_ne_zero]; norm_num
  obtain ⟨β, hβ⟩ := hqs.exists_eval_eq_zero hqdeg
  have hβeq : β ^ 2 + α * β + α ^ 2 = 0 := by
    simpa [hq] using hβ
  set ω := β / α with hω
  have hω3 : ω ^ 2 + ω + 1 = 0 := by
    rw [hω]
    field_simp
    linear_combination hβeq
  -- the minimal polynomial of `ω` has degree `2`
  have hint : IsIntegral ℚ ω := .of_finite ℚ ω
  have hdvd := minpoly.degree_dvd hint
  rw [finrank_cbrt2] at hdvd
  set p : ℚ[X] := C 1 * X ^ 2 + C 1 * X + C 1 with hp
  have hpdeg : p.natDegree = 2 := by rw [hp, natDegree_quadratic one_ne_zero]
  have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hpdeg; norm_num at hpdeg
  have hpω : aeval ω p = 0 := by
    simp only [hp, map_add, aeval_X_pow, aeval_X, map_one, one_mul]
    exact hω3
  have hle : (minpoly ℚ ω).natDegree ≤ 2 := hpdeg ▸ natDegree_le_of_dvd (minpoly.dvd ℚ ω hpω) hp0
  have hne1 : (minpoly ℚ ω).natDegree ≠ 1 := by
    intro h1
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp h1
    have hr2 : r ^ 2 + r + 1 = 0 := by
      apply (algebraMap ℚ (AdjoinRoot cubeTwo)).injective
      simp only [map_add, map_pow, map_one, map_zero, hr]
      exact hω3
    nlinarith [sq_nonneg (r + 1 / 2)]
  have hpos := minpoly.natDegree_pos hint
  have hd2 : (minpoly ℚ ω).natDegree = 2 := by omega
  rw [hd2] at hdvd
  norm_num at hdvd

/-- **The test off the Galois case: von Koch over `ℚ(∛2)`**, a field `psiBoundK_galois` does not reach. -/
theorem psiBoundK_cbrt2 : PsiBoundK (AdjoinRoot cubeTwo) ∧ ¬ IsGalois ℚ (AdjoinRoot cubeTwo) :=
  ⟨psiBoundK_all _, not_isGalois_cbrt2⟩

/-- The same in the `lcm` form: `log N(lcm of the ideals of ℤ[∛2] of norm ≤ x) = x + O(√x log² x)`. -/
theorem lcmBoundK_cbrt2 : LcmBoundK (AdjoinRoot cubeTwo) := lcmBoundK_all _

end RH.NFExplicit

end
