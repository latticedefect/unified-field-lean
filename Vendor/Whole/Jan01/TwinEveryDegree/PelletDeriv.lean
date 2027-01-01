import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.NormChar

/-!
# Prop. 2 (c): Pellet's formula with the derivative

Lichtman, p. 5: "`D = Af′ − A′f = A²r′ + Aa′ − A′a`. If `D = 0`, coprimality forces `f ∣ f′`, hence `f′ = 0` and `μ(f) = 0`.
Otherwise write `D = λ Π P^e` … `μ(f) = ε Π_{P^e ∥ D, P ∤ A} η_P(s + c_P)^e` … Pellet's formula `μ(f) = (−1)^m η_q(disc f)`.
For monic `f`, `disc f = (−1)^{m(m−1)/2} Res(f, D)/Res(f, A)`."

With `N_f(x) = N_{F[X]/(f)/F}(x mod f) = Res(f, x)` (`AdjoinRoot.norm_mk_eq_resultant`): `disc f = ± N_f(f′)`,
`N_f(A) N_f(f′) = N_f(Af′) = N_f(D + fA′) = N_f(D)`, `N_f(D) = ± Res(D, f) = ± λ^m Π_{P ∈ nf(D)} Res(P, f)`, and
`χ_q(Res(P, f)) = η_P(f)` (`quadChar_eq_resultant`).

* **`eq_C_mul_prod_nf`**: `D = lc(D) · Π_{P ∈ nf(D)} P`.
* **`resultant_multiset_prod`**: `Res(Π Pᵢ, g) = Π Res(Pᵢ, g)` for monic `Pᵢ`.
* **`pellet_deriv`**: for `f` monic of degree `m ≥ 1`, `A` monic prime to `f`, `A f′ = D + f A′`, `D ≠ 0`:
  `μ(f) = (−1)^m χ(c₀) Π_{P ∈ nf(D)} η_P(f)`, `c₀ = (−1)^{m(m−1)/2} (−1)^{m deg D} lc(D)^m Res(f, A)`.
* **`pellet_deriv_zero`**: `A f′ = f A′` forces `μ(f) = 0`.
* **`pellet_fib`**: on a fibre `f_s = g + A s^p` (`deg As^p < deg g`), with `A c_P^p ≡ g (mod P)` at `P ∤ A`:
  `μ(f_s) = ε Π_{P ∈ nf(D), P ∤ A} η_P(s + c_P)` with `|ε| ≤ 1` independent of `s`, `D = A g′ − g A′`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem monic_of_mem_nf {D P : F[X]} (hP : P ∈ normalizedFactors D) : P.Monic := by
  have hirr := irreducible_of_normalized_factor P hP
  have hnorm := normalize_normalized_factor P hP
  rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero

theorem monic_multiset_prod' (s : Multiset F[X]) (hs : ∀ P ∈ s, P.Monic) : s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [monic_one]
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul (ih fun P hP => hs P (Multiset.mem_cons_of_mem hP))

/-- `D = lc(D) · Π_{P ∈ nf(D)} P`. -/
theorem eq_C_mul_prod_nf {D : F[X]} (hD : D ≠ 0) :
    D = C D.leadingCoeff * (normalizedFactors D).prod := by
  obtain ⟨u, hu⟩ := prod_normalizedFactors hD
  have hmon : (normalizedFactors D).prod.Monic :=
    monic_multiset_prod' _ fun P hP => monic_of_mem_nf hP
  obtain ⟨c, -, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hcu] at hu
  have hlc : D.leadingCoeff = c := by
    rw [← hu, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff_C]
  rw [hlc]
  conv_lhs => rw [← hu]
  rw [mul_comm]

theorem resultant_multiset_prod (s : Multiset F[X]) (hs : ∀ P ∈ s, P.Monic) (g : F[X]) (n : ℕ)
    (hn : g.natDegree ≤ n) :
    s.prod.resultant g s.prod.natDegree n = (s.map (fun P => P.resultant g P.natDegree n)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero, natDegree_one]
    rw [← C_1, resultant_C_zero_left, one_pow]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ P ∈ s, P.Monic := fun P hP => hs P (Multiset.mem_cons_of_mem hP)
    have hprod : s.prod.Monic := monic_multiset_prod' _ hs'
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ha.natDegree_mul hprod,
      resultant_mul_left a s.prod g n hn, ih hs']

/-- **Pellet's formula with the derivative.** -/
theorem pellet_deriv (hF : ringChar F ≠ 2) {f A D : F[X]} (hf : f.Monic) (hm : 1 ≤ f.natDegree)
    (hfA : IsCoprime f A) (hDf : A * derivative f = D + f * derivative A) (hD : D ≠ 0) :
    (polyMoebius f : ℝ) = ((-1 : ℝ) ^ f.natDegree * (quadraticChar F
        ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * (-1) ^ (f.natDegree * D.natDegree) *
          D.leadingCoeff ^ f.natDegree * f.resultant A f.natDegree A.natDegree) : ℝ)) *
      ((normalizedFactors D).map (fun P => quadChar P f)).prod := by
  classical
  have hN : ∀ x : F[X], Algebra.norm F (AdjoinRoot.mk f x) = f.resultant x f.natDegree x.natDegree :=
    fun x => AdjoinRoot.norm_mk_eq_resultant hf x
  have hf0 : 0 < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast hm
  have h1 := resultant_deriv hf0
  rw [hf.leadingCoeff, mul_one, hf.resultant_congr_right le_rfl (natDegree_derivative_le f), ← hN] at h1
  obtain ⟨k, hk⟩ : ∃ k, k = f.natDegree * (f.natDegree - 1) / 2 := ⟨_, rfl⟩
  rw [← hk] at h1 ⊢
  have hsq : ((-1 : F) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hdisc : f.discr = (-1) ^ k * Algebra.norm F (AdjoinRoot.mk f (derivative f)) := by
    rw [h1, ← mul_assoc, hsq, one_mul]
  have h2 : Algebra.norm F (AdjoinRoot.mk f A) * Algebra.norm F (AdjoinRoot.mk f (derivative f)) =
      Algebra.norm F (AdjoinRoot.mk f D) := by
    rw [← map_mul, ← map_mul, hDf, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hNA : Algebra.norm F (AdjoinRoot.mk f A) ≠ 0 := by
    have hu : IsUnit (AdjoinRoot.mk f A) := by
      obtain ⟨u, v, huv⟩ := hfA
      refine isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk f v, ?_⟩
      have := congrArg (AdjoinRoot.mk f) huv
      rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at this
      rw [mul_comm]; exact this
    exact (hu.map (Algebra.norm F)).ne_zero
  have hmonP : ∀ P ∈ normalizedFactors D, P.Monic := fun P hP => monic_of_mem_nf hP
  have h34 : Algebra.norm F (AdjoinRoot.mk f D) = (-1) ^ (f.natDegree * D.natDegree) *
      (D.leadingCoeff ^ f.natDegree *
        ((normalizedFactors D).map fun P => P.resultant f P.natDegree f.natDegree).prod) := by
    rw [hN, resultant_comm]
    congr 1
    have hfac := eq_C_mul_prod_nf hD
    conv_lhs => rw [hfac]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.2 hD), resultant_C_mul_left,
      resultant_multiset_prod _ hmonP f f.natDegree le_rfl]
  have hχ : quadraticChar F (Algebra.norm F (AdjoinRoot.mk f (derivative f))) =
      quadraticChar F (Algebra.norm F (AdjoinRoot.mk f D)) *
        quadraticChar F (Algebra.norm F (AdjoinRoot.mk f A)) := by
    rw [← h2, map_mul]
    have := quadraticChar_sq_one hNA
    linear_combination (-(quadraticChar F (Algebra.norm F (AdjoinRoot.mk f (derivative f))))) * this
  have hZ : quadraticChar F f.discr = quadraticChar F ((-1) ^ k * (-1) ^ (f.natDegree * D.natDegree) *
      D.leadingCoeff ^ f.natDegree * f.resultant A f.natDegree A.natDegree) *
      ((normalizedFactors D).map fun P => quadraticChar F (P.resultant f P.natDegree f.natDegree)).prod := by
    rw [hdisc, map_mul, hχ, h34, ← hN A]
    simp only [map_mul, map_pow, map_multiset_prod, Multiset.map_map, Function.comp_def]
    ring
  have h5 : ((normalizedFactors D).map fun P => quadChar P f) =
      (normalizedFactors D).map fun P => ((quadraticChar F (P.resultant f P.natDegree f.natDegree) : ℤ) : ℝ) :=
    Multiset.map_congr rfl fun P hP =>
      quadChar_eq_resultant hF (hmonP P hP) (irreducible_of_normalized_factor P hP) f
  rw [RH.TwinPrime.pellet hF hf, h5, hZ]
  push_cast
  rw [Multiset.map_map]
  simp only [Function.comp_def]
  ring

/-- **`D = 0` kills the fibre**: `A f′ = f A′` with `(f, A) = 1` forces `f′ = 0`, so `μ(f) = 0`. -/
theorem pellet_deriv_zero {f A : F[X]} (hf : f.Monic) (hm : 1 ≤ f.natDegree) (hfA : IsCoprime f A)
    (hDf : A * derivative f = f * derivative A) : polyMoebius f = 0 := by
  have h1 : f ∣ derivative f := hfA.dvd_of_dvd_mul_left ⟨derivative A, hDf⟩
  have h2 : derivative f = 0 := by
    by_contra hne
    have h3 := Polynomial.natDegree_le_of_dvd h1 hne
    have h4 := natDegree_derivative_lt (p := f) (by omega)
    omega
  apply RH.TwinPrime.polyMoebius_of_not_squarefree
  intro hsq
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  rw [Polynomial.Separable, h2] at hsep
  have hu := isCoprime_zero_right.1 hsep
  have := natDegree_eq_zero_of_isUnit hu
  omega

theorem abs_quadChar_prod_le (s : Multiset F[X]) (φ : F[X] → F[X]) :
    |(s.map (fun P => quadChar P (φ P))).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    exact mul_le_one₀ abs_quadChar_le (abs_nonneg _) ih

open Classical in
/-- **Pellet on a fibre**: `μ(g + A s^p) = ε Π_{P ∈ nf(D), P ∤ A} η_P(s + c_P)`, `|ε| ≤ 1`, `ε` independent of `s`. -/
theorem pellet_fib (hF : ringChar F ≠ 2) {g A : F[X]} (hg : g.Monic) (hm : 1 ≤ g.natDegree) (hA : A.Monic)
    (hgA : IsCoprime g A) (c : F[X] → F[X])
    (hc : ∀ P ∈ normalizedFactors (A * derivative g - g * derivative A), ¬ P ∣ A →
      P ∣ A * c P ^ ringChar F - g) :
    ∃ ε : ℝ, |ε| ≤ 1 ∧ ∀ s : F[X], (A * s ^ ringChar F).degree < g.degree →
      (polyMoebius (g + A * s ^ ringChar F) : ℝ) = ε *
        (((normalizedFactors (A * derivative g - g * derivative A)).filter (fun P => ¬ P ∣ A)).map
          (fun P => quadChar P (s + c P))).prod := by
  classical
  set D := A * derivative g - g * derivative A with hDdef
  -- the fibre's points
  have hfs : ∀ s : F[X], (A * s ^ ringChar F).degree < g.degree →
      (g + A * s ^ ringChar F).Monic ∧ (g + A * s ^ ringChar F).natDegree = g.natDegree := fun s hs =>
    ⟨hg.add_of_left hs, natDegree_add_eq_left_of_degree_lt hs⟩
  have hder : ∀ s : F[X], derivative (g + A * s ^ ringChar F) = derivative g + derivative A * s ^ ringChar F := by
    intro s
    rw [derivative_add, derivative_mul, derivative_pow, ringChar.Nat.cast_ringChar, C_0, zero_mul, zero_mul,
      mul_zero, add_zero]
  have hDs : ∀ s : F[X], A * derivative (g + A * s ^ ringChar F) = D + (g + A * s ^ ringChar F) * derivative A := by
    intro s; rw [hder, hDdef]; ring
  have hcop : ∀ s : F[X], IsCoprime (g + A * s ^ ringChar F) A := fun s => by
    have : IsCoprime (g + s ^ ringChar F * A) A := IsCoprime.add_mul_right_left hgA _
    rwa [mul_comm (s ^ ringChar F)] at this
  by_cases hD : D = 0
  · refine ⟨0, by simp, fun s hs => ?_⟩
    have := pellet_deriv_zero (hfs s hs).1 (by rw [(hfs s hs).2]; exact hm) (hcop s)
      (by rw [hDs s, hD, zero_add])
    rw [this]; simp
  -- `Res(f_s, A)` does not depend on `s`
  have hres : ∀ s : F[X], (A * s ^ ringChar F).degree < g.degree →
      (g + A * s ^ ringChar F).resultant A g.natDegree A.natDegree = g.resultant A g.natDegree A.natDegree := by
    intro s hs
    rw [resultant_comm, resultant_comm g]
    congr 1
    have e1 : A.resultant (g + A * s ^ ringChar F) A.natDegree g.natDegree =
        Algebra.norm F (AdjoinRoot.mk A (g + A * s ^ ringChar F)) := by
      rw [AdjoinRoot.norm_mk_eq_resultant hA, (hfs s hs).2]
    have e2 : A.resultant g A.natDegree g.natDegree = Algebra.norm F (AdjoinRoot.mk A g) :=
      (AdjoinRoot.norm_mk_eq_resultant hA _).symm
    rw [e1, e2, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  set c₀ : F := (-1) ^ (g.natDegree * (g.natDegree - 1) / 2) * (-1) ^ (g.natDegree * D.natDegree) *
    D.leadingCoeff ^ g.natDegree * g.resultant A g.natDegree A.natDegree with hc₀
  set M := normalizedFactors D with hM
  refine ⟨((-1 : ℝ) ^ g.natDegree * (quadraticChar F c₀ : ℝ)) *
      ((M.filter (fun P => P ∣ A)).map (fun P => quadChar P g)).prod *
      ((M.filter (fun P => ¬ P ∣ A)).map (fun P => quadChar P A)).prod, ?_, ?_⟩
  · have hχ : |(quadraticChar F c₀ : ℝ)| ≤ 1 := by
      rcases quadraticChar_trich c₀ with h | h | h <;> rw [h] <;> simp
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine mul_le_one₀ (mul_le_one₀ hχ (abs_nonneg _) (abs_quadChar_prod_le _ fun _ => g)) (abs_nonneg _)
      (abs_quadChar_prod_le _ fun _ => A)
  · intro s hs
    have hps := pellet_deriv hF (hfs s hs).1 (by rw [(hfs s hs).2]; exact hm) (hcop s) (hDs s) hD
    rw [(hfs s hs).2, hres s hs] at hps
    rw [hps, ← hc₀, ← hM]
    -- split the product at `P ∣ A`
    have hsplit : (M.map fun P => quadChar P (g + A * s ^ ringChar F)).prod =
        ((M.filter (fun P => P ∣ A)).map (fun P => quadChar P g)).prod *
        (((M.filter (fun P => ¬ P ∣ A)).map (fun P => quadChar P A)).prod *
          ((M.filter (fun P => ¬ P ∣ A)).map (fun P => quadChar P (s + c P))).prod) := by
      conv_lhs => rw [← Multiset.filter_add_not (fun P => P ∣ A) M]
      rw [Multiset.map_add, Multiset.prod_add, ← Multiset.prod_map_mul]
      congr 1
      · refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP => ?_)
        obtain ⟨hPM, hPA⟩ := Multiset.mem_filter.1 hP
        refine quadChar_congr (monic_of_mem_nf hPM) (irreducible_of_normalized_factor P hPM) ?_
        rw [show g + A * s ^ ringChar F - g = A * s ^ ringChar F by ring]
        exact dvd_mul_of_dvd_left hPA _
      · refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP => ?_)
        obtain ⟨hPM, hPA⟩ := Multiset.mem_filter.1 hP
        exact quadChar_fib hF (monic_of_mem_nf hPM) (irreducible_of_normalized_factor P hPM)
          (hc P hPM hPA) s
    rw [hsplit]
    ring

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.pellet_deriv
#print axioms RH.TwinEveryDegree.pellet_deriv_zero
#print axioms RH.TwinEveryDegree.pellet_fib
