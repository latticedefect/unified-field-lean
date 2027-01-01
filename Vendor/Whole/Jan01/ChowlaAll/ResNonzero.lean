import Vendor.Whole.Jan01.ChowlaAll.DiscrRoots
import Vendor.Whole.Jan01.ChowlaAll.Specialize

/-!
# Part D2a: `D₀` and `D_h` have no common root, generically

Carmon–Rudnick Proposition 3.1. Over `K`, an algebraic closure of the fraction field of `F[a]`: a common root of
`D₀(t) = disc(f + t)` and `D_h(t) = disc(f + h + t)` gives critical points `ρ₁` of `f`, `ρ₂` of `f + h` with
`f(ρ₁) = f(ρ₂) + h(ρ₂)`. That is a linear system in `a` of rank 3 when `ρ₁ ≠ ρ₂` (the determinant `(ρ₁ − ρ₂)⁴`), and forces
`h(ρ) = h'(ρ) = 0` when `ρ₁ = ρ₂ = ρ`; either way the `n − 1` independent `aᵢ` would lie in a field of transcendence degree
`≤ n − 2`. `n = 2, 3` by hand.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

namespace ResNonzero

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]

abbrev cl (F K : Type*) [Field F] [Field K] [Algebra F K] (S : Set K) : Set K :=
  (AlgebraicIndependent.matroid F K).closure S

theorem cl_eq (S : Set K) : cl F K S = (Subalgebra.algebraicClosure (Algebra.adjoin F S) K : Set K) := by
  unfold cl
  rw [AlgebraicIndependent.matroid_closure_eq]

variable (F) in
def clF (S : Set K) : Subfield K where
  toSubring := (Subalgebra.algebraicClosure (Algebra.adjoin F S) K).toSubring
  inv_mem' := fun _ hx => IsAlgebraic.inv hx

theorem mem_clF {S : Set K} {x : K} : x ∈ clF F S ↔ x ∈ cl F K S := by
  rw [cl_eq]; rfl

theorem no_small {m : ℕ} {x : Fin m → K} (hx : AlgebraicIndependent F x) (S : Finset K) (hS : S.card < m)
    (hin : ∀ i, x i ∈ clF F (S : Set K)) : False := by
  have hI : (AlgebraicIndependent.matroid F K).Indep (Set.range x) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hx.to_subtype_range
  have hsub : Set.range x ⊆ cl F K (S : Set K) := by rintro _ ⟨i, rfl⟩; exact mem_clF.1 (hin i)
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := (hx.injective.encard_range.trans h1).trans (Matroid.eRk_le_encard _ _)
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  simp at h2
  omega

theorem mem_clF_of_mem {S : Set K} {x : K} (h : x ∈ S) : x ∈ clF F S :=
  mem_clF.2 (Matroid.subset_closure _ _ (by simp) h)

theorem clF_mono {S T : Set K} (h : S ⊆ T) : clF F S ≤ clF F T := fun _ hx =>
  mem_clF.2 (Matroid.closure_subset_closure _ h (mem_clF.1 hx))

theorem algebraMap_mem_clF (S : Set K) (c : F) : algebraMap F K c ∈ clF F S := by
  have : algebraMap F K c = algebraMap (Algebra.adjoin F S) K (algebraMap F _ c) := rfl
  rw [this]
  exact Subalgebra.algebraMap_mem (Subalgebra.algebraicClosure (Algebra.adjoin F S) K) _

theorem aeval_mem_clF {S : Set K} (g : F[X]) {x : K} (hx : x ∈ clF F S) : aeval x g ∈ clF F S := by
  rw [aeval_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subfield.mul_mem _ (algebraMap_mem_clF _ _) (Subfield.pow_mem _ hx _)

theorem mem_clF_of_root {S : Set K} (g : F[X]) (hg : g ≠ 0) {x : K} (hx : aeval x g = 0) : x ∈ clF F S := by
  have h0 : x ∈ cl F K (∅ : Set K) := by
    rw [cl_eq]
    show IsAlgebraic (Algebra.adjoin F (∅ : Set K)) x
    refine ⟨g.map (algebraMap F _), (Polynomial.map_ne_zero_iff (algebraMap F _).injective).2 hg, ?_⟩
    rw [aeval_map_algebraMap]; exact hx
  exact clF_mono (Set.empty_subset S) (mem_clF.2 h0)

theorem mem_clF_of_cubic {S : Set K} {z b c : K} (hb : b ∈ clF F S) (hc : c ∈ clF F S)
    (hz : z ^ 3 + b * z + c = 0) : z ∈ clF F S := by
  set T : Set K := (clF F S : Set K)
  have hbT : b ∈ Algebra.adjoin F T := Algebra.subset_adjoin hb
  have hcT : c ∈ Algebra.adjoin F T := Algebra.subset_adjoin hc
  let P : (Algebra.adjoin F T)[X] := X ^ 3 + C ⟨b, hbT⟩ * X + C ⟨c, hcT⟩
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hz' : z ∈ cl F K T := by
    rw [cl_eq]
    show IsAlgebraic (Algebra.adjoin F T) z
    refine ⟨P, hP.ne_zero, ?_⟩
    simp [P, hz]
  have : cl F K T ⊆ cl F K (S : Set K) := by
    apply Matroid.closure_subset_closure_of_subset_closure
    intro y hy; exact mem_clF.1 hy
  exact mem_clF.2 (this hz')

/-- `d z ∈ T`, `d ∈ T`, `d ≠ 0` give `z ∈ T`. -/
theorem mem_of_mul_mem {T : Subfield K} {d z : K} (hd : d ≠ 0) (hdT : d ∈ T) (h : d * z ∈ T) : z ∈ T := by
  have : z = d⁻¹ * (d * z) := by field_simp
  rw [this]; exact T.mul_mem (T.inv_mem hdT) h


theorem case_one (h2 : (2 : K) ≠ 0) {a : Fin 1 → K} (ha : AlgebraicIndependent F a) {h : F[X]} (hh : h ≠ 0)
    (hd : h.natDegree < 1 + 1) {p q : K}
    (E1 : ((1 + 1 : ℕ) : K) * p ^ 1 + ∑ i : Fin 1, (((i : ℕ) + 1 : ℕ) : K) * a i * p ^ (i : ℕ) = 0)
    (E2 : ((1 + 1 : ℕ) : K) * q ^ 1 + ∑ i : Fin 1, (((i : ℕ) + 1 : ℕ) : K) * a i * q ^ (i : ℕ) +
      aeval q (derivative h) = 0)
    (E3 : (q ^ (1 + 1) + ∑ i : Fin 1, a i * q ^ ((i : ℕ) + 1)) + aeval q h -
      (p ^ (1 + 1) + ∑ i : Fin 1, a i * p ^ ((i : ℕ) + 1)) = 0) : False := by
  have hlin := eq_X_add_C_of_natDegree_le_one (show h.natDegree ≤ 1 by omega)
  set A1 := algebraMap F K (h.coeff 1)
  set A0 := algebraMap F K (h.coeff 0)
  have hq : aeval q h = A1 * q + A0 := by rw [hlin]; simp [A1, A0]
  have hq' : aeval q (derivative h) = A1 := by rw [hlin]; simp [A1]
  rw [hq'] at E2
  rw [hq] at E3
  simp only [Fin.sum_univ_one, Fin.val_zero] at E1 E2 E3
  push_cast at E1 E2 E3
  have T : 2 * A1 * a 0 + A1 ^ 2 - 4 * A0 = 0 := by
    linear_combination (-2 * p - a 0) * E1 + (2 * q + a 0 + A1) * E2 - 4 * E3
  by_cases hA1 : h.coeff 1 = 0
  · have hA1' : A1 = 0 := by simp [A1, hA1]
    have hA0 : A0 = 0 := by
      rw [hA1'] at T
      have : (4 : K) * A0 = 0 := by linear_combination -T
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      exact (mul_eq_zero.1 this).resolve_left h4
    have hc0 : h.coeff 0 = 0 := (algebraMap F K).injective (by simpa [A0] using hA0)
    exact hh (by rw [hlin, hA1, hc0]; simp)
  · have hA1' : A1 ≠ 0 := by simpa [A1] using hA1
    refine no_small ha ∅ (by simp) fun i => ?_
    rw [Subsingleton.elim i 0]
    refine mem_of_mul_mem (d := 2 * A1) (mul_ne_zero h2 hA1') ?_ ?_
    · exact (clF F _).mul_mem (ofNat_mem (clF F _) 2) (algebraMap_mem_clF _ _)
    · have : 2 * A1 * a 0 = 4 * A0 - A1 ^ 2 := by linear_combination T
      rw [this]
      have h4 : (4 : K) * A0 - A1 ^ 2 = algebraMap F K (4 * h.coeff 0 - h.coeff 1 ^ 2) := by
        rw [map_sub, map_mul, map_pow, map_ofNat]
      rw [h4]; exact algebraMap_mem_clF _ _


/-- The case `ρ₁ = ρ₂ = ρ`: `ρ` is a root of `h`, so algebraic over `F`, and `f'(ρ) = 0` puts `a₀` in the closure of the
other `aᵢ`. -/
theorem case_eq {k : ℕ} {a : Fin (k + 1) → K} (ha : AlgebraicIndependent F a) {h : F[X]} (hh : h ≠ 0) {p : K}
    (E1 : ((k + 1 + 1 : ℕ) : K) * p ^ (k + 1) + ∑ i : Fin (k + 1), (((i : ℕ) + 1 : ℕ) : K) * a i * p ^ (i : ℕ) = 0)
    (hp : aeval p h = 0) : False := by
  classical
  set S : Finset K := Finset.univ.image (fun j : Fin k => a j.succ)
  have hS : S.card < k + 1 := Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))
  have hpS : p ∈ clF F (S : Set K) := mem_clF_of_root h hh hp
  have hsucc : ∀ j : Fin k, a j.succ ∈ clF F (S : Set K) := fun j =>
    mem_clF_of_mem (by simp [S])
  set R : K := ((k + 1 + 1 : ℕ) : K) * p ^ (k + 1) +
    ∑ j : Fin k, (((j.succ : ℕ) + 1 : ℕ) : K) * a j.succ * p ^ (j.succ : ℕ)
  have h0 : a 0 = -R := by
    rw [Fin.sum_univ_succ] at E1
    simp only [Fin.val_zero, zero_add, Nat.cast_one, pow_zero, one_mul, mul_one] at E1
    linear_combination E1
  have hR : R ∈ clF F (S : Set K) := by
    refine (clF F _).add_mem ((clF F _).mul_mem (natCast_mem (clF F _) _) ((clF F _).pow_mem hpS _))
      ((clF F _).sum_mem fun j _ => ?_)
    exact (clF F _).mul_mem ((clF F _).mul_mem (natCast_mem (clF F _) _) (hsucc j)) ((clF F _).pow_mem hpS _)
  refine no_small ha S hS fun i => ?_
  refine Fin.cases ?_ (fun j => hsucc j) i
  rw [h0]; exact (clF F _).neg_mem hR

/-- `n = 3`, `ρ₁ ≠ ρ₂`: with `d = ρ₂ − ρ₁`, `d³ + d h'(ρ₂) − 2 h(ρ₂) = 0`, so everything is algebraic over `F(ρ₂)`. -/
theorem case_two (h2 : (2 : K) ≠ 0) {a : Fin 2 → K} (ha : AlgebraicIndependent F a) {h : F[X]} {p q : K} (hpq : p ≠ q)
    (E1 : ((2 + 1 : ℕ) : K) * p ^ 2 + ∑ i : Fin 2, (((i : ℕ) + 1 : ℕ) : K) * a i * p ^ (i : ℕ) = 0)
    (E2 : ((2 + 1 : ℕ) : K) * q ^ 2 + ∑ i : Fin 2, (((i : ℕ) + 1 : ℕ) : K) * a i * q ^ (i : ℕ) +
      aeval q (derivative h) = 0)
    (E3 : (q ^ (2 + 1) + ∑ i : Fin 2, a i * q ^ ((i : ℕ) + 1)) + aeval q h -
      (p ^ (2 + 1) + ∑ i : Fin 2, a i * p ^ ((i : ℕ) + 1)) = 0) : False := by
  set H1 := aeval q (derivative h)
  set H0 := aeval q h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at E1 E2 E3
  push_cast at E1 E2 E3
  set S : Finset K := {q}
  have hqS : q ∈ clF F (S : Set K) := mem_clF_of_mem (by simp [S])
  have hH1 : H1 ∈ clF F (S : Set K) := aeval_mem_clF _ hqS
  have hH0 : H0 ∈ clF F (S : Set K) := aeval_mem_clF _ hqS
  set d := q - p
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  have hrel : d ^ 3 + H1 * d + (-2 * H0) = 0 := by
    linear_combination d * E1 + d * E2 - 2 * E3
  have hdS : d ∈ clF F (S : Set K) :=
    mem_clF_of_cubic hH1 ((clF F _).mul_mem ((clF F _).neg_mem (ofNat_mem (clF F _) 2)) hH0) hrel
  have hpS : p ∈ clF F (S : Set K) := by
    have : p = q - d := by simp [d]
    rw [this]; exact (clF F _).sub_mem hqS hdS
  have h1 : (2 * d) * a 1 = -3 * (q + p) * d - H1 := by linear_combination E2 - E1
  have ha1 : a 1 ∈ clF F (S : Set K) := by
    refine mem_of_mul_mem (mul_ne_zero h2 hd0) ((clF F _).mul_mem (ofNat_mem (clF F _) 2) hdS) ?_
    rw [h1]
    exact (clF F _).sub_mem ((clF F _).mul_mem ((clF F _).mul_mem ((clF F _).neg_mem (ofNat_mem (clF F _) 3))
      ((clF F _).add_mem hqS hpS)) hdS) hH1
  have h0 : a 0 = -3 * p ^ 2 - 2 * a 1 * p := by linear_combination E1
  have ha0 : a 0 ∈ clF F (S : Set K) := by
    rw [h0]
    exact (clF F _).sub_mem ((clF F _).mul_mem ((clF F _).neg_mem (ofNat_mem (clF F _) 3))
      ((clF F _).pow_mem hpS _)) ((clF F _).mul_mem ((clF F _).mul_mem (ofNat_mem (clF F _) 2) ha1) hpS)
  refine no_small ha S (by simp [S]) fun i => ?_
  fin_cases i
  · exact ha0
  · exact ha1


/-- `n ≥ 4`, `ρ₁ ≠ ρ₂`: the three equations are linear in `a₀, a₁, a₂` with determinant `−(ρ₁ − ρ₂)⁴`; so `a₀, a₁, a₂`
lie in the field generated by `ρ₁, ρ₂, a₃, …`: `n − 2` generators for `n − 1` independent elements. -/
theorem case_big {k : ℕ} {a : Fin (k + 3) → K} (ha : AlgebraicIndependent F a) {h : F[X]} {p q : K} (hpq : p ≠ q)
    (E1 : ((k + 3 + 1 : ℕ) : K) * p ^ (k + 3) + ∑ i : Fin (k + 3), (((i : ℕ) + 1 : ℕ) : K) * a i * p ^ (i : ℕ) = 0)
    (E2 : ((k + 3 + 1 : ℕ) : K) * q ^ (k + 3) + ∑ i : Fin (k + 3), (((i : ℕ) + 1 : ℕ) : K) * a i * q ^ (i : ℕ) +
      aeval q (derivative h) = 0)
    (E3 : (q ^ (k + 3 + 1) + ∑ i : Fin (k + 3), a i * q ^ ((i : ℕ) + 1)) + aeval q h -
      (p ^ (k + 3 + 1) + ∑ i : Fin (k + 3), a i * p ^ ((i : ℕ) + 1)) = 0) : False := by
  classical
  set H1 := aeval q (derivative h)
  set H0 := aeval q h
  set b : Fin k → K := fun j => a j.succ.succ.succ
  set S : Finset K := insert p (insert q (Finset.univ.image b))
  have hS : S.card < k + 3 := by
    have h1 : (Finset.univ.image b).card ≤ k := Finset.card_image_le.trans (by simp)
    have h2 := Finset.card_insert_le q (Finset.univ.image b)
    have h3 := Finset.card_insert_le p (insert q (Finset.univ.image b))
    show (insert p (insert q (Finset.univ.image b))).card < k + 3
    omega
  have hpS : p ∈ clF F (S : Set K) := mem_clF_of_mem (by simp [S])
  have hqS : q ∈ clF F (S : Set K) := mem_clF_of_mem (by simp [S])
  have hbS : ∀ j, b j ∈ clF F (S : Set K) := fun j => mem_clF_of_mem (by simp [S])
  have hH1 : H1 ∈ clF F (S : Set K) := aeval_mem_clF _ hqS
  have hH0 : H0 ∈ clF F (S : Set K) := aeval_mem_clF _ hqS
  set T := clF F (S : Set K)
  -- the parts of the three equations free of `a₀, a₁, a₂`
  set r1 : K := ((k + 3 + 1 : ℕ) : K) * p ^ (k + 3) + ∑ j : Fin k, (((j : ℕ) + 4 : ℕ) : K) * b j * p ^ ((j : ℕ) + 3)
  set r2 : K := ((k + 3 + 1 : ℕ) : K) * q ^ (k + 3) + ∑ j : Fin k, (((j : ℕ) + 4 : ℕ) : K) * b j * q ^ ((j : ℕ) + 3) + H1
  set r3 : K := q ^ (k + 3 + 1) - p ^ (k + 3 + 1) + ∑ j : Fin k, b j * q ^ ((j : ℕ) + 4) -
    ∑ j : Fin k, b j * p ^ ((j : ℕ) + 4) + H0
  have hr1 : r1 ∈ T := T.add_mem (T.mul_mem (natCast_mem T _) (T.pow_mem hpS _)) (T.sum_mem fun j _ =>
    T.mul_mem (T.mul_mem (natCast_mem T _) (hbS j)) (T.pow_mem hpS _))
  have hr2 : r2 ∈ T := T.add_mem (T.add_mem (T.mul_mem (natCast_mem T _) (T.pow_mem hqS _)) (T.sum_mem fun j _ =>
    T.mul_mem (T.mul_mem (natCast_mem T _) (hbS j)) (T.pow_mem hqS _))) hH1
  have hr3 : r3 ∈ T := T.add_mem (T.sub_mem (T.add_mem (T.sub_mem (T.pow_mem hqS _) (T.pow_mem hpS _))
    (T.sum_mem fun j _ => T.mul_mem (hbS j) (T.pow_mem hqS _)))
    (T.sum_mem fun j _ => T.mul_mem (hbS j) (T.pow_mem hpS _))) hH0
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at E1 E2 E3
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at E3
  simp only [Fin.val_succ, Fin.val_zero] at E1 E2 E3
  push_cast at E1 E2 E3
  set a0 := a 0
  set a1 := a (Fin.succ 0)
  set a2 := a (Fin.succ (Fin.succ 0))
  have e1 : a0 + 2 * a1 * p + 3 * a2 * p ^ 2 + r1 = 0 := by
    rw [← E1]; simp only [r1, b]; push_cast; ring_nf
  have e2 : a0 + 2 * a1 * q + 3 * a2 * q ^ 2 + r2 = 0 := by
    rw [← E2]; simp only [r2, b]; push_cast; ring_nf
  have e3 : a0 * (q - p) + a1 * (q ^ 2 - p ^ 2) + a2 * (q ^ 3 - p ^ 3) + r3 = 0 := by
    rw [← E3]; simp only [r3, b]; ring_nf
  have hD : (-(p - q) ^ 4 : K) ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hpq))
  have hDT : (-(p - q) ^ 4 : K) ∈ T := T.neg_mem (T.pow_mem (T.sub_mem hpS hqS) _)
  have s0 : (-(p - q) ^ 4) * a0 = -((-2 * p ^ 3 * q + 3 * p ^ 2 * q ^ 2 - q ^ 4) * r1 +
      (-p ^ 4 + 3 * p ^ 2 * q ^ 2 - 2 * p * q ^ 3) * r2 + (-6 * p ^ 2 * q + 6 * p * q ^ 2) * r3) := by
    linear_combination (-2 * p ^ 3 * q + 3 * p ^ 2 * q ^ 2 - q ^ 4) * e1 +
      (-p ^ 4 + 3 * p ^ 2 * q ^ 2 - 2 * p * q ^ 3) * e2 + (-6 * p ^ 2 * q + 6 * p * q ^ 2) * e3
  have s1 : (-(p - q) ^ 4) * a1 = -((p ^ 3 - 3 * p * q ^ 2 + 2 * q ^ 3) * r1 +
      (2 * p ^ 3 - 3 * p ^ 2 * q + q ^ 3) * r2 + (3 * p ^ 2 - 3 * q ^ 2) * r3) := by
    linear_combination (p ^ 3 - 3 * p * q ^ 2 + 2 * q ^ 3) * e1 +
      (2 * p ^ 3 - 3 * p ^ 2 * q + q ^ 3) * e2 + (3 * p ^ 2 - 3 * q ^ 2) * e3
  have s2 : (-(p - q) ^ 4) * a2 = -((-p ^ 2 + 2 * p * q - q ^ 2) * r1 +
      (-p ^ 2 + 2 * p * q - q ^ 2) * r2 + (-2 * p + 2 * q) * r3) := by
    linear_combination (-p ^ 2 + 2 * p * q - q ^ 2) * e1 +
      (-p ^ 2 + 2 * p * q - q ^ 2) * e2 + (-2 * p + 2 * q) * e3
  have c2 : (2 : K) ∈ T := ofNat_mem T 2
  have c3 : (3 : K) ∈ T := ofNat_mem T 3
  have c6 : (6 : K) ∈ T := ofNat_mem T 6
  have ha0 : a0 ∈ T := mem_of_mul_mem hD hDT (by
    rw [s0]
    refine T.neg_mem (T.add_mem (T.add_mem (T.mul_mem ?_ hr1) (T.mul_mem ?_ hr2)) (T.mul_mem ?_ hr3)) <;>
    repeat' (with_reducible first | exact hpS | exact hqS | exact c2 | exact c3 | exact c6 | apply T.add_mem | apply T.sub_mem | apply T.mul_mem | apply T.neg_mem | apply T.pow_mem))
  have ha1 : a1 ∈ T := mem_of_mul_mem hD hDT (by
    rw [s1]
    refine T.neg_mem (T.add_mem (T.add_mem (T.mul_mem ?_ hr1) (T.mul_mem ?_ hr2)) (T.mul_mem ?_ hr3)) <;>
    repeat' (with_reducible first | exact hpS | exact hqS | exact c2 | exact c3 | exact c6 | apply T.add_mem | apply T.sub_mem | apply T.mul_mem | apply T.neg_mem | apply T.pow_mem))
  have ha2 : a2 ∈ T := mem_of_mul_mem hD hDT (by
    rw [s2]
    refine T.neg_mem (T.add_mem (T.add_mem (T.mul_mem ?_ hr1) (T.mul_mem ?_ hr2)) (T.mul_mem ?_ hr3)) <;>
    repeat' (with_reducible first | exact hpS | exact hqS | exact c2 | exact c3 | exact c6 | apply T.add_mem | apply T.sub_mem | apply T.mul_mem | apply T.neg_mem | apply T.pow_mem))
  refine no_small ha S hS fun i => ?_
  refine Fin.cases ha0 (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => hbS j) i) i) i
  · exact ha1
  · exact ha2


/-- **The three equations force a contradiction.** `E1`: `f'(ρ₁) = 0`; `E2`: `(f + h)'(ρ₂) = 0`;
`E3`: `f(ρ₂) + h(ρ₂) − f(ρ₁) = 0`, for `f = xⁿ + Σ aᵢ x^{i+1}` with the `aᵢ` independent over `F`. -/
theorem core_all (h2 : (2 : K) ≠ 0) {m n : ℕ} (hm : 1 ≤ m) (hnm : n = m + 1) {a : Fin m → K}
    (ha : AlgebraicIndependent F a) {h : F[X]} (hh : h ≠ 0) (hd : h.natDegree < n) {p q : K}
    (E1 : ((n : ℕ) : K) * p ^ m + ∑ i : Fin m, (((i : ℕ) + 1 : ℕ) : K) * a i * p ^ (i : ℕ) = 0)
    (E2 : ((n : ℕ) : K) * q ^ m + ∑ i : Fin m, (((i : ℕ) + 1 : ℕ) : K) * a i * q ^ (i : ℕ) +
      aeval q (derivative h) = 0)
    (E3 : (q ^ n + ∑ i : Fin m, a i * q ^ ((i : ℕ) + 1)) + aeval q h -
      (p ^ n + ∑ i : Fin m, a i * p ^ ((i : ℕ) + 1)) = 0) : False := by
  subst hnm
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact case_eq ha hh E1 (by linear_combination E3)
  · rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · interval_cases m
      · exact case_one h2 ha hh hd E1 E2 E3
      · exact case_two h2 ha hpq E1 E2 E3
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact case_big ha hpq E1 E2 E3

/-- `f_a` over `K`, with `m` coefficients. -/
def fK (n : ℕ) {m : ℕ} (a : Fin m → K) : K[X] := X ^ n + ∑ i : Fin m, C (a i) * X ^ ((i : ℕ) + 1)

theorem eval_fK (n : ℕ) {m : ℕ} (a : Fin m → K) (x : K) :
    (fK n a).eval x = x ^ n + ∑ i : Fin m, a i * x ^ ((i : ℕ) + 1) := by
  simp [fK, eval_finsetSum]

theorem eval_deriv_fK (n : ℕ) {m : ℕ} (a : Fin m → K) (x : K) :
    (derivative (fK n a)).eval x = n * x ^ (n - 1) + ∑ i : Fin m, (((i : ℕ) + 1 : ℕ) : K) * a i * x ^ (i : ℕ) := by
  simp only [fK, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow, eval_add, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem fK_add_monic (n : ℕ) {m : ℕ} (hmn : m < n) (a : Fin m → K) (g : K[X]) (hg : g.natDegree < n) :
    (fK n a + g).Monic ∧ (fK n a + g).natDegree = n := by
  have hs : (∑ i : Fin m, C (a i) * X ^ ((i : ℕ) + 1) + g).natDegree < n := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m) fun i _ => ?_) hmn
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := i.2; omega
  have hd : (∑ i : Fin m, C (a i) * X ^ ((i : ℕ) + 1) + g).degree < (n : WithBot ℕ) :=
    (degree_le_natDegree).trans_lt (by exact_mod_cast hs)
  have e : fK n a + g = X ^ n + (∑ i : Fin m, C (a i) * X ^ ((i : ℕ) + 1) + g) := by
    simp [fK, add_assoc]
  rw [e]
  refine ⟨monic_X_pow_add hd, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hd), natDegree_X_pow]

/-- `(f + h)' ≠ 0`: its constant term is `a₀ + h'(0)`, and `a₀` is transcendental over `F`. -/
theorem deriv_fK_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hnm : n = m + 1) {a : Fin m → K}
    (ha : AlgebraicIndependent F a) (h : F[X]) :
    derivative (fK n a + h.map (algebraMap F K)) ≠ 0 := by
  classical
  subst hnm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro h0
  have hev := congrArg (eval 0) h0
  rw [derivative_add, eval_add, eval_deriv_fK, derivative_map, eval_map_algebraMap, Fin.sum_univ_succ] at hev
  simp only [eval_zero, Fin.val_zero, Fin.val_succ, zero_add, Nat.cast_one, pow_zero, one_mul, mul_one,
    Nat.add_sub_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, add_zero] at hev
  set S : Finset K := Finset.univ.image (fun j : Fin k => a j.succ)
  have hS : S.card < k + 1 := Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))
  have h0S : (0 : K) ∈ clF F (S : Set K) := (clF F _).zero_mem
  refine no_small ha S hS fun i => ?_
  refine Fin.cases ?_ (fun j => mem_clF_of_mem (by simp [S])) i
  have : a 0 = -aeval 0 (derivative h) := by linear_combination hev
  rw [this]; exact (clF F _).neg_mem (aeval_mem_clF _ h0S)

end ResNonzero

variable {F : Type*} [Field F]

open ResNonzero in
/-- **No common root, generically.** -/
theorem resultant_ne_zero_generic (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {h : F[X]} (hh : h ≠ 0)
    (hd : h.natDegree < n) :
    resultant (Dgen (F := F) n 0) (Dgen n h) ≠ 0 := by
  classical
  set R := MvPolynomial (Fin (n - 1)) F
  let K := AlgebraicClosure (FractionRing R)
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := by
    show Function.Injective (algebraMap R K)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R (FractionRing R))
  set a : Fin (n - 1) → K := fun i => ι (MvPolynomial.X i)
  have ha : AlgebraicIndependent F a :=
    (MvPolynomial.algebraicIndependent_X (Fin (n - 1)) F).map' (f := IsScalarTower.toAlgHom F R K) hinj
  have hιC : ι.comp MvPolynomial.C = algebraMap F K := (IsScalarTower.algebraMap_eq F R K).symm
  have h2 : (2 : K) ≠ 0 := by
    have : (2 : K) = algebraMap F K 2 := (map_ofNat _ 2).symm
    rw [this]; exact (_root_.map_ne_zero _).2 (Ring.two_ne_zero hF)
  have hm : 1 ≤ n - 1 := by omega
  have hnm : n = (n - 1) + 1 := by omega
  -- the generic polynomials, mapped to `K`
  have hmap : ∀ g : F[X], (famGen n + g.map MvPolynomial.C).map ι = fK n a + g.map (algebraMap F K) := by
    intro g
    simp only [famGen, fK, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hιC, a]
  -- over `K`: `Dgen n g` at `s` is `c ∏ (g(ρ) + s)` over the critical points of `f + g`
  have hroot : ∀ g : F[X], g.natDegree < n → ∀ s : K, ((Dgen n g).map ι).eval s = 0 →
      ∃ ρ, (derivative (fK n a + g.map (algebraMap F K))).eval ρ = 0 ∧
        (fK n a + g.map (algebraMap F K)).eval ρ + s = 0 := by
    intro g hg s hs
    rw [Dgen_map_eval (by omega) hg ι s, hmap g] at hs
    have hgK : (g.map (algebraMap F K)).natDegree < n := by
      rw [natDegree_map_eq_of_injective (algebraMap F K).injective]; exact hg
    obtain ⟨hmon, hdeg⟩ := fK_add_monic n (by omega) a _ hgK
    have hder := deriv_fK_ne_zero (K := K) hm hnm ha g
    obtain ⟨c, hc, hprod⟩ := discr_add_C_eq hmon (by omega) hder
    rw [hprod s] at hs
    have hp0 := (mul_eq_zero.1 hs).resolve_left hc
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hp0)
    exact ⟨y, (mem_roots hder).1 hy, hy0⟩
  intro hres
  have hK : resultant ((Dgen (F := F) n 0).map ι) ((Dgen n h).map ι) = 0 := by
    have := resultant_map_map (f := Dgen (F := F) n 0) (g := Dgen n h) (m := (Dgen (F := F) n 0).natDegree)
      (n := (Dgen n h).natDegree) ι
    rw [hres, map_zero, ← natDegree_map_eq_of_injective hinj (Dgen (F := F) n 0),
      ← natDegree_map_eq_of_injective hinj (Dgen n h)] at this
    exact this
  refine resultant_ne_zero _ _ ?_ hK
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro s
  by_contra hcon
  obtain ⟨hs0, hsh⟩ := not_or.1 hcon
  rw [not_not] at hs0 hsh
  rw [coe_aeval_eq_eval] at hs0 hsh
  obtain ⟨p, hp1, hp2⟩ := hroot 0 (by simp; omega) s hs0
  obtain ⟨q, hq1, hq2⟩ := hroot h hd s hsh
  simp only [Polynomial.map_zero, add_zero] at hp1 hp2
  rw [eval_deriv_fK] at hp1
  rw [derivative_add, eval_add, eval_deriv_fK, derivative_map, eval_map_algebraMap] at hq1
  rw [eval_fK] at hp2
  rw [eval_add, eval_fK, eval_map_algebraMap] at hq2
  exact core_all h2 hm hnm ha hh hd hp1 hq1 (by linear_combination hq2 - hp2)

end RH.ChowlaAll

#print axioms RH.ChowlaAll.resultant_ne_zero_generic
