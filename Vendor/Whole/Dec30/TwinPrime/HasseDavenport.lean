import Mathlib

/-!
# The Hasse–Davenport lift

Tom, 2026-12-30: "Prove the Hasse–Davenport lift in Lean, then evaluate Sel₃ by Anderson's method".

For a finite field `F`, a multiplicative character `χ`, a nontrivial additive character `ψ` and an extension `E/F` of degree
`n`, **`Σ_{x ∈ E} χ(N x) ψ(Tr x) = (−1)^{n+1} g(χ, ψ)ⁿ`**, i.e. `−g_E(χ ∘ N, ψ ∘ Tr) = (−g(χ, ψ))ⁿ`.

The proof is Weil's (Ireland–Rosen §11.4), without power series.

* **The weight** `λ(f) = χ((−1)^{deg f} f(0)) ψ(−f.nextCoeff)` on monic `f ∈ F[X]` is multiplicative (`lam_mul`): constant
  terms multiply and next coefficients add.
* **Its degree sums** (`sum_lam_monics`): over the monic `f` of degree `m`, `Σ λ(f)` is `1, g, 0, 0, …` for `m = 0, 1, 2, …`:
  for `m ≥ 2` the constant term and the next coefficient are independent coordinates and `Σ_c ψ(−c) = 0`.

* **The von Mangoldt identity** (`vonMangoldt`): for monic `f`, `Σ_{P irreducible monic} Σ_{j ≥ 1, Pʲ ∣ f} deg P = deg f`,
  from `normalizedFactors` and `Pʲ ∣ f ↔ j ≤ count P`.
* **Newton's relation** (`newton`, `newton_B`): `m a_m = B(m) + g B(m − 1)`, where `B(k) = Σ_{j deg P = k} deg P λ(P)ʲ`;
  hence **`Bsum_eq`**: `B(n) = (−1)^{n+1} gⁿ`.
* **The field side** (`norm_trace_eq`, `sum_minpoly`): `χ(N x) ψ(Tr x) = λ(minpoly x)^{[E : F(x)]}`, and each monic
  irreducible `P` with `deg P ∣ n` has exactly `deg P` roots in `E` (it divides `X^{qⁿ} − X`, which splits in `E`). So
  `Σ_x χ(N x) ψ(Tr x) = B(n)`: **`hasse_davenport`**.

Used by name from Mathlib: `Monic.nextCoeff_mul`, `mul_coeff_zero`, `Fintype.prod_sum`, `gaussSum`,
`UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors`, `prod_normalizedFactors_eq`,
`Algebra.norm_eq_norm_adjoin`, `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly`,
`trace_eq_finrank_mul_minpoly_nextCoeff`, `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`,
`FiniteField.isSplittingField_sub`, `card_rootSet_eq_natDegree`, `minpoly.eq_of_irreducible_of_monic`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.HD

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Monic polynomials of a given degree -/

/-- `X^m + Σ_{i < m} c_i X^i`. -/
def monicOf (m : ℕ) (c : Fin m → F) : F[X] := X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

theorem degree_lower_lt (m : ℕ) (c : Fin m → F) : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (m : WithBot ℕ) :=
  degree_sum_fin_lt c

theorem monicOf_monic (m : ℕ) (c : Fin m → F) : (monicOf m c).Monic :=
  monic_X_pow_add (degree_lower_lt m c)

theorem natDegree_monicOf (m : ℕ) (c : Fin m → F) : (monicOf m c).natDegree = m := by
  unfold monicOf
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_lower_lt m c

theorem coeff_lower (m : ℕ) (c : Fin m → F) (j : ℕ) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hj; exact hb (Fin.ext hj.symm)
    · intro h'; exact absurd (mem_univ _) h'
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hj; exact h (hj ▸ i.2)

theorem coeff_monicOf (m : ℕ) (c : Fin m → F) (j : ℕ) :
    (monicOf m c).coeff j = if h : j < m then c ⟨j, h⟩ else if j = m then 1 else 0 := by
  unfold monicOf
  rw [coeff_add, coeff_X_pow, coeff_lower]
  split_ifs with h1 h2 h2 <;> first | omega | simp

theorem monicOf_injective (m : ℕ) : Function.Injective (monicOf (F := F) m) := by
  intro c d h
  funext i
  have := congrArg (fun f => f.coeff i) h
  simp only [coeff_monicOf, dif_pos i.2] at this
  exact this

/-- The monic polynomials of degree `m`. -/
def monics (m : ℕ) : Finset F[X] := univ.image (monicOf m)

theorem mem_monics {m : ℕ} {f : F[X]} : f ∈ monics m ↔ f.Monic ∧ f.natDegree = m := by
  constructor
  · rintro hf
    obtain ⟨c, _, rfl⟩ := mem_image.1 hf
    exact ⟨monicOf_monic m c, natDegree_monicOf m c⟩
  · rintro ⟨hm, hd⟩
    refine mem_image.2 ⟨fun i => f.coeff i, mem_univ _, ?_⟩
    ext j
    rw [coeff_monicOf]
    split_ifs with h1 h2
    · rfl
    · subst h2; rw [← hd]; exact hm.coeff_natDegree.symm
    · rw [coeff_eq_zero_of_natDegree_lt]; omega

theorem sum_monics (m : ℕ) (G : F[X] → ℂ) : ∑ f ∈ monics m, G f = ∑ c : Fin m → F, G (monicOf m c) :=
  sum_image fun _ _ _ _ h => monicOf_injective m h

/-! ## The weight `λ` -/

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ)

/-- `λ(f) = χ((−1)^{deg f} f(0)) ψ(−f.nextCoeff)`. -/
def lam (f : F[X]) : ℂ := χ ((-1) ^ f.natDegree * f.coeff 0) * ψ (-f.nextCoeff)

/-- **`λ` is multiplicative on monic polynomials.** -/
theorem lam_mul {f g : F[X]} (hf : f.Monic) (hg : g.Monic) : lam χ ψ (f * g) = lam χ ψ f * lam χ ψ g := by
  unfold lam
  rw [hf.natDegree_mul hg, mul_coeff_zero, hf.nextCoeff_mul hg, neg_add, AddChar.map_add_eq_mul,
    show (-1 : F) ^ (f.natDegree + g.natDegree) * (f.coeff 0 * g.coeff 0) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

theorem lam_one : lam χ ψ (1 : F[X]) = 1 := by simp [lam, nextCoeff]

theorem lam_pow {f : F[X]} (hf : f.Monic) (k : ℕ) : lam χ ψ (f ^ k) = lam χ ψ f ^ k := by
  induction k with
  | zero => simp [lam_one]
  | succ k ih => rw [pow_succ, lam_mul χ ψ (hf.pow k) hf, ih, pow_succ]

/-- **The degree sums of `λ`**: `Σ_{f monic, deg f = m} λ(f)` is `1, g(χ, ψ), 0, 0, …`. -/
theorem sum_lam_monics (hψ : ψ ≠ 1) (m : ℕ) :
    ∑ f ∈ monics m, lam χ ψ f = if m = 0 then 1 else if m = 1 then gaussSum χ ψ else 0 := by
  rw [sum_monics]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp [monicOf, lam, nextCoeff]
    · simp only [one_ne_zero, if_false, if_true]
      have e : ∀ c : Fin 1 → F, lam χ ψ (monicOf 1 c) = χ (-(c 0)) * ψ (-(c 0)) := by
        intro c
        unfold lam
        rw [natDegree_monicOf, coeff_monicOf, nextCoeff_of_natDegree_pos (by rw [natDegree_monicOf]; norm_num),
          natDegree_monicOf, coeff_monicOf]
        simp
      rw [Fintype.sum_congr _ _ e]
      rw [gaussSum, ← (Equiv.funUnique (Fin 1) F).symm.sum_comp]
      have : ∀ a : F, χ (-((Equiv.funUnique (Fin 1) F).symm a 0)) * ψ (-((Equiv.funUnique (Fin 1) F).symm a 0)) =
          (fun b => χ b * ψ b) (-a) := by intro a; simp
      rw [Fintype.sum_congr _ _ this]
      exact Fintype.sum_equiv (Equiv.neg F) _ _ (fun a => rfl)
  · rw [if_neg (by omega), if_neg (by omega)]
    -- `λ(monicOf m c) = Π_i φ_i(c_i)` with `φ_0 = χ((−1)^m ·)`, `φ_{m−1} = ψ(−·)`, the rest `1`
    have h0 : (0 : ℕ) < m := by omega
    have h1 : m - 1 < m := by omega
    let i0 : Fin m := ⟨0, h0⟩
    let i1 : Fin m := ⟨m - 1, h1⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this; omega
    let φ : Fin m → F → ℂ := fun i x => if i = i0 then χ ((-1) ^ m * x) else if i = i1 then ψ (-x) else 1
    have e : ∀ c : Fin m → F, lam χ ψ (monicOf m c) = ∏ i, φ i (c i) := by
      intro c
      rw [← Finset.mul_prod_erase _ _ (mem_univ i0), ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ i1⟩)]
      rw [Finset.prod_eq_one]
      · unfold lam
        rw [natDegree_monicOf, coeff_monicOf, dif_pos h0,
          nextCoeff_of_natDegree_pos (by rw [natDegree_monicOf]; exact h0), natDegree_monicOf, coeff_monicOf, dif_pos h1]
        simp only [φ, if_pos rfl, if_neg hne.symm, mul_one, if_true]
        rfl
      · intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi
        simp only [φ, if_neg hi.2, if_neg hi.1]
    rw [Fintype.sum_congr _ _ e, ← Fintype.prod_sum]
    -- the `i1`-factor sums to `Σ_x ψ(−x) = 0`
    apply Finset.prod_eq_zero (mem_univ i1)
    simp only [φ, if_neg hne.symm, if_true]
    rw [Fintype.sum_equiv (Equiv.neg F) (fun x => ψ (-x)) ψ (fun x => rfl)]
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-! ## The von Mangoldt identity in `F[X]` -/

attribute [local instance 10] Classical.propDecidable

open UniqueFactorizationMonoid

/-- The monic irreducible polynomials of degree `d`. -/
def irr (d : ℕ) : Finset F[X] := (monics d).filter Irreducible

/-- The monic irreducible polynomials of degree at most `M`. -/
def irrUpTo (M : ℕ) : Finset F[X] := (range (M + 1)).biUnion irr

theorem mem_irrUpTo {M : ℕ} {P : F[X]} : P ∈ irrUpTo M ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ M := by
  simp only [irrUpTo, irr, mem_biUnion, mem_range, mem_filter, mem_monics]
  constructor
  · rintro ⟨d, hd, ⟨hm, hdeg⟩, hi⟩; exact ⟨hm, hi, by omega⟩
  · rintro ⟨hm, hi, hd⟩; exact ⟨P.natDegree, by omega, ⟨hm, rfl⟩, hi⟩

/-- For `P` monic irreducible and `f ≠ 0`: `Pʲ ∣ f ↔ j ≤ count P (normalizedFactors f)`. -/
theorem pow_dvd_iff_le_count {P f : F[X]} (hP : P.Monic) (hi : Irreducible P) (hf : f ≠ 0) (j : ℕ) :
    P ^ j ∣ f ↔ j ≤ (UniqueFactorizationMonoid.normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity, UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hi hf,
    hP.normalize_eq_self]
  exact_mod_cast Iff.rfl

theorem mem_normalizedFactors_monic {f P : F[X]} (h : P ∈ UniqueFactorizationMonoid.normalizedFactors f) :
    P.Monic ∧ Irreducible P := by
  have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor P h
  have hn := UniqueFactorizationMonoid.normalize_normalized_factor P h
  refine ⟨?_, hi⟩
  rw [← hn]; exact monic_normalize hi.ne_zero

theorem prod_normalizedFactors_monic {f : F[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

theorem natDegree_eq_sum_normalizedFactors {f : F[X]} (hf : f.Monic) :
    f.natDegree = ((UniqueFactorizationMonoid.normalizedFactors f).map natDegree).sum := by
  conv_lhs => rw [← prod_normalizedFactors_monic hf]
  exact natDegree_multiset_prod_of_monic _ fun P hP => (mem_normalizedFactors_monic hP).1

/-- **The von Mangoldt identity**: for monic `f` of degree `≤ M`, `Σ_{P irreducible monic} Σ_{j ≥ 1, Pʲ ∣ f} deg P = deg f`. -/
theorem vonMangoldt {f : F[X]} (hf : f.Monic) {M : ℕ} (hM : f.natDegree ≤ M) :
    ∑ P ∈ irrUpTo M, ∑ j ∈ Icc 1 M, (if P ^ j ∣ f then P.natDegree else 0) = f.natDegree := by
  -- each `P` contributes `count P · deg P`
  have hcount : ∀ P ∈ irrUpTo M, ∑ j ∈ Icc 1 M, (if P ^ j ∣ f then P.natDegree else 0) = (normalizedFactors f).count P * P.natDegree := by
    intro P hP
    obtain ⟨hm, hi, _⟩ := mem_irrUpTo.1 hP
    have hle : (normalizedFactors f).count P ≤ M := by
      have hdvd : P ^ (normalizedFactors f).count P ∣ f := (pow_dvd_iff_le_count hm hi hf.ne_zero _).2 le_rfl
      have h1 := natDegree_le_of_dvd hdvd hf.ne_zero
      rw [hm.natDegree_pow] at h1
      have h2 : 1 ≤ P.natDegree := hi.natDegree_pos
      nlinarith
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    congr 1
    have : (Icc 1 M).filter (fun j => P ^ j ∣ f) = Icc 1 ((normalizedFactors f).count P) := by
      ext j
      simp only [mem_filter, mem_Icc, pow_dvd_iff_le_count hm hi hf.ne_zero]
      omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  rw [sum_congr rfl hcount, natDegree_eq_sum_normalizedFactors hf, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro P hP
    have hm := mem_normalizedFactors_monic (Multiset.mem_toFinset.1 hP)
    refine mem_irrUpTo.2 ⟨hm.1, hm.2, le_trans ?_ hM⟩
    exact natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hP))
      hf.ne_zero
  · intro P _ hP
    rw [Multiset.count_eq_zero.2 (fun h => hP (Multiset.mem_toFinset.2 h)), zero_mul]

/-! ## Newton's relation -/

/-- `Σ_{f monic, deg f = m, Pʲ ∣ f} λ(f) = λ(P)ʲ Σ_{g monic, deg g = m − j deg P} λ(g)` (and `0` if `j deg P > m`). -/
theorem sum_lam_dvd {P : F[X]} (hP : P.Monic) (j m : ℕ) :
    ∑ f ∈ monics m, (if P ^ j ∣ f then lam χ ψ f else 0) =
      if j * P.natDegree ≤ m then lam χ ψ P ^ j * ∑ g ∈ monics (m - j * P.natDegree), lam χ ψ g else 0 := by
  rw [← sum_filter]
  have hPj : (P ^ j).Monic := hP.pow j
  have hdeg : (P ^ j).natDegree = j * P.natDegree := by rw [hP.natDegree_pow]
  split_ifs with hle
  · have hset : (monics m).filter (fun f => P ^ j ∣ f) = (monics (m - j * P.natDegree)).image (P ^ j * ·) := by
      ext f
      simp only [mem_filter, mem_monics, mem_image]
      constructor
      · rintro ⟨⟨hm, hd⟩, g, rfl⟩
        refine ⟨g, ⟨hPj.of_mul_monic_left hm, ?_⟩, rfl⟩
        rw [hPj.natDegree_mul (hPj.of_mul_monic_left hm), hdeg] at hd
        omega
      · rintro ⟨g, ⟨hg, hgd⟩, rfl⟩
        refine ⟨⟨hPj.mul hg, ?_⟩, dvd_mul_right _ _⟩
        rw [hPj.natDegree_mul hg, hdeg, hgd]; omega
    rw [hset, sum_image fun g _ g' _ h => mul_left_cancel₀ hPj.ne_zero h, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [lam_mul χ ψ hPj (mem_monics.1 hg).1, lam_pow χ ψ hP]
  · refine sum_eq_zero fun f hf => ?_
    exfalso
    obtain ⟨hmem, hdvd⟩ := mem_filter.1 hf
    obtain ⟨hm, hd⟩ := mem_monics.1 hmem
    have := natDegree_le_of_dvd hdvd hm.ne_zero
    rw [hdeg] at this; omega

/-- `a_k = Σ_{f monic, deg f = k} λ(f)`. -/
def avals (k : ℕ) : ℂ := ∑ f ∈ monics k, lam χ ψ f

/-- **Newton's relation**: `m a_m = Σ_{P, j} [j deg P ≤ m] deg P · λ(P)ʲ a_{m − j deg P}`. -/
theorem newton (m : ℕ) :
    (m : ℂ) * avals χ ψ m = ∑ P ∈ irrUpTo m, ∑ j ∈ Icc 1 m,
      (if j * P.natDegree ≤ m then (P.natDegree : ℂ) * (lam χ ψ P ^ j * avals χ ψ (m - j * P.natDegree)) else 0) := by
  have h1 : (m : ℂ) * avals χ ψ m = ∑ f ∈ monics m, (f.natDegree : ℂ) * lam χ ψ f := by
    rw [avals, mul_sum]
    refine sum_congr rfl fun f hf => ?_
    rw [(mem_monics.1 hf).2]
  have h2 : ∀ f ∈ monics m, (f.natDegree : ℂ) * lam χ ψ f =
      ∑ P ∈ irrUpTo m, ∑ j ∈ Icc 1 m, (P.natDegree : ℂ) * (if P ^ j ∣ f then lam χ ψ f else 0) := by
    intro f hf
    obtain ⟨hm, hd⟩ := mem_monics.1 hf
    have hv := vonMangoldt hm (le_of_eq hd)
    have hv' : ((f.natDegree : ℕ) : ℂ) = ∑ P ∈ irrUpTo m, ∑ j ∈ Icc 1 m,
        (if P ^ j ∣ f then (P.natDegree : ℂ) else 0) := by
      rw [← hv]; push_cast; rfl
    rw [hv', sum_mul]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1, sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_lam_dvd χ ψ (mem_irrUpTo.1 hP).1, avals]
  split_ifs <;> simp

/-- `B(k) = Σ_{P irreducible monic, j ≥ 1, j deg P = k} deg P · λ(P)ʲ`. -/
def Bsum (k : ℕ) : ℂ := ∑ P ∈ irrUpTo k, ∑ j ∈ Icc 1 k, (if j * P.natDegree = k then (P.natDegree : ℂ) * lam χ ψ P ^ j else 0)

/-- `B(k)` computed over any larger index set. -/
theorem Bsum_extend {k M : ℕ} (hkM : k ≤ M) :
    ∑ P ∈ irrUpTo M, ∑ j ∈ Icc 1 M, (if j * P.natDegree = k then (P.natDegree : ℂ) * lam χ ψ P ^ j else 0) = Bsum χ ψ k := by
  rw [Bsum]
  have inner : ∀ P ∈ irrUpTo M, ∑ j ∈ Icc 1 M, (if j * P.natDegree = k then (P.natDegree : ℂ) * lam χ ψ P ^ j else 0) =
      ∑ j ∈ Icc 1 k, (if j * P.natDegree = k then (P.natDegree : ℂ) * lam χ ψ P ^ j else 0) := by
    intro P hP
    obtain ⟨_, hi, _⟩ := mem_irrUpTo.1 hP
    have h1 : 1 ≤ P.natDegree := hi.natDegree_pos
    symm
    apply sum_subset
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro j hjM hj
      refine if_neg ?_
      simp only [mem_Icc, not_and, not_le] at hj hjM
      intro h
      have : k < j := hj hjM.1
      nlinarith
  rw [sum_congr rfl inner]
  symm
  apply sum_subset
  · intro P hP
    obtain ⟨hm, hi, hd⟩ := mem_irrUpTo.1 hP
    exact mem_irrUpTo.2 ⟨hm, hi, le_trans hd hkM⟩
  · intro P hPM hP
    obtain ⟨hm, hi, _⟩ := mem_irrUpTo.1 hPM
    have hdeg : k < P.natDegree := by
      by_contra h; exact hP (mem_irrUpTo.2 ⟨hm, hi, by omega⟩)
    refine sum_eq_zero fun j hj => if_neg ?_
    have : 1 ≤ j := (mem_Icc.1 hj).1
    nlinarith

/-- **The recursion**: `m a_m = B(m) + g · B(m − 1)` for `m ≥ 1`. -/
theorem newton_B (hψ : ψ ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * avals χ ψ m = Bsum χ ψ m + gaussSum χ ψ * Bsum χ ψ (m - 1) := by
  rw [newton, ← Bsum_extend χ ψ le_rfl, ← Bsum_extend χ ψ (Nat.sub_le m 1), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun P hP => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hav : ∀ k, avals χ ψ k = if k = 0 then 1 else if k = 1 then gaussSum χ ψ else 0 :=
    fun k => sum_lam_monics χ ψ hψ k
  by_cases h1 : j * P.natDegree = m
  · rw [if_pos (le_of_eq h1), if_pos h1, if_neg (by omega), h1, Nat.sub_self, hav]; simp
  by_cases h2 : j * P.natDegree = m - 1
  · rw [if_pos (by omega), if_neg h1, if_pos h2, hav, if_neg (by omega), if_pos (by omega)]; ring
  rw [if_neg h1, if_neg h2]
  split_ifs with h3
  · rw [hav, if_neg (by omega), if_neg (by omega)]; simp
  · simp

/-- **`B(n) = (−1)^{n+1} g(χ, ψ)ⁿ`** for `n ≥ 1`. -/
theorem Bsum_eq (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) : Bsum χ ψ n = (-1) ^ (n + 1) * gaussSum χ ψ ^ n := by
  have hav : ∀ k, avals χ ψ k = if k = 0 then 1 else if k = 1 then gaussSum χ ψ else 0 :=
    fun k => sum_lam_monics χ ψ hψ k
  have hB0 : Bsum χ ψ 0 = 0 := by
    rw [Bsum]; simp
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := newton_B χ ψ hψ (m := 1) le_rfl
      rw [hav, Nat.sub_self, hB0] at this
      simp at this
      rw [← this]; ring
    · have := newton_B χ ψ hψ (m := k + 1) (by omega)
      rw [hav, if_neg (by omega), if_neg (by omega), mul_zero, Nat.add_sub_cancel, ih hk] at this
      linear_combination -this

/-! ## The field side: grouping `E` by minimal polynomials -/

section Field

open scoped IntermediateField

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]

/-- `χ(N x) ψ(Tr x) = λ(minpoly x)^{[E : F(x)]}`. -/
theorem norm_trace_eq (x : E) :
    χ (Algebra.norm F x) * ψ (Algebra.trace F E x) = lam χ ψ (minpoly F x) ^ Module.finrank F⟮x⟯ E := by
  have hx : IsIntegral F x := .of_finite F x
  rw [Algebra.norm_eq_norm_adjoin F x, trace_eq_finrank_mul_minpoly_nextCoeff F x]
  have hn : Algebra.norm F (IntermediateField.AdjoinSimple.gen F x) =
      (-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hx)
    rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_dim,
      IntermediateField.minpoly_gen] at this
  rw [hn, map_pow, lam, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem card_E : Fintype.card E = Nat.card F ^ Module.finrank F E := by
  rw [Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank

/-- A monic irreducible `P` with `deg P ∣ [E : F]` splits in `E`. -/
theorem splits_of_dvd {P : F[X]} (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank F E) :
    Splits (P.map (algebraMap F E)) := by
  have hdvd : P ∣ X ^ (Nat.card F) ^ (Module.finrank F E) - X :=
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hd
  have hs := (FiniteField.isSplittingField_sub E F).splits
  rw [card_E (F := F)] at hs
  refine hs.of_dvd ?_ (Polynomial.map_dvd _ hdvd)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, ← card_E (F := F)]
  exact FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card

/-- The elements with minimal polynomial `P` are its `deg P` roots in `E`. -/
theorem card_fibre {P : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank F E) :
    (univ.filter fun x : E => minpoly F x = P).card = P.natDegree := by
  have hsplit := splits_of_dvd hi hd
  have hsep : P.Separable := PerfectField.separable_of_irreducible hi
  rw [← card_rootSet_eq_natDegree hsep hsplit, ← Set.toFinset_card]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, mem_rootSet, ne_eq, hm.ne_zero, not_false_eq_true,
    true_and]
  constructor
  · rintro rfl; exact minpoly.aeval F x
  · intro h; exact (minpoly.eq_of_irreducible_of_monic hi h hm).symm

theorem minpoly_mem (x : E) : minpoly F x ∈ (irrUpTo (Module.finrank F E)).filter
    (fun P => P.natDegree ∣ Module.finrank F E) := by
  have hx : IsIntegral F x := .of_finite F x
  have hdvd : (minpoly F x).natDegree ∣ Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank hx, ← Module.finrank_mul_finrank F F⟮x⟯ E]
    exact dvd_mul_right _ _
  refine mem_filter.2 ⟨mem_irrUpTo.2 ⟨minpoly.monic hx, minpoly.irreducible hx, Nat.le_of_dvd Module.finrank_pos hdvd⟩,
    hdvd⟩

/-- **Grouping by minimal polynomial**: `Σ_x G(minpoly x) = Σ_{P irreducible monic, deg P ∣ n} deg P · G(P)`. -/
theorem sum_minpoly (G : F[X] → ℂ) :
    ∑ x : E, G (minpoly F x) = ∑ P ∈ irrUpTo (Module.finrank F E),
      (if P.natDegree ∣ Module.finrank F E then (P.natDegree : ℂ) * G P else 0) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => minpoly_mem (F := F) x), ← sum_filter]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨hPm, hPd⟩ := mem_filter.1 hP
  obtain ⟨hm, hi, _⟩ := mem_irrUpTo.1 hPm
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, card_fibre hm hi hPd, nsmul_eq_mul]

/-- **The Hasse–Davenport lift**: `Σ_{x ∈ E} χ(N x) ψ(Tr x) = (−1)^{n+1} g(χ, ψ)ⁿ` for `[E : F] = n`, `ψ ≠ 1`. -/
theorem hasse_davenport (hψ : ψ ≠ 1) :
    ∑ x : E, χ (Algebra.norm F x) * ψ (Algebra.trace F E x) =
      (-1) ^ (Module.finrank F E + 1) * gaussSum χ ψ ^ Module.finrank F E := by
  set n := Module.finrank F E with hn
  have hn1 : 1 ≤ n := Module.finrank_pos
  have e1 : ∀ x : E, χ (Algebra.norm F x) * ψ (Algebra.trace F E x) =
      (fun P : F[X] => lam χ ψ P ^ (n / P.natDegree)) (minpoly F x) := by
    intro x
    have hx : IsIntegral F x := .of_finite F x
    rw [norm_trace_eq]
    simp only
    congr 1
    have := Module.finrank_mul_finrank F F⟮x⟯ E
    rw [IntermediateField.adjoin.finrank hx] at this
    rw [hn, ← this, Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]
  rw [Fintype.sum_congr _ _ e1, sum_minpoly (fun P : F[X] => lam χ ψ P ^ (n / P.natDegree)), ← Bsum_eq χ ψ hψ hn1, Bsum]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨_, hi, hd⟩ := mem_irrUpTo.1 hP
  have h1 : 1 ≤ P.natDegree := hi.natDegree_pos
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    rw [← hn] at hk
    rw [Finset.sum_eq_single k]
    · rw [if_pos (by rw [hk]; ring), hk, Nat.mul_div_cancel_left _ (by omega)]
    · intro j _ hj; rw [if_neg]; intro h; apply hj; rw [hk] at h
      exact Nat.eq_of_mul_eq_mul_left (show 0 < P.natDegree by omega) (by rw [mul_comm j] at h; exact h)
    · intro hk'; exfalso; apply hk'; rw [mem_Icc]
      constructor
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hk] at hn1; simp at hn1
        · exact hk0
      · rw [hk]; exact Nat.le_mul_of_pos_left k (by omega)
  · rw [← hn] at hdvd
    symm; refine sum_eq_zero fun j _ => if_neg ?_
    intro h; exact hdvd ⟨j, by rw [← h]; ring⟩

end Field

end RH.TwinPrime.HD
