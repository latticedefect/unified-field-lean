import Mathlib

/-!
# The orbit count as series: the octad count and its powers of 2

Tom, 2026-12-25: "prove the shell counts 2-adic route too". The power series half of the lattice route to Kolberg's
congruences (`RH.ShellTwoAdic.Tower`). Only Mathlib is imported; the lattice is joined in `Sheets`.

Writing `E = Σ_{j even} X^{j²}`, `O = Σ_{j odd} X^{j²}` (`fullSq 0`, `fullSq 1`, the tree's `RH.PlaneJoins.clsPS`), the
vectors of Construction A are counted by `W_C(E, O)` (`RH.PlaneJoins.ncard_constrA`). The orbits of the symmetries of a
shell become identities of series:

* **sign changes** (`fullSq_zero`, `fullSq_one`, from `card_full`): `E = 1 + 2A` and `O = 2O′`, with `A = posSq 0`,
  `O′ = posSq 1` the positive coordinates;
* **pairs of coordinates swapped** (Frobenius, `sq_eq_expand`): `f² = f(X²) + 2g` for every `f ∈ ℤ⟦X⟧`, and so
  `f⁴ ≡ f(X²)² (mod 4)`, `f⁸ ≡ f(X²)⁴ (mod 8)`, `f⁸ ≡ f(X⁸) (mod 2)` (`pow_four_eq`, `pow_eight_eq`, `pow_eight_eq_expand`);
* **residues of squares** (`SuppRes`, `suppA`, `suppOh`, `suppP`): `A` lives on exponents `≡ 0, 4, 16 (mod 32)`, `O′` and
  `P = Σ_{j ≡ 1 (4)} X^{j²}` on `≡ 1 (mod 8)`; sums of exponents add residues (`SuppRes.mul`, `.pow`, `.expandP`).

**The octad count** `octad n = C(n) = coeff_{4n}(E¹⁶ O′⁸)` (the vectors of norm `4n` odd exactly on one octad, positive
there). With `(1 + 2A)¹⁶ = 1 + 32(A − A² + 4A³ − 2A⁴) + 2⁸K` (`one_add_two_pow_sixteen`) and `c_j = coeff_{4n}(Aʲ O′⁸)`
(`octC`), `C = c₀ + 32(c₁ − c₂ + 4c₃ − 2c₄) + 2⁸(…)` (`octad_eq`), and at odd `n`:

| | holds for | reason |
|---|---|---|
| `c₀ = 0` (`octC_zero`) | `n` odd | an octad-only vector has norm `≡ 0 (mod 8)` |
| `2 ∣ c₁ − c₂` (`octC_one_sub_two`) | `n ≡ 1, 5, 7 (mod 8)` | `4k² + 8a² ≢ 4n (mod 32)` |
| `8 ∣ c₁, c₂` (`octC_mod8`) | `n ≡ 1 (mod 4)` | four odd squares: `4k² + 2·(4 mod 8) ≢ 4n (mod 16)` |
| `4 ∣ c₄` (`octC_four`) | `n` odd | `A(X²)²O′(X²)⁴` lives on `0 (mod 8)` |
| `2 ∣ c₃` (`octC_three`) | `n ≡ 1 (mod 8)` | `4l² + 8k² + 8a² ≢ 4n (mod 32)` |

so **`2⁵, 2⁶, 2⁷, 2⁸ ∣ C(n)`** on the odd `n`, on `n ≡ 1, 5, 7 (8)`, on `n ≡ 1 (4)`, on `n ≡ 1 (8)` (`octad_dvd_32`,
`octad_dvd_64`, `octad_dvd_128`, `octad_dvd_256`; checked against the numbers for `n ≤ 425`, where each is attained).

**The two Leech sheets, as series.** `quarter_dvd_eight`: `8 ∣ coeff_{16n}(P²⁴)` for every `n` (the representatives of the
odd sheet). `sheet0Series`: `coeff_{4n}(759E¹⁶O⁸ + 2576E¹²O¹² + 759E⁸O¹⁶ + O²⁴) = 2(759·2⁷ C(n) + 2¹⁵(…))`.
-/

set_option autoImplicit false

namespace RH.ShellTwoAdic

open PowerSeries

/-! ## 1. Numerals and congruences of series -/

theorem ofNat_eq_C (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m : PowerSeries ℤ) = C (OfNat.ofNat m : ℤ) :=
  (map_ofNat C m).symm

theorem coeff_ofNat_mul (m : ℕ) [m.AtLeastTwo] (N : ℕ) (f : PowerSeries ℤ) :
    coeff N ((no_index (OfNat.ofNat m : PowerSeries ℤ)) * f) = (OfNat.ofNat m : ℤ) * coeff N f := by
  rw [ofNat_eq_C, coeff_C_mul]

/-- A series whose coefficients are all divisible by `m` is `m` times a series. -/
theorem exists_eq_C_mul (m : ℤ) (f : PowerSeries ℤ) (h : ∀ N, m ∣ coeff N f) :
    ∃ g : PowerSeries ℤ, f = C m * g := by
  refine ⟨mk fun N => coeff N f / m, ?_⟩
  ext N
  rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (h N)]

/-! ## 2. Frobenius: `f² ≡ f(X²) (mod 2)` -/

/-- **Frobenius mod 2**: `f² = f(X²) + 2g`. The pairs of coordinates swapped in a vector count, as a series. -/
theorem sq_eq_expand (f : PowerSeries ℤ) : ∃ g : PowerSeries ℤ, f ^ 2 = expand 2 two_ne_zero f + 2 * g := by
  have hbar : (PowerSeries.map (Int.castRingHom (ZMod 2)) f) ^ 2 =
      expand 2 two_ne_zero (PowerSeries.map (Int.castRingHom (ZMod 2)) f) := by
    have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero
      (f := PowerSeries.map (Int.castRingHom (ZMod 2)) f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
    exact h.symm
  have hd : ∀ N, (2 : ℤ) ∣ coeff N (f ^ 2 - expand 2 two_ne_zero f) := by
    intro N
    have h := congrArg (coeff N) (show PowerSeries.map (Int.castRingHom (ZMod 2)) (f ^ 2 - expand 2 two_ne_zero f) = 0 by
      rw [map_sub, map_pow, map_expand, hbar, sub_self])
    rw [coeff_map, map_zero] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
  obtain ⟨g, hg⟩ := exists_eq_C_mul 2 _ hd
  refine ⟨g, ?_⟩
  rw [ofNat_eq_C, ← hg]
  ring

/-- `f⁴ = f(X²)² + 4h`. -/
theorem pow_four_eq (f : PowerSeries ℤ) : ∃ h : PowerSeries ℤ, f ^ 4 = (expand 2 two_ne_zero f) ^ 2 + 4 * h := by
  obtain ⟨g, hg⟩ := sq_eq_expand f
  exact ⟨expand 2 two_ne_zero f * g + g ^ 2, by rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, hg]; ring⟩

/-- `f⁸ = f(X²)⁴ + 8h`. -/
theorem pow_eight_eq (f : PowerSeries ℤ) : ∃ h : PowerSeries ℤ, f ^ 8 = (expand 2 two_ne_zero f) ^ 4 + 8 * h := by
  obtain ⟨g, hg⟩ := sq_eq_expand f
  set e := expand 2 two_ne_zero f
  exact ⟨e ^ 3 * g + 3 * e ^ 2 * g ^ 2 + 4 * e * g ^ 3 + 2 * g ^ 4, by
    rw [show f ^ 8 = (f ^ 2) ^ 4 by ring, hg]; ring⟩

/-- `f⁸ = f(X⁸) + 2h`. -/
theorem pow_eight_eq_expand (f : PowerSeries ℤ) :
    ∃ h : PowerSeries ℤ, f ^ 8 = expand 8 (by norm_num) f + 2 * h := by
  obtain ⟨g1, h1⟩ := sq_eq_expand f
  obtain ⟨g2, h2⟩ := sq_eq_expand (expand 2 two_ne_zero f)
  obtain ⟨g3, h3⟩ := sq_eq_expand (expand 2 two_ne_zero (expand 2 two_ne_zero f))
  have e4 : expand 2 two_ne_zero (expand 2 two_ne_zero f) = expand 4 (by norm_num) f :=
    (expand_mul 2 two_ne_zero 2 two_ne_zero f).symm
  have e8 : expand 2 two_ne_zero (expand 4 (by norm_num) f) = expand 8 (by norm_num) f :=
    (expand_mul 2 two_ne_zero 4 (by norm_num) f).symm
  rw [e4, e8] at h3
  rw [e4] at h2
  set a := expand 2 two_ne_zero f
  set b := expand 4 (by norm_num : (4 : ℕ) ≠ 0) f
  refine ⟨g3 + 2 * b * (2 * a * g1 + 2 * g1 ^ 2 + g2) + 2 * (2 * a * g1 + 2 * g1 ^ 2 + g2) ^ 2, ?_⟩
  have hf4 : f ^ 4 = b + 2 * (2 * a * g1 + 2 * g1 ^ 2 + g2) := by
    rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, h1]
    linear_combination h2
  rw [show f ^ 8 = (f ^ 4) ^ 2 by ring, hf4]
  linear_combination h3

/-! ## 3. Exponents by residue -/

/-- The exponents of `f` with a nonzero coefficient have their residues mod `m` in `R`. -/
def SuppRes (m : ℕ) (R : Finset ℕ) (f : PowerSeries ℤ) : Prop := ∀ N, coeff N f ≠ 0 → N % m ∈ R

/-- The residues of sums. -/
def addRes (m : ℕ) (R S : Finset ℕ) : Finset ℕ := (R ×ˢ S).image fun p => (p.1 + p.2) % m

/-- The residues of sums of `k` terms. -/
def powRes (m : ℕ) (R : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => addRes m (powRes m R k) R

namespace SuppRes

variable {m : ℕ} {R S : Finset ℕ} {f g : PowerSeries ℤ}

theorem coeff_eq_zero (h : SuppRes m R f) {N : ℕ} (hN : N % m ∉ R) : coeff N f = 0 := by
  by_contra h0
  exact hN (h N h0)

theorem mono (h : SuppRes m R f) (hRS : R ⊆ S) : SuppRes m S f := fun N hN => hRS (h N hN)

theorem add (hf : SuppRes m R f) (hg : SuppRes m S g) : SuppRes m (R ∪ S) (f + g) := by
  intro N hN
  rw [map_add] at hN
  by_cases h1 : coeff N f = 0
  · rw [h1, zero_add] at hN
    exact Finset.mem_union_right _ (hg N hN)
  · exact Finset.mem_union_left _ (hf N h1)

theorem neg (hf : SuppRes m R f) : SuppRes m R (-f) := fun N hN => hf N (by rwa [map_neg, neg_ne_zero] at hN)

theorem sub (hf : SuppRes m R f) (hg : SuppRes m S g) : SuppRes m (R ∪ S) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : SuppRes m R f) (hg : SuppRes m S g) : SuppRes m (addRes m R S) (f * g) := by
  intro N hN
  rw [coeff_mul] at hN
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 : coeff p.1 f ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff p.2 g ≠ 0 := right_ne_zero_of_mul hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  refine Finset.mem_image.2 ⟨(p.1 % m, p.2 % m), Finset.mem_product.2 ⟨hf _ h1, hg _ h2⟩, ?_⟩
  simp only [Nat.mod_mod]
  rw [← hp, ← Nat.add_mod]

theorem one (m : ℕ) : SuppRes m {0} (1 : PowerSeries ℤ) := by
  intro N hN
  rw [coeff_one] at hN
  split_ifs at hN with h
  · subst h
    simp
  · exact absurd rfl hN

theorem pow (hf : SuppRes m R f) (k : ℕ) : SuppRes m (powRes m R k) (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact one m
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem expandP (hf : SuppRes m R f) (p : ℕ) (hp : p ≠ 0) :
    SuppRes (p * m) (R.image (p * ·)) (expand p hp f) := by
  intro N hN
  rw [coeff_expand] at hN
  split_ifs at hN with hd
  · obtain ⟨M, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)] at hN
    exact Finset.mem_image.2 ⟨M % m, hf M hN, (Nat.mul_mod_mul_left p M m).symm⟩
  · exact absurd rfl hN

theorem reduce (hf : SuppRes m R f) {d : ℕ} (hd : d ∣ m) : SuppRes d (R.image (· % d)) f :=
  fun N hN => Finset.mem_image.2 ⟨N % m, hf N hN, Nat.mod_mod_of_dvd N hd⟩

end SuppRes

/-! ## 4. The series of squares -/

/-- `Σ_{j ≡ a (2)} X^{j²}` over all integers `j`: the tree's `RH.PlaneJoins.clsPS a`, so `fullSq 0 = E` (the even
coordinates) and `fullSq 1 = O` (the odd ones). -/
noncomputable def fullSq (a : ZMod 2) : PowerSeries ℤ :=
  mk fun N => (((Finset.Icc (-(N : ℤ)) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N).card : ℤ)

/-- `Σ_{j ≥ 1, j ≡ a (2)} X^{j²}`: `A = posSq 0` (the nonzero even coordinates, one sign) and `O′ = posSq 1` (the odd
coordinates, one sign). -/
noncomputable def posSq (a : ZMod 2) : PowerSeries ℤ :=
  mk fun N => (((Finset.Icc (1 : ℤ) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N).card : ℤ)

/-- `P = Σ_{j ≡ 1 (4)} X^{j²}`: one coordinate of a representative of the odd Leech sheet. -/
noncomputable def quarterSq : PowerSeries ℤ :=
  mk fun N => (((Finset.Icc (-(N : ℤ)) N).filter fun j : ℤ => j % 4 = 1 ∧ j * j = N).card : ℤ)

theorem abs_le_of_mul_self {j : ℤ} {N : ℕ} (h : j * j = N) : -(N : ℤ) ≤ j ∧ j ≤ N := by
  constructor <;> nlinarith [Int.le_self_sq j, Int.le_self_sq (-j)]

/-- **Signs**: the integers `j ≡ a (2)` with `j² = N` are `0` (only for `a = 0`, `N = 0`) and `±j` for `j ≥ 1`. -/
theorem card_full (N : ℕ) (a : ZMod 2) :
    (((Finset.Icc (-(N : ℤ)) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N).card : ℤ) =
      (if a = 0 ∧ N = 0 then 1 else 0) +
        2 * (((Finset.Icc (1 : ℤ) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N).card : ℤ) := by
  set s := (Finset.Icc (-(N : ℤ)) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N
  set P := (Finset.Icc (1 : ℤ) N).filter fun j : ℤ => (j : ZMod 2) = a ∧ j * j = N
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun j : ℤ => 0 < j)
  have h2 := Finset.card_filter_add_card_filter_not (s := s.filter fun j : ℤ => ¬ 0 < j)
    (fun j : ℤ => j < 0)
  have hpos : s.filter (fun j : ℤ => 0 < j) = P := by
    ext j
    simp only [s, P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3, h4⟩, h5⟩
      exact ⟨⟨by omega, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨by omega, h2⟩, h3, h4⟩, by omega⟩
  have hneg : (s.filter fun j : ℤ => ¬ 0 < j).filter (fun j : ℤ => j < 0) = P.map (Equiv.neg ℤ).toEmbedding := by
    ext j
    simp only [s, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_map_equiv, Equiv.neg_symm, Equiv.neg_apply,
      Int.cast_neg, ZModModule.neg_eq_self, neg_mul_neg]
    constructor
    · rintro ⟨⟨⟨⟨h1, -⟩, h3, h4⟩, -⟩, h5⟩
      exact ⟨⟨by omega, by omega⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨⟨by omega, (abs_le_of_mul_self h4).2.trans' (by omega)⟩, h3, h4⟩, by omega⟩, by omega⟩
  have hzero : ((s.filter fun j : ℤ => ¬ 0 < j).filter fun j : ℤ => ¬ j < 0).card = if a = 0 ∧ N = 0 then 1 else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨0, Finset.ext fun j => ?_⟩
      simp only [s, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero, neg_zero]
      constructor
      · intro h
        omega
      · rintro rfl
        simp
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨⟨-, h3, h4⟩, h5⟩, h6⟩ := hj
      have hj0 : j = 0 := by omega
      subst hj0
      apply h
      refine ⟨by simpa using h3.symm, by simpa using h4.symm⟩
  rw [← h1, ← h2, hpos, hneg, hzero, Finset.card_map]
  push_cast
  ring

theorem fullSq_zero : fullSq 0 = 1 + 2 * posSq 0 := by
  ext N
  rw [map_add, coeff_ofNat_mul, fullSq, posSq, coeff_mk, coeff_mk, card_full, coeff_one]
  by_cases h : N = 0 <;> simp [h]

theorem fullSq_one : fullSq 1 = 2 * posSq 1 := by
  ext N
  rw [coeff_ofNat_mul, fullSq, posSq, coeff_mk, coeff_mk, card_full]
  simp

/-! ## 5. The residues of squares -/

theorem sq_emod_32_of_even {j : ℤ} (hj : (j : ZMod 2) = 0) : (j * j) % 32 = 0 ∨ (j * j) % 32 = 4 ∨ (j * j) % 32 = 16 := by
  have h2 : j % 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd j 2).1 hj
    omega
  rw [Int.mul_emod]
  have h0 : 0 ≤ j % 32 := Int.emod_nonneg _ (by norm_num)
  have h1 : j % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
  have h3 : j % 32 % 2 = 0 := by omega
  generalize j % 32 = r at h0 h1 h3 ⊢
  interval_cases r <;> omega

theorem sq_emod_8_of_odd {j : ℤ} (hj : j % 2 = 1) : (j * j) % 8 = 1 := by
  rw [Int.mul_emod]
  have h0 : 0 ≤ j % 8 := Int.emod_nonneg _ (by norm_num)
  have h1 : j % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have h3 : j % 8 % 2 = 1 := by omega
  generalize j % 8 = r at h0 h1 h3 ⊢
  interval_cases r <;> omega

/-- `A = Σ_{j even ≥ 2} X^{j²}` lives on exponents `≡ 0, 4, 16 (mod 32)`. -/
theorem suppA : SuppRes 32 {0, 4, 16} (posSq 0) := by
  intro N hN
  rw [posSq, coeff_mk, Nat.cast_ne_zero, Finset.card_ne_zero] at hN
  obtain ⟨j, hj⟩ := hN
  rw [Finset.mem_filter] at hj
  have h := sq_emod_32_of_even hj.2.1
  rw [hj.2.2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `O′ = Σ_{j odd ≥ 1} X^{j²}` lives on exponents `≡ 1 (mod 8)`. -/
theorem suppOh : SuppRes 8 {1} (posSq 1) := by
  intro N hN
  rw [posSq, coeff_mk, Nat.cast_ne_zero, Finset.card_ne_zero] at hN
  obtain ⟨j, hj⟩ := hN
  rw [Finset.mem_filter] at hj
  have hodd : j % 2 = 1 := by
    have := hj.2.1
    rw [ZMod.intCast_eq_one_iff_odd] at this
    exact Int.odd_iff.1 this
  have h := sq_emod_8_of_odd hodd
  rw [hj.2.2] at h
  simp only [Finset.mem_singleton]
  omega

/-- `P = Σ_{j ≡ 1 (4)} X^{j²}` lives on exponents `≡ 1 (mod 8)`. -/
theorem suppP : SuppRes 8 {1} quarterSq := by
  intro N hN
  rw [quarterSq, coeff_mk, Nat.cast_ne_zero, Finset.card_ne_zero] at hN
  obtain ⟨j, hj⟩ := hN
  rw [Finset.mem_filter] at hj
  have h := sq_emod_8_of_odd (by omega : j % 2 = 1)
  rw [hj.2.2] at h
  simp only [Finset.mem_singleton]
  omega

/-! ## 6. The octad count and its binomial terms -/

/-- **The octad count** `C(n) = coeff_{4n}(E¹⁶ O′⁸)`: the vectors of `ℤ²⁴` of norm `4n` odd exactly on a fixed set of 8
coordinates, positive there (one of the `2⁸` sign choices on the octad). -/
noncomputable def octad (n : ℕ) : ℤ := coeff (4 * n) (fullSq 0 ^ 16 * posSq 1 ^ 8)

/-- `c_j(n) = coeff_{4n}(Aʲ O′⁸)`: `j` of the 16 even coordinates nonzero and positive. -/
noncomputable def octC (j n : ℕ) : ℤ := coeff (4 * n) (posSq 0 ^ j * posSq 1 ^ 8)

/-- The remainder `K(A)` of `(1 + 2A)¹⁶` past `2⁸`. -/
noncomputable def octK (A : PowerSeries ℤ) : PowerSeries ℤ :=
  2 * A ^ 2 + 17 * A ^ 3 + 114 * A ^ 4 + 546 * A ^ 5 + 2002 * A ^ 6 + 5720 * A ^ 7 + 12870 * A ^ 8 + 22880 * A ^ 9 +
    32032 * A ^ 10 + 34944 * A ^ 11 + 29120 * A ^ 12 + 17920 * A ^ 13 + 7680 * A ^ 14 + 2048 * A ^ 15 + 256 * A ^ 16

/-- **The 16 even coordinates of an octad vector**: `(1 + 2A)¹⁶ = 1 + 32(A − A² + 4A³ − 2A⁴) + 2⁸ K(A)`. -/
theorem one_add_two_pow_sixteen (A : PowerSeries ℤ) :
    (1 + 2 * A) ^ 16 = 1 + 32 * (A - A ^ 2 + 4 * A ^ 3 - 2 * A ^ 4) + 256 * octK A := by
  unfold octK
  ring

theorem octad_eq (n : ℕ) : octad n = octC 0 n + 32 * (octC 1 n - octC 2 n + 4 * octC 3 n - 2 * octC 4 n) +
    256 * coeff (4 * n) (octK (posSq 0) * posSq 1 ^ 8) := by
  have h : fullSq 0 ^ 16 * posSq 1 ^ 8 = posSq 0 ^ 0 * posSq 1 ^ 8 + 32 * (posSq 0 ^ 1 * posSq 1 ^ 8) -
      32 * (posSq 0 ^ 2 * posSq 1 ^ 8) + 128 * (posSq 0 ^ 3 * posSq 1 ^ 8) - 64 * (posSq 0 ^ 4 * posSq 1 ^ 8) +
      256 * (octK (posSq 0) * posSq 1 ^ 8) := by
    rw [fullSq_zero, one_add_two_pow_sixteen]
    ring
  rw [octad, h]
  simp only [map_add, map_sub, coeff_ofNat_mul, octC]
  ring

/-- `c₀ = 0` at odd `n`: a vector supported on the octad alone has norm `≡ 0 (mod 8)`, never `4n`. -/
theorem octC_zero {n : ℕ} (hn : n % 2 = 1) : octC 0 n = 0 := by
  rw [octC, pow_zero, one_mul]
  refine (suppOh.pow 8).coeff_eq_zero ?_
  have h : (4 * n) % 8 = 4 := by omega
  rw [h]
  decide

theorem suppE2 : SuppRes 32 {0, 8} (expand 2 two_ne_zero (posSq 0)) :=
  ((suppA.expandP 2 two_ne_zero).reduce (by norm_num)).mono (by decide)

theorem suppE8 : SuppRes 32 {8} (expand 8 (by norm_num) (posSq 1)) :=
  ((suppOh.expandP 8 (by norm_num)).reduce (by norm_num)).mono (by decide)

theorem suppF : SuppRes 16 {2} (expand 2 two_ne_zero (posSq 1)) :=
  (suppOh.expandP 2 two_ne_zero).mono (by decide)

/-- `c₁ ≡ c₂ (mod 2)` off the class `3 (mod 8)`: `A² ≡ A(X²)`, `O′⁸ ≡ O′(X⁸)`, and `4k² + 8a²` and `8k² + 8a²` miss `4n`. -/
theorem octC_one_sub_two {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) : (2 : ℤ) ∣ octC 1 n - octC 2 n := by
  obtain ⟨a, ha⟩ := sq_eq_expand (posSq 0)
  obtain ⟨b, hb⟩ := pow_eight_eq_expand (posSq 1)
  have hz : coeff (4 * n) ((posSq 0 - expand 2 two_ne_zero (posSq 0)) * expand 8 (by norm_num) (posSq 1)) = 0 := by
    refine ((suppA.sub suppE2).mul suppE8).coeff_eq_zero ?_
    have : (4 * n) % 32 = 4 ∨ (4 * n) % 32 = 20 ∨ (4 * n) % 32 = 28 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hid : posSq 0 ^ 1 * posSq 1 ^ 8 - posSq 0 ^ 2 * posSq 1 ^ 8 =
      (posSq 0 - expand 2 two_ne_zero (posSq 0)) * expand 8 (by norm_num) (posSq 1) +
        2 * ((posSq 0 - expand 2 two_ne_zero (posSq 0)) * b - a * expand 8 (by norm_num) (posSq 1) - 2 * a * b) := by
    rw [ha, hb]
    ring
  refine ⟨coeff (4 * n) ((posSq 0 - expand 2 two_ne_zero (posSq 0)) * b - a * expand 8 (by norm_num) (posSq 1) -
    2 * a * b), ?_⟩
  rw [octC, octC, ← map_sub, hid, map_add, hz, coeff_ofNat_mul, zero_add]

/-- `8 ∣ c₁, c₂` on `n ≡ 1 (mod 4)`: `O′⁸ ≡ O′(X²)⁴ (mod 8)`, and `4k² + 2(a² + b² + c² + d²)` (four odd squares) misses
`4n`. -/
theorem octC_mod8 {j n : ℕ} (hj : j = 1 ∨ j = 2) (hn : n % 4 = 1) : (8 : ℤ) ∣ octC j n := by
  obtain ⟨h, hh⟩ := pow_eight_eq (posSq 1)
  have hA : SuppRes 16 {0, 4} (posSq 0) := (suppA.reduce (by norm_num)).mono (by decide)
  have hz : coeff (4 * n) (posSq 0 ^ j * expand 2 two_ne_zero (posSq 1) ^ 4) = 0 := by
    refine ((hA.pow j).mul (suppF.pow 4)).coeff_eq_zero ?_
    have h4 : (4 * n) % 16 = 4 := by omega
    rw [h4]
    rcases hj with rfl | rfl <;> decide
  refine ⟨coeff (4 * n) (posSq 0 ^ j * h), ?_⟩
  rw [octC, hh, mul_add, map_add, hz, zero_add, show posSq 0 ^ j * (8 * h) = 8 * (posSq 0 ^ j * h) by ring,
    coeff_ofNat_mul]

/-- `4 ∣ c₄` at odd `n`: `A⁴ ≡ A(X²)² (mod 4)`, and its exponents and those of `O′(X²)⁴` are `≡ 0 (mod 8)`. -/
theorem octC_four {n : ℕ} (hn : n % 2 = 1) : (4 : ℤ) ∣ octC 4 n := by
  obtain ⟨h, hh⟩ := pow_eight_eq (posSq 1)
  obtain ⟨g, hg⟩ := pow_four_eq (posSq 0)
  have h2 : SuppRes 8 {0} (expand 2 two_ne_zero (posSq 0)) := (suppE2.reduce (by norm_num)).mono (by decide)
  have hF : SuppRes 8 {2} (expand 2 two_ne_zero (posSq 1)) := (suppF.reduce (by norm_num)).mono (by decide)
  have hz : coeff (4 * n) (expand 2 two_ne_zero (posSq 0) ^ 2 * expand 2 two_ne_zero (posSq 1) ^ 4) = 0 := by
    refine ((h2.pow 2).mul (hF.pow 4)).coeff_eq_zero ?_
    have h4 : (4 * n) % 8 = 4 := by omega
    rw [h4]
    decide
  refine ⟨coeff (4 * n) (2 * expand 2 two_ne_zero (posSq 0) ^ 2 * h + g * expand 2 two_ne_zero (posSq 1) ^ 4 +
    8 * g * h), ?_⟩
  have hid : posSq 0 ^ 4 * posSq 1 ^ 8 = expand 2 two_ne_zero (posSq 0) ^ 2 * expand 2 two_ne_zero (posSq 1) ^ 4 +
      4 * (2 * expand 2 two_ne_zero (posSq 0) ^ 2 * h + g * expand 2 two_ne_zero (posSq 1) ^ 4 + 8 * g * h) := by
    rw [hh, hg]
    ring
  rw [octC, hid, map_add, hz, zero_add, coeff_ofNat_mul]

/-- `2 ∣ c₃` on `n ≡ 1 (mod 8)`: `A³ ≡ A · A(X²)`, `O′⁸ ≡ O′(X⁸)`, and `4l² + 8k² + 8a²` misses `4n`. -/
theorem octC_three {n : ℕ} (hn : n % 8 = 1) : (2 : ℤ) ∣ octC 3 n := by
  obtain ⟨a, ha⟩ := sq_eq_expand (posSq 0)
  obtain ⟨b, hb⟩ := pow_eight_eq_expand (posSq 1)
  have hz : coeff (4 * n) (posSq 0 * expand 2 two_ne_zero (posSq 0) * expand 8 (by norm_num) (posSq 1)) = 0 := by
    refine ((suppA.mul suppE2).mul suppE8).coeff_eq_zero ?_
    have h4 : (4 * n) % 32 = 4 := by omega
    rw [h4]
    decide
  refine ⟨coeff (4 * n) (posSq 0 * expand 2 two_ne_zero (posSq 0) * b + a * posSq 0 * expand 8 (by norm_num) (posSq 1) +
    2 * a * posSq 0 * b), ?_⟩
  have hid : posSq 0 ^ 3 * posSq 1 ^ 8 = posSq 0 * expand 2 two_ne_zero (posSq 0) * expand 8 (by norm_num) (posSq 1) +
      2 * (posSq 0 * expand 2 two_ne_zero (posSq 0) * b + a * posSq 0 * expand 8 (by norm_num) (posSq 1) +
        2 * a * posSq 0 * b) := by
    rw [show posSq 0 ^ 3 = posSq 0 * posSq 0 ^ 2 by ring, ha, hb]
    ring
  rw [octC, hid, map_add, hz, zero_add, coeff_ofNat_mul]

/-! ## 7. The octad tower -/

/-- `2⁵ ∣ C(n)` at every odd `n`. -/
theorem octad_dvd_32 {n : ℕ} (hn : n % 2 = 1) : (32 : ℤ) ∣ octad n := by
  rw [octad_eq, octC_zero hn]
  exact ⟨octC 1 n - octC 2 n + 4 * octC 3 n - 2 * octC 4 n + 8 * coeff (4 * n) (octK (posSq 0) * posSq 1 ^ 8),
    by ring⟩

/-- `2⁶ ∣ C(n)` for `n ≡ 1, 5, 7 (mod 8)`. -/
theorem octad_dvd_64 {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) : (64 : ℤ) ∣ octad n := by
  have h0 := octC_zero (n := n) (by omega)
  have h12 := octC_one_sub_two hn
  rw [octad_eq, h0]
  omega

/-- `2⁷ ∣ C(n)` for `n ≡ 1 (mod 4)`. -/
theorem octad_dvd_128 {n : ℕ} (hn : n % 4 = 1) : (128 : ℤ) ∣ octad n := by
  have h0 := octC_zero (n := n) (by omega)
  have h1 := octC_mod8 (j := 1) (Or.inl rfl) hn
  have h2 := octC_mod8 (j := 2) (Or.inr rfl) hn
  have h4 := octC_four (n := n) (by omega)
  rw [octad_eq, h0]
  omega

/-- `2⁸ ∣ C(n)` for `n ≡ 1 (mod 8)`. -/
theorem octad_dvd_256 {n : ℕ} (hn : n % 8 = 1) : (256 : ℤ) ∣ octad n := by
  have h0 := octC_zero (n := n) (by omega)
  have h1 := octC_mod8 (j := 1) (Or.inl rfl) (n := n) (by omega)
  have h2 := octC_mod8 (j := 2) (Or.inr rfl) (n := n) (by omega)
  have h3 := octC_three hn
  have h4 := octC_four (n := n) (by omega)
  rw [octad_eq, h0]
  omega

/-! ## 8. The odd sheet's representatives, and the even sheet's series -/

/-- **`8 ∣ coeff_{16n}(P²⁴)`** for every `n`: `P⁸ ≡ P(X²)⁴ (mod 8)`, and twelve terms `2j²` (`j` odd) sum to `8 (mod 16)`,
never to `16n`. -/
theorem quarter_dvd_eight (n : ℕ) : (8 : ℤ) ∣ coeff (16 * n) (quarterSq ^ 24) := by
  obtain ⟨h, hh⟩ := pow_eight_eq quarterSq
  have hF : SuppRes 16 {2} (expand 2 two_ne_zero quarterSq) := (suppP.expandP 2 two_ne_zero).mono (by decide)
  have hz : coeff (16 * n) (expand 2 two_ne_zero quarterSq ^ 12) = 0 :=
    (hF.pow 12).coeff_eq_zero (by rw [Nat.mul_mod_right]; decide)
  have hid : quarterSq ^ 24 = expand 2 two_ne_zero quarterSq ^ 12 + 8 * (3 * expand 2 two_ne_zero quarterSq ^ 8 * h +
      24 * expand 2 two_ne_zero quarterSq ^ 4 * h ^ 2 + 64 * h ^ 3) := by
    rw [show quarterSq ^ 24 = (quarterSq ^ 8) ^ 3 by ring, hh]
    ring
  rw [hid, map_add, hz, zero_add, coeff_ofNat_mul]
  exact dvd_mul_right _ _

/-- **The even sheet's series**: with `O = 2O′`, the weight-8 words carry `2⁸ C(n)` and the others `2¹⁶`. -/
theorem sheet0Series (n : ℕ) :
    coeff (4 * n) (759 * (fullSq 0 ^ 16 * fullSq 1 ^ 8) + 2576 * (fullSq 0 ^ 12 * fullSq 1 ^ 12) +
      759 * (fullSq 0 ^ 8 * fullSq 1 ^ 16) + fullSq 1 ^ 24) =
    2 * (759 * 128 * octad n + 32768 * (161 * coeff (4 * n) (fullSq 0 ^ 12 * posSq 1 ^ 12) +
      759 * coeff (4 * n) (fullSq 0 ^ 8 * posSq 1 ^ 16) + 256 * coeff (4 * n) (posSq 1 ^ 24))) := by
  have h : 759 * (fullSq 0 ^ 16 * fullSq 1 ^ 8) + 2576 * (fullSq 0 ^ 12 * fullSq 1 ^ 12) +
      759 * (fullSq 0 ^ 8 * fullSq 1 ^ 16) + fullSq 1 ^ 24 =
      194304 * (fullSq 0 ^ 16 * posSq 1 ^ 8) + 10551296 * (fullSq 0 ^ 12 * posSq 1 ^ 12) +
        49741824 * (fullSq 0 ^ 8 * posSq 1 ^ 16) + 16777216 * posSq 1 ^ 24 := by
    rw [fullSq_one]
    ring
  rw [h]
  simp only [map_add, coeff_ofNat_mul, octad]
  ring

end RH.ShellTwoAdic

#print axioms RH.ShellTwoAdic.ofNat_eq_C
#print axioms RH.ShellTwoAdic.coeff_ofNat_mul
#print axioms RH.ShellTwoAdic.exists_eq_C_mul
#print axioms RH.ShellTwoAdic.sq_eq_expand
#print axioms RH.ShellTwoAdic.pow_four_eq
#print axioms RH.ShellTwoAdic.pow_eight_eq
#print axioms RH.ShellTwoAdic.pow_eight_eq_expand
#print axioms RH.ShellTwoAdic.SuppRes.mul
#print axioms RH.ShellTwoAdic.SuppRes.pow
#print axioms RH.ShellTwoAdic.SuppRes.expandP
#print axioms RH.ShellTwoAdic.card_full
#print axioms RH.ShellTwoAdic.fullSq_zero
#print axioms RH.ShellTwoAdic.fullSq_one
#print axioms RH.ShellTwoAdic.suppA
#print axioms RH.ShellTwoAdic.suppOh
#print axioms RH.ShellTwoAdic.suppP
#print axioms RH.ShellTwoAdic.one_add_two_pow_sixteen
#print axioms RH.ShellTwoAdic.octad_eq
#print axioms RH.ShellTwoAdic.octC_zero
#print axioms RH.ShellTwoAdic.octC_one_sub_two
#print axioms RH.ShellTwoAdic.octC_mod8
#print axioms RH.ShellTwoAdic.octC_four
#print axioms RH.ShellTwoAdic.octC_three
#print axioms RH.ShellTwoAdic.octad_dvd_32
#print axioms RH.ShellTwoAdic.octad_dvd_64
#print axioms RH.ShellTwoAdic.octad_dvd_128
#print axioms RH.ShellTwoAdic.octad_dvd_256
#print axioms RH.ShellTwoAdic.quarter_dvd_eight
#print axioms RH.ShellTwoAdic.sheet0Series
