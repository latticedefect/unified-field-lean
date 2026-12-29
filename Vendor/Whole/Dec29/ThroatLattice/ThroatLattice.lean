import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Nov01.Throat

/-!
# The throat of rank `n` summed over the lattice of a code of length `n`: the rank is the length

Tom, 2026-12-29: "join the throat rank to the E8 and Golay codes".

**The throat of rank `n`** is the overlap of the `n`-dimensional Gaussian `ξₙ(u) = ∏ ξ(uᵢ)` with its dilate: `∫_{ℝⁿ} (U_a ξₙ)(U_b ξₙ) =
(1/√cosh(a − b))ⁿ` (`RH.Thesis.Throat.throatN_pair_vendored`). Its rank is the dimension of the space the Gaussian lives in (`RH.JacobiThroat`,
`ThroatN.lean`: integers, Gaussian integers, Hurwitz quaternions, octavians at `n = 1, 2, 4, 8`).

**The lattice of a code of length `n`** lives in the same `ℝⁿ`: Construction A, the integer vectors `v` whose reduction mod 2 is a codeword,
placed at `v/√2` so that the norm is `½ v · v` (`RH.OpenAIERH.Tensor.constrA`; for the `E₈` code it is `E₈`, `constructionA_e8`).

Here the throat's integrand is summed over that lattice instead of integrated over `ℝⁿ`:

* **`hasSum_pi_prod`**: a sum over `Fin n → β` of a product of nonnegative summable factors is the product of the sums.
* **`constrA_hasSum`** (Broué and Enguehard's theta formula, in product form): for any code with independent generators and any nonnegative
  summable `p` on `ℤ`, the sum over the Construction A lattice of `∏ᵢ p(vᵢ)` is the code's weight enumerator `wEnum` evaluated at the even sum
  `Q₀ = Σ_{m even} p(m)` and the odd sum `Q₁ = Σ_{m odd} p(m)`.
* **`throat_lattice`**: the throat's integrand `(U_a ξₙ)(U_b ξₙ)`, summed over the code's lattice, is `wEnum C (Qₑ, Qₒ)`, with `Qₑ`, `Qₒ` the even and
  odd lattice sums of the one-dimensional integrand (`thrQ`); `throat_rank`: the integral over `ℝⁿ` is `(1/√cosh(a − b))ⁿ`, the same
  one-dimensional integrand to the power `n`.
* **`throat_Zn`** (the control, with `wEnum_one`): for the full code `F₂ⁿ`, whose lattice is `ℤⁿ`, the lattice throat is `(Qₑ + Qₒ)ⁿ`, the `n`-th
  power of the one-dimensional sum, as the integral is the `n`-th power of the one-dimensional integral.
* **`throat_e8`**: at rank 8 with the `E₈` code the lattice throat is `Qₑ⁸ + 14 Qₑ⁴ Qₒ⁴ + Qₒ⁸` and the integral is `(1/√cosh(a − b))⁸`.
  **`throat_golay`**: at rank 24 with the Golay code it is `Qₑ²⁴ + 759 Qₑ¹⁶Qₒ⁸ + 2576 Qₑ¹²Qₒ¹² + 759 Qₑ⁸Qₒ¹⁶ + Qₒ²⁴` and `(1/√cosh(a − b))²⁴`.

**What it says.** The throat's rank and the code's length are one number: the number of coordinates of the Gaussian. The throat integrates the
product of `n` one-dimensional overlaps over `ℝⁿ`; the code's lattice sums the same product over its points, and the sum is the code's weight
enumerator, of degree `n`, in the two parity sums of one coordinate: a code replaces the binomial expansion of `(Qₑ + Qₒ)ⁿ` by its weight
distribution, `1, 14, 1` for `E₈` and `1, 759, 2576, 759, 1` for Golay. At rank 8 the code is `E₈`'s and at rank 24 Golay's. At `a = b = 0` the
lattice sum is `2^{n/2}` times the lattice's theta series at `τ = 2i`.

**What is not here.** The theta series as a modular form (the tree has `Θ_{E₈} = E₄`, `thetaE8MF_eq_E4_vendored`) and the identification of
`Qₑ`, `Qₒ` with `θ₃(2τ)`, `θ₂(2τ)` at complex `τ`; the Leech lattice, which needs Leech's twist of the Golay lattice.

**Triviality check.** `hasSum_pi_prod` is Fubini for products; `constrA_hasSum` is the content: the lattice splits into the cosets of `2ℤⁿ` over
the codewords, and each coset sum factorizes. The throat statements are its specialisations, with the tree's integral beside them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatLattice

open Real Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.Thesis.Throat

/-! ## 1. Sums of products -/

/-- **A sum over `Fin n → β` of a product of nonnegative summable factors is the product of the sums.** -/
theorem hasSum_pi_prod {β : Type*} (n : ℕ) :
    ∀ (f : Fin n → β → ℝ) (s : Fin n → ℝ), (∀ i b, 0 ≤ f i b) → (∀ i, HasSum (f i) (s i)) →
      HasSum (fun v : Fin n → β => ∏ i, f i (v i)) (∏ i, s i) := by
  induction n with
  | zero =>
    intro f s _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))
  | succ n ih =>
    intro f s h0 hs
    set g : (Fin n → β) → ℝ := fun v => ∏ i : Fin n, f i.succ (v i) with hg
    have ih' : HasSum g (∏ i : Fin n, s i.succ) :=
      ih (fun i => f i.succ) (fun i => s i.succ) (fun i b => h0 _ b) (fun i => hs _)
    have hf0 : 0 ≤ f 0 := fun b => h0 0 b
    have hg0 : 0 ≤ g := fun v => Finset.prod_nonneg fun i _ => h0 _ _
    have hsum : Summable fun x : β × (Fin n → β) => f 0 x.1 * g x.2 :=
      Summable.mul_of_nonneg (hs 0).summable ih'.summable hf0 hg0
    have hm : HasSum (fun x : β × (Fin n → β) => f 0 x.1 * g x.2) (s 0 * ∏ i : Fin n, s i.succ) :=
      HasSum.mul (hs 0) ih' hsum
    let E : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ : Fin (n + 1) => β
    have e : ∀ x : β × (Fin n → β), (∏ i, f i (E x i)) = f 0 x.1 * g x.2 := fun x => by
      rw [Fin.prod_univ_succ]
      rfl
    rw [Fin.prod_univ_succ]
    refine E.hasSum_iff.1 ?_
    exact hm.congr_fun fun x => e x

/-! ## 2. Construction A -/

/-- The part of `p` on the residue class `b` mod 2. -/
def resPart (p : ℤ → ℝ) (b : ZMod 2) (m : ℤ) : ℝ := if ((m : ZMod 2) = b) then p m else 0

theorem resPart_nonneg {p : ℤ → ℝ} (hp : ∀ m, 0 ≤ p m) (b : ZMod 2) (m : ℤ) : 0 ≤ resPart p b m := by
  unfold resPart
  split_ifs
  · exact hp m
  · exact le_refl 0

theorem z2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

/-- **Broué and Enguehard's formula, in product form.** The sum over the Construction A lattice of a code of `∏ᵢ p(vᵢ)` is the code's weight
enumerator at the even and odd sums of `p`. -/
theorem constrA_hasSum {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2)) (hR : gen * R = 1)
    (p : ℤ → ℝ) (hp : ∀ m, 0 ≤ p m) {Q₀ Q₁ : ℝ} (h₀ : HasSum (resPart p 0) Q₀) (h₁ : HasSum (resPart p 1) Q₁) :
    HasSum (fun v : constrA gen => ∏ i, p ((v : Fin n → ℤ) i)) (wEnum gen Q₀ Q₁) := by
  have hinj := vecMul_injective gen R hR
  -- each coset of `2ℤⁿ` over a codeword
  have hcoset : ∀ a : Fin k → ZMod 2, HasSum (fun v : Fin n → ℤ => ∏ i, resPart p ((a ᵥ* gen) i) (v i))
      (∏ i, if (a ᵥ* gen) i = 0 then Q₀ else Q₁) := fun a =>
    hasSum_pi_prod n (fun i => resPart p ((a ᵥ* gen) i)) _ (fun i m => resPart_nonneg hp _ m) fun i => by
      rcases z2_cases ((a ᵥ* gen) i) with h | h
      · rw [h, if_pos rfl]; exact h₀
      · rw [h, if_neg (by decide)]; exact h₁
  have hall := hasSum_sum (s := (univ : Finset (Fin k → ZMod 2))) fun a _ => hcoset a
  have hind : HasSum (Set.indicator (constrA gen : Set (Fin n → ℤ)) fun v : Fin n → ℤ => ∏ i, p (v i)) (wEnum gen Q₀ Q₁) := by
    refine hall.congr_fun fun v => ?_
    -- pointwise: the sum over the coefficient vectors picks the coset of `v`
    have hprod : ∀ a : Fin k → ZMod 2, ∏ i, resPart p ((a ᵥ* gen) i) (v i) =
        if redN n v = a ᵥ* gen then ∏ i, p (v i) else 0 := fun a => by
      by_cases h : redN n v = a ᵥ* gen
      · rw [if_pos h]
        refine Finset.prod_congr rfl fun i _ => ?_
        have := congrFun h i
        simp only [resPart, redN_apply] at this ⊢
        rw [if_pos this]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, redN n v i ≠ (a ᵥ* gen) i := by
          by_contra hc
          push Not at hc
          exact h (funext hc)
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [resPart, redN_apply] at hi ⊢
        rw [if_neg hi]
    simp only [hprod]
    by_cases hv : v ∈ (constrA gen : Set (Fin n → ℤ))
    · rw [Set.indicator_of_mem hv]
      obtain ⟨a₀, ha₀⟩ := LinearMap.mem_range.1 (show redN n v ∈ rowCode gen from hv)
      rw [Matrix.vecMulLinear_apply] at ha₀
      rw [Finset.sum_eq_single a₀]
      · rw [if_pos ha₀.symm]
      · intro a _ ha
        rw [if_neg]
        intro h
        exact ha (hinj (by rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, ← h, ha₀]))
      · intro h
        exact absurd (Finset.mem_univ a₀) h
    · rw [Set.indicator_of_notMem hv]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      rw [if_neg]
      intro h
      exact hv (show redN n v ∈ rowCode gen from h ▸ LinearMap.mem_range.2 ⟨a, rfl⟩)
  exact (hasSum_subtype_iff_indicator (s := (constrA gen : Set (Fin n → ℤ))) (f := fun v : Fin n → ℤ => ∏ i, p (v i))).2 hind

/-! ## 3. The throat's integrand on the lattice -/

/-- The one-dimensional throat integrand `(U_a ξ)(U_b ξ)` at the lattice point `m/√2`. -/
def thr1 (a b : ℝ) (m : ℤ) : ℝ := dilate a xi ((m : ℝ) / √2) * dilate b xi ((m : ℝ) / √2)

theorem thr1_nonneg (a b : ℝ) (m : ℤ) : 0 ≤ thr1 a b m := by
  unfold thr1 dilate xi
  positivity

theorem thr1_eq (a b : ℝ) (m : ℤ) :
    thr1 a b m = (exp (a / 2) * 2 ^ (1 / 4 : ℝ)) * (exp (b / 2) * 2 ^ (1 / 4 : ℝ)) *
      exp (-(π * ((exp a ^ 2 + exp b ^ 2) / 2)) * (m : ℝ) ^ 2) := by
  unfold thr1 dilate xi
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : -π * (exp a * ((m : ℝ) / √2)) ^ 2 + -π * (exp b * ((m : ℝ) / √2)) ^ 2 =
      -(π * ((exp a ^ 2 + exp b ^ 2) / 2)) * (m : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, h2]; ring
  rw [← e1, exp_add]
  ring

/-- The Gaussian on `ℤ` is summable, from Jacobi's theta term at `τ = ic`. -/
theorem summable_gauss {c : ℝ} (hc : 0 < c) : Summable fun m : ℤ => exp (-(π * c) * (m : ℝ) ^ 2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * c)).2 (by simpa using hc)
  have e : ∀ m : ℤ, jacobiTheta₂_term m 0 (Complex.I * c) = ((exp (-(π * c) * (m : ℝ) ^ 2) : ℝ) : ℂ) := fun m => by
    rw [jacobiTheta₂_term, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [e] at h
  exact Complex.summable_ofReal.1 h

theorem summable_thr1 (a b : ℝ) : Summable (thr1 a b) := by
  have hc : 0 < (exp a ^ 2 + exp b ^ 2) / 2 := by positivity
  refine ((summable_gauss hc).mul_left ((exp (a / 2) * 2 ^ (1 / 4 : ℝ)) * (exp (b / 2) * 2 ^ (1 / 4 : ℝ)))).congr fun m => ?_
  rw [thr1_eq]

theorem summable_resPart (a b : ℝ) (e : ZMod 2) : Summable (resPart (thr1 a b) e) :=
  (summable_thr1 a b).of_nonneg_of_le (resPart_nonneg (thr1_nonneg a b) e) fun m => by
    unfold resPart
    split_ifs
    · exact le_refl _
    · exact thr1_nonneg a b m

/-- The even and odd lattice sums of the one-dimensional throat integrand. -/
def thrQ (a b : ℝ) (e : ZMod 2) : ℝ := ∑' m, resPart (thr1 a b) e m

/-- The throat's integrand on `ℝⁿ` at the lattice point `v/√2` is the product of the one-dimensional ones. -/
theorem dilateN_lattice {n : ℕ} (a b : ℝ) (v : Fin n → ℤ) :
    dilateN n a (fun i => (v i : ℝ) / √2) * dilateN n b (fun i => (v i : ℝ) / √2) = ∏ i, thr1 a b (v i) := by
  unfold dilateN thr1
  rw [← Finset.prod_mul_distrib]

/-- **The throat summed over the lattice of a code is the code's weight enumerator** in the even and odd sums of one coordinate. -/
theorem throat_lattice {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2)) (hR : gen * R = 1)
    (a b : ℝ) :
    HasSum (fun v : constrA gen => dilateN n a (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) * dilateN n b (fun i => ((v : Fin n → ℤ) i : ℝ) / √2))
      (wEnum gen (thrQ a b 0) (thrQ a b 1)) := by
  simp only [dilateN_lattice]
  exact constrA_hasSum gen R hR (thr1 a b) (thr1_nonneg a b) (summable_resPart a b 0).hasSum (summable_resPart a b 1).hasSum

/-- **The throat of rank `n`**, the same integrand integrated over `ℝⁿ`: `(1/√cosh(a − b))ⁿ` (the tree's `throatN_pair_vendored`). -/
theorem throat_rank (n : ℕ) (a b : ℝ) :
    ∫ u : Fin n → ℝ, dilateN n a u * dilateN n b u = (1 / √(cosh (a - b))) ^ n := throatN_pair_vendored n a b

/-- The full code `F₂ⁿ` (generator the identity) has enumerator `(x + y)ⁿ`. -/
theorem wEnum_one {R : Type} [CommRing R] (n : ℕ) (x y : R) :
    wEnum (1 : Matrix (Fin n) (Fin n) (ZMod 2)) x y = (x + y) ^ n := by
  unfold wEnum
  simp only [Matrix.vecMul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : ZMod 2) => if b = 0 then x else y)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) (fun b hb => absurd (z2_cases b) (by tauto))]
  simp

/-- **The control: the full code, whose lattice is `ℤⁿ`.** The lattice throat is `(Qₑ + Qₒ)ⁿ`, the `n`-th power of the one-dimensional lattice
sum, exactly as the integral is the `n`-th power of the one-dimensional integral. A code replaces the binomial expansion by its weight distribution. -/
theorem throat_Zn (n : ℕ) (a b : ℝ) :
    HasSum (fun v : constrA (1 : Matrix (Fin n) (Fin n) (ZMod 2)) =>
        dilateN n a (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) * dilateN n b (fun i => ((v : Fin n → ℤ) i : ℝ) / √2))
      ((thrQ a b 0 + thrQ a b 1) ^ n) ∧
    ∫ u : Fin n → ℝ, dilateN n a u * dilateN n b u = (1 / √(cosh (a - b))) ^ n := by
  refine ⟨?_, throat_rank n a b⟩
  have h := throat_lattice (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1 (Matrix.one_mul 1) a b
  rwa [wEnum_one] at h

/-! ## 4. Rank 8 and the `E₈` code, rank 24 and the Golay code -/

/-- **Rank 8, the `E₈` code**: the throat summed over `E₈` is `Qₑ⁸ + 14 Qₑ⁴ Qₒ⁴ + Qₒ⁸`; integrated over `ℝ⁸` it is `(1/√cosh(a − b))⁸`. -/
theorem throat_e8 (a b : ℝ) :
    HasSum (fun v : constrA hamGen => dilateN 8 a (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2) * dilateN 8 b (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2))
      (thrQ a b 0 ^ 8 + 14 * thrQ a b 0 ^ 4 * thrQ a b 1 ^ 4 + thrQ a b 1 ^ 8) ∧
    ∫ u : Fin 8 → ℝ, dilateN 8 a u * dilateN 8 b u = (1 / √(cosh (a - b))) ^ 8 := by
  refine ⟨?_, throat_rank 8 a b⟩
  have h := throat_lattice hamGen hamR ham_R a b
  rwa [wEnum_ham] at h

/-- **Rank 24, the Golay code**: the throat summed over the Golay lattice is the Golay weight enumerator in `Qₑ`, `Qₒ`; integrated over `ℝ²⁴` it is
`(1/√cosh(a − b))²⁴`. -/
theorem throat_golay (a b : ℝ) :
    HasSum (fun v : constrA golayGen => dilateN 24 a (fun i => ((v : Fin 24 → ℤ) i : ℝ) / √2) * dilateN 24 b (fun i => ((v : Fin 24 → ℤ) i : ℝ) / √2))
      (thrQ a b 0 ^ 24 + 759 * thrQ a b 0 ^ 16 * thrQ a b 1 ^ 8 + 2576 * thrQ a b 0 ^ 12 * thrQ a b 1 ^ 12 +
        759 * thrQ a b 0 ^ 8 * thrQ a b 1 ^ 16 + thrQ a b 1 ^ 24) ∧
    ∫ u : Fin 24 → ℝ, dilateN 24 a u * dilateN 24 b u = (1 / √(cosh (a - b))) ^ 24 := by
  refine ⟨?_, throat_rank 24 a b⟩
  have h := throat_lattice golayGen golayR golay_R a b
  rwa [wEnum_golay] at h

end RH.ThroatLattice

end
