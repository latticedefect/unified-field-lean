import Vendor.Whole.Dec29.ThroatLattice.ThroatLattice
import Vendor.Whole.Dec29.AmplituhedronCodes.Defects

/-!
# The defect on the throat's lattice: the code as the cells' rule, and four lattice points in one coset

Tom, 2026-12-29: "add the throat lattice to the amplituhedron page how does the defect affect the geometry".

The throat summed over the Construction A lattice of a code is the code's weight enumerator at the even and odd sums `Qₑ`, `Qₒ` of one coordinate
(`throat_lattice`). The cell defect of `Dec28/CellDefect` is the same enumerator at the cells' weights: a cell takes its two ways with weights
`x` and `1 − x` (`way`), a word of ways has weight `∏ way` (`word`), and four copies agree with chance `agree = Σ word⁴ / (Σ word)⁴`. The two are
one object at one place:

* **`throat_coset`**: the throat over one coset of `2ℤⁿ`, the integer vectors that reduce to the word `w`, is `∏ᵢ (Qₑ or Qₒ)` (`cosetWeight`).
* **`cosetWeight_eq_word`**: that is `Tⁿ · word x w`, with `T = Qₑ + Qₒ` and **`x = Qₑ/(Qₑ + Qₒ)`**: the throat's share of each coset is the weight
  of a word of ways at the place `x`.
* **`throat_rule`**: so the throat over the code's lattice is the throat over `ℤⁿ`, `Tⁿ` (`throat_Zn`), times `Σ_{codewords} word x c`.
  **`word_sum_one`**: summed over all words that is `1`. The code's lattice keeps the share of the `ℤⁿ` throat that equals the chance that `n`
  free cells at the place `x` obey the code.
* **`agree_cosets`**: the chance that four points of the lattice throat lie in one coset is the cells' `agree` at `x`.
  **`throat_e8_agree`**: on `E₈` it is at most `exp(−7 (m(1 − m))⁴)`, `m = min(x, 1 − x)` (`e8_cells_lose`). **`throat_golay_agree`**: on the Golay
  lattice at most `exp(−(21/2)(m(1 − m))⁸)` (`golay_cells_lose`).

**What it says.** Cutting `ℤⁿ` down to the code's lattice is imposing the code as the rule on `n` cells. The defect, four copies that do not agree,
becomes four lattice points in different cosets of `2ℤⁿ`, and the code's two disjoint moves (`E₈`) or its trio (Golay) bound how often they agree.
The throat's width sets the place: `x` is the share of the even integers in the one-coordinate sum `Σ_m e^{−π s m²/2}`, `s = e^{2a} + e^{2b}`. A
narrow throat puts almost all of its weight at the origin, so `x` is near `1` and the copies agree. A wide one spreads it over even and odd
alike, so `x` is near `½` and they disagree most.

**Triviality check.** `throat_coset` is `hasSum_pi_prod` on one coset, `cosetWeight_eq_word` is the factor `T` pulled out of each coordinate,
and `agree_cosets` is `agree`'s invariance under a positive factor. The content is that the throat's coset weights and the defect's word weights are
one function, so the defect bounds proved for cells apply to the lattice. The limits `x → 1` and `x → ½` are read off the sums, not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatLattice

open Real Matrix Finset Set RH.OpenAIERH.Tensor RH.CodeLadder RH.Thesis.Throat RH.CellDefect

/-- The throat's weight on the coset of `2ℤⁿ` over the word `w`. -/
def cosetWeight (a b : ℝ) {n : ℕ} (w : Fin n → ZMod 2) : ℝ := ∏ i, if w i = 0 then thrQ a b 0 else thrQ a b 1

/-- The place of the throat: the share of the even integers. -/
def throatPlace (a b : ℝ) : ℝ := thrQ a b 0 / (thrQ a b 0 + thrQ a b 1)

theorem thr1_pos (a b : ℝ) (m : ℤ) : 0 < thr1 a b m := by
  unfold thr1 dilate xi
  positivity

theorem thrQ_pos (a b : ℝ) (e : ZMod 2) : 0 < thrQ a b e := by
  unfold thrQ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((m : ZMod 2) = e) := ⟨(e.val : ℤ), by simp⟩
  refine (summable_resPart a b e).tsum_pos (resPart_nonneg (thr1_nonneg a b) e) m ?_
  simp only [resPart, hm, if_true]
  exact thr1_pos a b m

theorem throatPlace_mem (a b : ℝ) : 0 < throatPlace a b ∧ throatPlace a b < 1 := by
  have h0 := thrQ_pos a b 0
  have h1 := thrQ_pos a b 1
  unfold throatPlace
  exact ⟨div_pos h0 (by linarith), (div_lt_one (show (0 : ℝ) < thrQ a b 0 + thrQ a b 1 by linarith)).2 (by linarith)⟩

/-- **The throat over one coset of `2ℤⁿ`** is the product of the even or odd sums, coordinate by coordinate. -/
theorem throat_coset (a b : ℝ) {n : ℕ} (w : Fin n → ZMod 2) :
    HasSum (fun v : Fin n → ℤ => if redN n v = w then
        dilateN n a (fun i => (v i : ℝ) / √2) * dilateN n b (fun i => (v i : ℝ) / √2) else 0) (cosetWeight a b w) := by
  have h := hasSum_pi_prod n (fun i => resPart (thr1 a b) (w i)) (fun i => if w i = 0 then thrQ a b 0 else thrQ a b 1)
    (fun i m => resPart_nonneg (thr1_nonneg a b) _ m) fun i => by
      rcases bit (w i) with hw | hw
      · rw [hw, if_pos rfl]; exact (summable_resPart a b 0).hasSum
      · rw [hw, if_neg (by decide)]; exact (summable_resPart a b 1).hasSum
  refine h.congr_fun fun v => ?_
  by_cases hv : redN n v = w
  · rw [if_pos hv, dilateN_lattice]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun hv i
    simp only [resPart, redN_apply] at this ⊢
    rw [if_pos this]
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, redN n v i ≠ w i := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp only [resPart, redN_apply] at hi ⊢
    rw [if_neg hi]

/-- **The throat's share of a coset is the weight of a word of ways** at the place `x = Qₑ/(Qₑ + Qₒ)`. -/
theorem cosetWeight_eq_word (a b : ℝ) {n : ℕ} (w : Fin n → ZMod 2) :
    cosetWeight a b w = (thrQ a b 0 + thrQ a b 1) ^ n * word (fun _ : Fin n => throatPlace a b) w := by
  have hT : thrQ a b 0 + thrQ a b 1 ≠ 0 := (add_pos (thrQ_pos a b 0) (thrQ_pos a b 1)).ne'
  unfold cosetWeight word
  rw [← Fin.prod_const n (thrQ a b 0 + thrQ a b 1), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [way, throatPlace]
  split_ifs
  · field_simp
  · field_simp
    ring

/-- The words of ways have total weight one. -/
theorem word_sum_one {n : ℕ} (x : ℝ) : ∑ w : Fin n → ZMod 2, word (fun _ : Fin n => x) w = 1 := by
  unfold word
  rw [sum_moves (fun _ b => way x b)]
  have h : way x 0 + way x 1 = 1 := by
    have := way_add x 0
    simpa using this
  rw [Finset.prod_const, h, one_pow]

/-- **The code as the cells' rule.** The throat over the code's lattice is the throat over `ℤⁿ`, `(Qₑ + Qₒ)ⁿ`, times the weight of the codewords as
words of ways at the throat's place. -/
theorem throat_rule {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin k) (ZMod 2)) (hR : gen * R = 1) (a b : ℝ) :
    HasSum (fun v : constrA gen => dilateN n a (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) * dilateN n b (fun i => ((v : Fin n → ℤ) i : ℝ) / √2))
      ((thrQ a b 0 + thrQ a b 1) ^ n * ∑ c : Fin k → ZMod 2, word (fun _ : Fin n => throatPlace a b) (c ᵥ* gen)) := by
  have h := throat_lattice gen R hR a b
  have e : wEnum gen (thrQ a b 0) (thrQ a b 1) =
      (thrQ a b 0 + thrQ a b 1) ^ n * ∑ c : Fin k → ZMod 2, word (fun _ : Fin n => throatPlace a b) (c ᵥ* gen) := by
    unfold wEnum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => cosetWeight_eq_word a b (c ᵥ* gen)
  rwa [e] at h

theorem agree_mul {ι : Type*} [Fintype ι] (c : ℝ) (hc : c ≠ 0) (f : ι → ℝ) : agree (fun i => c * f i) = agree f := by
  unfold agree
  rw [← Finset.mul_sum]
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  have h4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  by_cases hs : ∑ i, f i = 0
  · simp [hs]
  · field_simp

/-- **Four points of the lattice throat in one coset**: their chance is the cells' `agree` at the throat's place. -/
theorem agree_cosets (a b : ℝ) {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype W] :
    agree (fun w : W => cosetWeight a b (w : Fin n → ZMod 2)) = agree (fun w : W => word (fun _ : Fin n => throatPlace a b) w) := by
  simp only [cosetWeight_eq_word]
  exact agree_mul _ (pow_ne_zero _ (add_pos (thrQ_pos a b 0) (thrQ_pos a b 1)).ne') _

theorem place_mem_Icc (a b : ℝ) :
    throatPlace a b ∈ Icc (min (throatPlace a b) (1 - throatPlace a b)) (1 - min (throatPlace a b) (1 - throatPlace a b)) := by
  constructor
  · exact min_le_left _ _
  · rcases le_total (throatPlace a b) (1 - throatPlace a b) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

theorem place_min_pos (a b : ℝ) : 0 < min (throatPlace a b) (1 - throatPlace a b) := by
  have h := throatPlace_mem a b
  exact lt_min h.1 (by linarith [h.2])

/-- **The defect on `E₈`'s throat**: four points of the throat over `E₈` lie in one coset of `2ℤ⁸` with chance at most `exp(−7 (m(1 − m))⁴)`,
`m = min(x, 1 − x)` at the throat's place `x`. -/
theorem throat_e8_agree [Fintype (rowCode hamGen)] (a b : ℝ) :
    agree (fun w : rowCode hamGen => cosetWeight a b (w : Fin 8 → ZMod 2)) ≤
      exp (-(7 * (min (throatPlace a b) (1 - throatPlace a b) * (1 - min (throatPlace a b) (1 - throatPlace a b))) ^ 4)) := by
  rw [agree_cosets]
  exact RH.AmplituhedronCodes.e8_cells_lose (place_min_pos a b) fun _ => place_mem_Icc a b

/-- **The defect on the Golay lattice's throat**: at most `exp(−(21/2)(m(1 − m))⁸)`. -/
theorem throat_golay_agree [Fintype (rowCode golayGen)] (a b : ℝ) :
    agree (fun w : rowCode golayGen => cosetWeight a b (w : Fin 24 → ZMod 2)) ≤
      exp (-(21 / 2 * (min (throatPlace a b) (1 - throatPlace a b) * (1 - min (throatPlace a b) (1 - throatPlace a b))) ^ 8)) := by
  rw [agree_cosets]
  exact RH.AmplituhedronCodes.golay_cells_lose (place_min_pos a b) fun _ => place_mem_Icc a b

end RH.ThroatLattice

end
