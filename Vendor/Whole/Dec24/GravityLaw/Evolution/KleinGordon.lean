import Vendor.Whole.Dec24.GravityLaw.Evolution.Equation

/-!
# The Klein–Gordon form of the Wheeler–DeWitt equation

* `kg Ψ Ξ s = i s² ∫_tile (Ψ̄ ∂_s Ξ − ∂_s Ψ̄ Ξ) dμ`.
* `mode`: the separated solutions `s^{−s_j} ψ_j` (index `inl j`) and `s^{s_j − 1} ψ_j` (index `inr j`); `solSpan`, `posSpan`,
  `negSpan`: the spans of all of them, of the first and of the second kind.
* `kg_combo`: on finite combinations the form is `∑ 2 ω_m ‖ψ_m‖² ā_m b_m`, with `ω = γ_j` on the first kind and `−γ_j` on the
  second.
* `kg_const`: it does not depend on `s`; `kg_pos`, `kg_neg`: it is positive on `posSpan` and negative on `negSpan`;
  `kg_pos_neg`: the two are orthogonal.

On the proof path: the conserved inner product of the Wheeler–DeWitt solutions, positive on one frequency sign.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set MeasureTheory RH.BilliardBound

open UpperHalfPlane hiding I

open scoped ComplexConjugate

/-- **The Klein–Gordon form** `i s² ∫_tile (Ψ̄ ∂_s Ξ − ∂_s Ψ̄ Ξ) dμ`, `dμ = dx dy / y²`. -/
def kg (Ψ Ξ : ℝ → ℂ → ℂ) (s : ℝ) : ℂ :=
  I * (s : ℂ) ^ 2 * ∫ z : ℍ in tile, (conj (Ψ s z) * deriv (fun t : ℝ => Ξ t z) s -
    deriv (fun t : ℝ => conj (Ψ t z)) s * Ξ s z)

namespace WaveFamily

variable (F : WaveFamily)

/-- The wave index of a separated solution. -/
def idx : ℕ ⊕ ℕ → ℕ := Sum.elim id id

/-- The frequency of a separated solution: `γ_j` for `s^{−s_j} ψ_j`, `−γ_j` for `s^{s_j − 1} ψ_j`. -/
def freq : ℕ ⊕ ℕ → ℝ := Sum.elim F.γ fun j => -F.γ j

/-- The separated solutions: `s^{−s_j} ψ_j` at `inl j`, `s^{s_j − 1} ψ_j` at `inr j`. -/
def mode : ℕ ⊕ ℕ → ℝ → ℂ → ℂ
  | .inl j => fun s z => (s : ℂ) ^ (-F.expo j) * F.ψ j z
  | .inr j => fun s z => (s : ℂ) ^ (F.expo j - 1) * F.ψ j z

/-- The exponent `½ + i ω` of a separated solution. -/
def modeExpo (m : ℕ ⊕ ℕ) : ℂ := 1 / 2 + (F.freq m : ℂ) * I

theorem mode_eq (m : ℕ ⊕ ℕ) : F.mode m = sep (F.modeExpo m) (F.ψ (idx m)) := by
  rcases m with j | j
  · rfl
  · funext s z
    simp only [mode, sep, modeExpo, freq, expo, idx, Sum.elim_inr, id]
    congr 2
    push_cast
    ring

theorem mode_isWheelerDeWitt (m : ℕ ⊕ ℕ) : IsWheelerDeWitt (F.mode m) := by
  rcases m with j | j
  · exact (F.sep_wave j).1
  · have h := (F.sep_wave j).2
    have e : F.mode (.inr j) = sep (1 - F.expo j) (F.ψ j) := by
      funext s z
      simp only [mode, sep, neg_sub]
    rwa [e]

/-- The finite combination `∑ a_m m` of separated solutions. -/
def combo (a : ℕ ⊕ ℕ →₀ ℂ) : ℝ → ℂ → ℂ := Finsupp.linearCombination ℂ F.mode a

theorem combo_apply (a : ℕ ⊕ ℕ →₀ ℂ) {S : Finset (ℕ ⊕ ℕ)} (hS : a.support ⊆ S) (s : ℝ) (z : ℂ) :
    F.combo a s z = ∑ m ∈ S, a m * F.mode m s z := by
  rw [combo, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hS _ (by simp)]
  simp [Finset.sum_apply]

/-- The span of all separated solutions of the waves. -/
def solSpan : Submodule ℂ (ℝ → ℂ → ℂ) := Submodule.span ℂ (range F.mode)

/-- The span of the solutions `s^{−s_j} ψ_j`. -/
def posSpan : Submodule ℂ (ℝ → ℂ → ℂ) := Submodule.span ℂ (range fun j => F.mode (.inl j))

/-- The span of the solutions `s^{s_j − 1} ψ_j`. -/
def negSpan : Submodule ℂ (ℝ → ℂ → ℂ) := Submodule.span ℂ (range fun j => F.mode (.inr j))

theorem posSpan_le : F.posSpan ≤ F.solSpan :=
  Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)

theorem negSpan_le : F.negSpan ≤ F.solSpan :=
  Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)

/-- Every finite combination of separated solutions solves the Wheeler–DeWitt equation. -/
theorem solSpan_le : F.solSpan ≤ wdwSpace := by
  rw [solSpan, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact F.mode_isWheelerDeWitt m

theorem mem_solSpan {Ψ : ℝ → ℂ → ℂ} : Ψ ∈ F.solSpan ↔ ∃ a, F.combo a = Ψ :=
  Finsupp.mem_span_range_iff_exists_finsupp.trans Iff.rfl

theorem mem_posSpan {Ψ : ℝ → ℂ → ℂ} : Ψ ∈ F.posSpan ↔ ∃ a : ℕ →₀ ℂ, F.combo (a.embDomain Function.Embedding.inl) = Ψ := by
  rw [posSpan, Finsupp.mem_span_range_iff_exists_finsupp]
  refine exists_congr fun a => ?_
  rw [combo, Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply]
  rfl

theorem mem_negSpan {Ψ : ℝ → ℂ → ℂ} : Ψ ∈ F.negSpan ↔ ∃ a : ℕ →₀ ℂ, F.combo (a.embDomain Function.Embedding.inr) = Ψ := by
  rw [negSpan, Finsupp.mem_span_range_iff_exists_finsupp]
  refine exists_congr fun a => ?_
  rw [combo, Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply]
  rfl

/-! ## The form on two separated solutions -/

/-- The factor `R̄_m R_n` of two separated solutions. -/
def pairFac (m n : ℕ ⊕ ℕ) (s : ℝ) : ℂ := conj ((s : ℂ) ^ (-F.modeExpo m)) * (s : ℂ) ^ (-F.modeExpo n)

theorem pairFac_self (m : ℕ ⊕ ℕ) {s : ℝ} (hs : 0 < s) : (s : ℂ) * F.pairFac m m s = 1 := by
  have e : (-F.modeExpo m).re = -(1 / 2) := by simp [modeExpo]
  rw [pairFac, Complex.conj_mul', norm_cpow_eq_rpow_re_of_pos hs, e, ← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le]
  norm_num
  rw [Real.rpow_neg_one]
  exact_mod_cast mul_inv_cancel₀ hs.ne'

theorem hasDerivAt_mode (m : ℕ ⊕ ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => F.mode m t z) (-F.modeExpo m * (s : ℂ) ^ (-F.modeExpo m) / s * F.ψ (idx m) z) s := by
  rw [mode_eq]
  exact (hasDerivAt_pow _ hs).mul_const _

/-- The integrand of the form on two combinations is a finite sum over pairs. -/
theorem integrand_combo (a b : ℕ ⊕ ℕ →₀ ℂ) {S : Finset (ℕ ⊕ ℕ)} (ha : a.support ⊆ S) (hb : b.support ⊆ S) (z : ℂ)
    {s : ℝ} (hs : 0 < s) :
    I * (s : ℂ) ^ 2 * (conj (F.combo a s z) * deriv (fun t : ℝ => F.combo b t z) s -
      deriv (fun t : ℝ => conj (F.combo a t z)) s * F.combo b s z) =
    ∑ m ∈ S, ∑ n ∈ S, (conj (a m) * b n * ((F.freq m + F.freq n : ℝ) : ℂ) * (s * F.pairFac m n s)) *
      (conj (F.ψ (idx m) z) * F.ψ (idx n) z) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : ∀ (c : ℕ ⊕ ℕ →₀ ℂ), c.support ⊆ S → HasDerivAt (fun t : ℝ => F.combo c t z)
      (∑ m ∈ S, c m * (-F.modeExpo m * (s : ℂ) ^ (-F.modeExpo m) / s * F.ψ (idx m) z)) s := fun c hc => by
    have h := HasDerivAt.fun_sum fun m (_ : m ∈ S) => (F.hasDerivAt_mode m z hs).const_mul (c m)
    simpa only [F.combo_apply c hc] using h
  have h1 := (hd b hb).deriv
  have h2 : deriv (fun t : ℝ => conj (F.combo a t z)) s =
      conj (∑ m ∈ S, a m * (-F.modeExpo m * (s : ℂ) ^ (-F.modeExpo m) / s * F.ψ (idx m) z)) := (hd a ha).star.deriv
  rw [h1, h2, F.combo_apply a ha, F.combo_apply b hb, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : conj (F.modeExpo m) = 1 / 2 - (F.freq m : ℂ) * I := by
    simp only [modeExpo, map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
    ring
  simp only [mode_eq, sep, pairFac, map_mul, map_div₀, map_neg, conj_ofReal, hc]
  rw [show F.modeExpo n = 1 / 2 + (F.freq n : ℂ) * I from rfl]
  generalize conj ((s : ℂ) ^ (-F.modeExpo m)) = P
  generalize (s : ℂ) ^ (-(1 / 2 + (F.freq n : ℂ) * I)) = Q
  push_cast
  field_simp
  linear_combination (-2 * conj (a m) * P * conj (F.ψ (idx m) z) * b n * Q * F.ψ (idx n) z *
    ((F.freq m : ℂ) + F.freq n)) * I_sq

/-- **The form on finite combinations**: `Ω(∑ a_m m, ∑ b_m m)(s) = ∑ 2 ω_m ‖ψ_m‖² ā_m b_m` for every `s > 0`. -/
theorem kg_combo (a b : ℕ ⊕ ℕ →₀ ℂ) {S : Finset (ℕ ⊕ ℕ)} (ha : a.support ⊆ S) (hb : b.support ⊆ S) {s : ℝ}
    (hs : 0 < s) : kg (F.combo a) (F.combo b) s =
      ∑ m ∈ S, ((2 * F.freq m * ‖F.vec (idx m)‖ ^ 2 : ℝ) : ℂ) * (conj (a m) * b m) := by
  rw [kg, ← integral_const_mul]
  simp only [F.integrand_combo a b ha hb _ hs]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => (F.integrable_mul _ _).const_mul _]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun n _ => (F.integrable_mul _ _).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_eq_single m]
  · rw [F.mass_eq, F.pairFac_self m hs]
    push_cast
    ring
  · intro n _ hnm
    by_cases h : idx m = idx n
    · have h0 : F.freq m + F.freq n = 0 := by
        rcases m with i | i <;> rcases n with j | j <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, id] at h
        · exact absurd (by rw [h]) hnm
        · simp [freq, h]
        · simp [freq, h]
        · exact absurd (by rw [h]) hnm
      rw [h0]
      simp
    · rw [F.orth _ _ h, mul_zero]
  · exact fun h => absurd hm h

/-- **The Klein–Gordon form of two finite combinations of separated solutions does not depend on `s`.** -/
theorem kg_const {Ψ Ξ : ℝ → ℂ → ℂ} (hΨ : Ψ ∈ F.solSpan) (hΞ : Ξ ∈ F.solSpan) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    kg Ψ Ξ s = kg Ψ Ξ t := by
  classical
  obtain ⟨a, rfl⟩ := F.mem_solSpan.1 hΨ
  obtain ⟨b, rfl⟩ := F.mem_solSpan.1 hΞ
  rw [F.kg_combo a b Finset.subset_union_left Finset.subset_union_right hs,
    F.kg_combo a b Finset.subset_union_left Finset.subset_union_right ht]

theorem kg_combo_self (a : ℕ ⊕ ℕ →₀ ℂ) {s : ℝ} (hs : 0 < s) : kg (F.combo a) (F.combo a) s =
    ((∑ m ∈ a.support, 2 * F.freq m * ‖F.vec (idx m)‖ ^ 2 * ‖a m‖ ^ 2 : ℝ) : ℂ) := by
  rw [F.kg_combo a a subset_rfl subset_rfl hs]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_mul']

/-- **The form is positive on the span of the `s^{−s_j} ψ_j`**: real, and `> 0` at every nonzero element. -/
theorem kg_pos {Ψ : ℝ → ℂ → ℂ} (hΨ : Ψ ∈ F.posSpan) (h0 : Ψ ≠ 0) {s : ℝ} (hs : 0 < s) :
    (kg Ψ Ψ s).im = 0 ∧ 0 < (kg Ψ Ψ s).re := by
  obtain ⟨a, rfl⟩ := F.mem_posSpan.1 hΨ
  rw [F.kg_combo_self _ hs, ofReal_im, ofReal_re, Finsupp.support_embDomain, Finset.sum_map]
  refine ⟨rfl, Finset.sum_pos (fun j hj => ?_) ?_⟩
  · have h1 := F.γ_pos j
    have h2 := norm_pos_iff.2 (F.vec_ne_zero j)
    have h3 := norm_pos_iff.2 (Finsupp.mem_support_iff.1 hj)
    rw [Finsupp.embDomain_apply_self]
    show 0 < 2 * F.γ j * ‖F.vec j‖ ^ 2 * ‖a j‖ ^ 2
    positivity
  · refine Finsupp.support_nonempty_iff.2 fun ha => h0 ?_
    rw [ha, Finsupp.embDomain_zero, combo, map_zero]

/-- **The form is negative on the span of the partners `s^{s_j − 1} ψ_j`.** -/
theorem kg_neg {Ψ : ℝ → ℂ → ℂ} (hΨ : Ψ ∈ F.negSpan) (h0 : Ψ ≠ 0) {s : ℝ} (hs : 0 < s) :
    (kg Ψ Ψ s).im = 0 ∧ (kg Ψ Ψ s).re < 0 := by
  obtain ⟨a, rfl⟩ := F.mem_negSpan.1 hΨ
  rw [F.kg_combo_self _ hs, ofReal_im, ofReal_re, Finsupp.support_embDomain, Finset.sum_map]
  refine ⟨rfl, Finset.sum_neg (fun j hj => ?_) ?_⟩
  · have h1 := F.γ_pos j
    have h2 := norm_pos_iff.2 (F.vec_ne_zero j)
    have h3 := norm_pos_iff.2 (Finsupp.mem_support_iff.1 hj)
    rw [Finsupp.embDomain_apply_self]
    show 2 * -F.γ j * ‖F.vec j‖ ^ 2 * ‖a j‖ ^ 2 < 0
    have : 0 < 2 * F.γ j * ‖F.vec j‖ ^ 2 * ‖a j‖ ^ 2 := by positivity
    linarith
  · refine Finsupp.support_nonempty_iff.2 fun ha => h0 ?_
    rw [ha, Finsupp.embDomain_zero, combo, map_zero]

/-- The two spans are orthogonal for the form. -/
theorem kg_pos_neg {Ψ Ξ : ℝ → ℂ → ℂ} (hΨ : Ψ ∈ F.posSpan) (hΞ : Ξ ∈ F.negSpan) {s : ℝ} (hs : 0 < s) :
    kg Ψ Ξ s = 0 := by
  classical
  obtain ⟨a, rfl⟩ := F.mem_posSpan.1 hΨ
  obtain ⟨b, rfl⟩ := F.mem_negSpan.1 hΞ
  rw [F.kg_combo _ _ Finset.subset_union_left Finset.subset_union_right hs]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with j | j
  · rw [Finsupp.embDomain_of_notMem_range Function.Embedding.inr b (Sum.inl j) (by rintro ⟨i, h⟩; cases h), mul_zero, mul_zero]
  · rw [Finsupp.embDomain_of_notMem_range Function.Embedding.inl a (Sum.inr j) (by rintro ⟨i, h⟩; cases h), map_zero, zero_mul, mul_zero]

end WaveFamily

end RH.GravityLaw.Evolution
