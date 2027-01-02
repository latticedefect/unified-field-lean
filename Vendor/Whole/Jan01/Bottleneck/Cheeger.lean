import Mathlib

/-!
# Cheeger's inequality for a symmetric flow on any measurable space

Tom, 2027-01-01: "port Lerch and Cheeger, then join them".

DeepMind's `formal-papers` has the inequality for a reversible Markov kernel on a **finite** space
(`PaperLib/Probability/MarkovChain/CheegerMixing.lean` at `1e485778ff7183fbda26b06d4b82a590fb6cd783`,
`ProbabilityTheory.Kernel.IsReversible.cheeger_inequality`, with `[Fintype S]`). The slices of the lattice gauge theory are not
finite, so the theorem could not be used as it stands. Here the same argument (a median, the two halves of `f`, the level sets of
the square) is carried out on any measurable space, with integrals for their sums. The general case is Lawler and Sokal's.

`J` is a finite symmetric measure on pairs: the flow in one step. `π` is its marginal.

* `NoBottleneck J π h`: a set of at most half the weight sends out at least `h` times its weight.
* **`cheeger`**: then `(h²/2) ∫ f² dπ ≤ ½ ∫∫ (f(x) − f(y))² dJ` for every `f` of mean zero.
* **`noBottleneck_of_gap`**: conversely a gap `c` gives `h = c/2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.Bottleneck

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A set of at most half the weight sends out at least `h` times its weight in one step. -/
def NoBottleneck (J : Measure (X × X)) (π : Measure X) (h : ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → 2 * π.real A ≤ π.real univ → h * π.real A ≤ J.real (A ×ˢ Aᶜ)

section median

variable (π : Measure X) [IsFiniteMeasure π]

/-- A measurable function has a median. -/
theorem exists_median {f : X → ℝ} (hf : Measurable f) :
    ∃ m : ℝ, 2 * π.real {x | m < f x} ≤ π.real univ ∧ 2 * π.real {x | f x < m} ≤ π.real univ := by
  rcases eq_or_ne (π.real univ) 0 with h0 | h0
  · have hz : ∀ A : Set X, π.real A = 0 := fun A ↦
      le_antisymm (h0 ▸ measureReal_mono (subset_univ A)) measureReal_nonneg
    exact ⟨0, by rw [hz, h0]; simp, by rw [hz, h0]; simp⟩
  have hM : 0 < π.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have hup : ∀ t, MeasurableSet {x | t < f x} := fun t ↦ measurableSet_lt measurable_const hf
  -- the upper tails as a function of the level
  have hanti : ∀ s t : ℝ, s ≤ t → π.real {x | t < f x} ≤ π.real {x | s < f x} := fun s t hst ↦
    measureReal_mono fun x (hx : t < f x) ↦ lt_of_le_of_lt hst hx
  set S : Set ℝ := {t | 2 * π.real {x | t < f x} ≤ π.real univ} with hS
  have hlim : ∀ A : ℕ → Set X, Monotone A → Tendsto (fun n ↦ π.real (A n)) atTop (𝓝 (π.real (⋃ n, A n))) :=
    fun A hA ↦ (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hA)
  have hcompl : ∀ t, π.real {x | f x ≤ t} = π.real univ - π.real {x | t < f x} := fun t ↦ by
    have : {x | f x ≤ t} = {x | t < f x}ᶜ := by ext x; simp
    rw [this, measureReal_compl (hup t)]
  have hSne : S.Nonempty := by
    have h1 := hlim (fun n : ℕ ↦ {x | f x ≤ n}) fun a b hab x (hx : f x ≤ a) ↦
      hx.trans (by exact_mod_cast hab)
    have h2 : (⋃ n : ℕ, {x | f x ≤ n}) = univ := by
      ext x; simpa using exists_nat_ge (f x)
    rw [h2] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (show π.real univ / 2 < π.real univ by linarith))).exists
    refine ⟨n, ?_⟩
    rw [hcompl] at hn
    show 2 * π.real {x | (n : ℝ) < f x} ≤ _
    linarith
  have hSbdd : BddBelow S := by
    have h1 := hlim (fun n : ℕ ↦ {x | -(n : ℝ) < f x}) fun a b hab x (hx : -(a : ℝ) < f x) ↦
      lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hab)) hx
    have h2 : (⋃ n : ℕ, {x | -(n : ℝ) < f x}) = univ := by
      ext x
      obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
      simpa using ⟨n, by linarith⟩
    rw [h2] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (show π.real univ / 2 < π.real univ by linarith))).exists
    refine ⟨-(n : ℝ), fun t ht ↦ ?_⟩
    by_contra hlt
    have h3 := hanti t (-(n : ℝ)) (not_le.1 hlt).le
    have h4 : 2 * π.real {x | t < f x} ≤ π.real univ := ht
    linarith
  refine ⟨sInf S, ?_, ?_⟩
  · have h1 := hlim (fun n : ℕ ↦ {x | sInf S + 1 / ((n : ℝ) + 1) < f x}) fun a b hab x
      (hx : sInf S + 1 / ((a : ℝ) + 1) < f x) ↦ lt_of_le_of_lt
        (by gcongr) hx
    have h2 : (⋃ n : ℕ, {x | sInf S + 1 / ((n : ℝ) + 1) < f x}) = {x | sInf S < f x} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < f x - sInf S by linarith)
        exact ⟨n, by linarith⟩
    rw [h2] at h1
    have h3 : ∀ n : ℕ, 2 * π.real {x | sInf S + 1 / ((n : ℝ) + 1) < f x} ≤ π.real univ := fun n ↦ by
      obtain ⟨t, htS, ht⟩ := exists_lt_of_csInf_lt hSne
        (show sInf S < sInf S + 1 / ((n : ℝ) + 1) by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)
      have h4 : 2 * π.real {x | t < f x} ≤ π.real univ := htS
      have h5 := hanti t _ ht.le
      linarith
    exact le_of_tendsto' (h1.const_mul 2) h3
  · have h1 := hlim (fun n : ℕ ↦ {x | f x ≤ sInf S - 1 / ((n : ℝ) + 1)}) fun a b hab x
      (hx : f x ≤ sInf S - 1 / ((a : ℝ) + 1)) ↦ hx.trans (by gcongr)
    have h2 : (⋃ n : ℕ, {x | f x ≤ sInf S - 1 / ((n : ℝ) + 1)}) = {x | f x < sInf S} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < sInf S - f x by linarith)
        exact ⟨n, by linarith⟩
    rw [h2] at h1
    have h3 : ∀ n : ℕ, 2 * π.real {x | f x ≤ sInf S - 1 / ((n : ℝ) + 1)} ≤ π.real univ := fun n ↦ by
      have h4 : sInf S - 1 / ((n : ℝ) + 1) ∉ S := fun hmem ↦ by
        have h5 := csInf_le hSbdd hmem
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have h6 : π.real univ < 2 * π.real {x | sInf S - 1 / ((n : ℝ) + 1) < f x} := not_le.1 h4
      rw [hcompl]
      linarith
    exact le_of_tendsto' (h1.const_mul 2) h3

end median

section cheeger

variable {J : Measure (X × X)} {π : Measure X} [IsFiniteMeasure J] [IsFiniteMeasure π]

/-- **The level sets**: for `u ≥ 0` positive on at most half the weight, `h ∫ u dπ ≤ ∫∫ (u(x) − u(y))⁺ dJ`. -/
theorem coarea {h : ℝ} (hh : 0 ≤ h) (hb : NoBottleneck J π h) {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hhalf : 2 * π.real {x | 0 < u x} ≤ π.real univ) :
    ENNReal.ofReal h * ∫⁻ x, ENNReal.ofReal (u x) ∂π ≤ ∫⁻ p, ENNReal.ofReal (u p.1 - u p.2) ∂J := by
  have hm : ∀ t, MeasurableSet {x | t < u x} := fun t ↦ measurableSet_lt measurable_const hu
  rw [lintegral_eq_lintegral_meas_lt π (Eventually.of_forall hu0) hu.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal h * π {x | t < u x} ≤ J {p | u p.2 ≤ t ∧ t < u p.1} := by
    intro t ht
    have h2 : 2 * π.real {x | t < u x} ≤ π.real univ := by
      have := measureReal_mono (μ := π) (show {x | t < u x} ⊆ {x | 0 < u x} from
        fun x (hx : t < u x) ↦ lt_trans ht hx)
      linarith
    have h3 := hb _ (hm t) h2
    have h4 : ({x | t < u x} ×ˢ {x | t < u x}ᶜ : Set (X × X)) = {p | u p.2 ≤ t ∧ t < u p.1} := by
      ext p; simp [and_comm]
    rw [h4] at h3
    rw [← ofReal_measureReal (μ := π), ← ofReal_measureReal (μ := J), ← ENNReal.ofReal_mul hh]
    exact ENNReal.ofReal_le_ofReal h3
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal h * π {x | t < u x}
      ≤ ∫⁻ t in Ioi (0 : ℝ), J {p | u p.2 ≤ t ∧ t < u p.1} := setLIntegral_mono' measurableSet_Ioi h1
    _ ≤ ∫⁻ t : ℝ, J {p | u p.2 ≤ t ∧ t < u p.1} := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t : ℝ, (∫⁻ p, (Ico (u p.2) (u p.1)).indicator (1 : ℝ → ℝ≥0∞) t ∂J) := by
        refine lintegral_congr fun t ↦ ?_
        have hs : MeasurableSet {p : X × X | u p.2 ≤ t ∧ t < u p.1} :=
          (measurableSet_le (hu.comp measurable_snd) measurable_const).inter
            (measurableSet_lt measurable_const (hu.comp measurable_fst))
        rw [← lintegral_indicator_one hs]
        rfl
    _ = ∫⁻ p, (∫⁻ t : ℝ, (Ico (u p.2) (u p.1)).indicator (1 : ℝ → ℝ≥0∞) t) ∂J := by
        refine lintegral_lintegral_swap ?_
        have hs : MeasurableSet {q : ℝ × (X × X) | u q.2.2 ≤ q.1 ∧ q.1 < u q.2.1} :=
          (measurableSet_le (hu.comp (measurable_snd.comp measurable_snd)) measurable_fst).inter
            (measurableSet_lt measurable_fst (hu.comp (measurable_fst.comp measurable_snd)))
        exact (measurable_one.indicator hs).aemeasurable
    _ = ∫⁻ p, ENNReal.ofReal (u p.1 - u p.2) ∂J := by
        refine lintegral_congr fun p ↦ ?_
        rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]

variable (hfst : J.map Prod.fst = π) (hsymm : J.map Prod.swap = J)

include hfst in
theorem integral_fst {g : X → ℝ} (hg : Measurable g) : ∫ p, g p.1 ∂J = ∫ x, g x ∂π := by
  rw [← hfst, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]

include hfst in
theorem integrable_fst {g : X → ℝ} (hg : Measurable g) (hi : Integrable g π) :
    Integrable (fun p : X × X ↦ g p.1) J := by
  rw [← hfst] at hi
  exact (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).1 hi

include hsymm in
theorem integral_swap' {F : X × X → ℝ} (hF : Measurable F) : ∫ p, F p.swap ∂J = ∫ p, F p ∂J := by
  conv_rhs => rw [← hsymm]
  rw [integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable]

include hsymm in
theorem integrable_swap' {F : X × X → ℝ} (hF : Measurable F) (hi : Integrable F J) :
    Integrable (fun p ↦ F p.swap) J := by
  rw [← hsymm] at hi
  exact (integrable_map_measure hF.aestronglyMeasurable measurable_swap.aemeasurable).1 hi

include hfst hsymm in
theorem integrable_snd {g : X → ℝ} (hg : Measurable g) (hi : Integrable g π) :
    Integrable (fun p : X × X ↦ g p.2) J :=
  integrable_swap' hsymm (hg.comp measurable_fst) (integrable_fst hfst hg hi)

include hfst hsymm in
theorem integral_snd {g : X → ℝ} (hg : Measurable g) : ∫ p, g p.2 ∂J = ∫ x, g x ∂π := by
  rw [← integral_fst hfst hg]
  exact integral_swap' hsymm (F := fun p : X × X ↦ g p.1) (hg.comp measurable_fst)

include hfst hsymm in
/-- The jumps of a square-integrable function are square-integrable. -/
theorem integrable_jump {g : X → ℝ} (hg : Measurable g) (hi : Integrable (fun x ↦ g x ^ 2) π) :
    Integrable (fun p : X × X ↦ (g p.1 - g p.2) ^ 2) J := by
  refine (((integrable_fst hfst (hg.pow_const 2) hi).const_mul 2).add
    ((integrable_snd hfst hsymm (hg.pow_const 2) hi).const_mul 2)).mono'
    (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (g p.1 + g p.2)]

include hfst hsymm in
/-- **Cheeger for a nonnegative function that is positive on at most half the weight.** -/
theorem cheeger_half {h : ℝ} (hh : 0 < h) (hb : NoBottleneck J π h) {g : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hi : Integrable (fun x ↦ g x ^ 2) π) (hhalf : 2 * π.real {x | 0 < g x} ≤ π.real univ) :
    h ^ 2 / 2 * ∫ x, g x ^ 2 ∂π ≤ 1 / 2 * ∫ p, (g p.1 - g p.2) ^ 2 ∂J := by
  set u : X → ℝ := fun x ↦ g x ^ 2 with hudef
  have hu : Measurable u := hg.pow_const 2
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ sq_nonneg _
  have hset : {x | 0 < u x} = {x | 0 < g x} := by
    ext x
    exact ⟨fun h ↦ lt_of_le_of_ne (hg0 x) fun h0 ↦ by simp [hudef, ← h0] at h,
      fun (h : 0 < g x) ↦ show 0 < g x ^ 2 from pow_pos h 2⟩
  have h1 := coarea hh.le hb hu hu0 (by rw [hset]; exact hhalf)
  have i1 := integrable_fst hfst hu hi
  have i2 := integrable_snd hfst hsymm hu hi
  have i12 : Integrable (fun p : X × X ↦ u p.1 + u p.2) J := i1.add i2
  have ij := integrable_jump hfst hsymm hg hi
  have hp : Integrable (fun p : X × X ↦ max (u p.1 - u p.2) 0) J := (i1.sub i2).pos_part
  have h2 : h * ∫ x, u x ∂π ≤ ∫ p, max (u p.1 - u p.2) 0 ∂J := by
    have e1 : ENNReal.ofReal (∫ x, u x ∂π) = ∫⁻ x, ENNReal.ofReal (u x) ∂π :=
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hu0)
    have e2 : ENNReal.ofReal (∫ p, max (u p.1 - u p.2) 0 ∂J) = ∫⁻ p, ENNReal.ofReal (u p.1 - u p.2) ∂J := by
      rw [ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun p ↦ le_max_right _ _)]
      refine lintegral_congr fun p ↦ ?_
      rcases le_total (u p.1 - u p.2) 0 with hle | hle
      · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hle]
    rw [← e1, ← e2, ← ENNReal.ofReal_mul hh.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p ↦ le_max_right _ _)).1 h1
  -- the positive part is half of the absolute value, by symmetry
  have h3 : ∫ p, max (u p.1 - u p.2) 0 ∂J = 1 / 2 * ∫ p, |u p.1 - u p.2| ∂J := by
    have hmeas : Measurable fun p : X × X ↦ max (u p.1 - u p.2) 0 :=
      ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).max measurable_const
    have h4 := integral_swap' hsymm hmeas
    have h5 := integral_add hp (integrable_swap' hsymm hmeas hp)
    have h6 : (fun p : X × X ↦ |u p.1 - u p.2|) =
        fun p ↦ max (u p.1 - u p.2) 0 + max (u p.swap.1 - u p.swap.2) 0 := by
      funext p
      simp only [Prod.fst_swap, Prod.snd_swap]
      rcases le_total (u p.1) (u p.2) with hle | hle
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [h6, h5, h4]
    ring
  -- `|a² − b²| ≤ (1/h)(a − b)² + (h/2)(a² + b²)`
  have h7 : ∫ p, |u p.1 - u p.2| ∂J ≤ ∫ p, (1 / h * (g p.1 - g p.2) ^ 2 + h / 2 * (u p.1 + u p.2)) ∂J := by
    refine integral_mono (i1.sub i2).abs ((ij.const_mul _).add (i12.const_mul _)) fun p ↦ ?_
    simp only [hudef]
    have hab : |g p.1 ^ 2 - g p.2 ^ 2| = |g p.1 - g p.2| * (g p.1 + g p.2) := by
      rw [show g p.1 ^ 2 - g p.2 ^ 2 = (g p.1 - g p.2) * (g p.1 + g p.2) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hg0 _) (hg0 _))]
    rw [hab]
    have ha := sq_abs (g p.1 - g p.2)
    set a := |g p.1 - g p.2|
    set b := g p.1 + g p.2 with hbdef
    have h8 : a * b ≤ 1 / h * a ^ 2 + h / 4 * b ^ 2 := by
      have h9 : 0 ≤ 1 / h * (a - h / 2 * b) ^ 2 := by positivity
      have h10 : 1 / h * (a - h / 2 * b) ^ 2 = 1 / h * a ^ 2 - a * b + h / 4 * b ^ 2 := by
        field_simp; ring
      linarith
    have h11 : b ^ 2 ≤ 2 * (g p.1 ^ 2 + g p.2 ^ 2) := by nlinarith [sq_nonneg (g p.1 - g p.2)]
    rw [← ha]
    nlinarith
  rw [integral_add (ij.const_mul _) (i12.const_mul _), integral_const_mul, integral_const_mul,
    integral_add i1 i2, integral_fst hfst hu, integral_snd hfst hsymm hu] at h7
  set G := ∫ x, u x ∂π
  set E := ∫ p, (g p.1 - g p.2) ^ 2 ∂J
  have h12 : h * G ≤ 1 / 2 * (1 / h * E + h / 2 * (G + G)) := by
    calc h * G ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := by linarith
  have h13 : h / 2 * G ≤ 1 / 2 * (1 / h * E) := by linarith
  calc h ^ 2 / 2 * G = h * (h / 2 * G) := by ring
    _ ≤ h * (1 / 2 * (1 / h * E)) := mul_le_mul_of_nonneg_left h13 hh.le
    _ = 1 / 2 * E := by field_simp

theorem parts_sq_le (a b m : ℝ) :
    (max (a - m) 0 - max (b - m) 0) ^ 2 + (max (m - a) 0 - max (m - b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total m a with ha | ha <;> rcases le_total m b with hb | hb
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith

theorem parts_sq (a m : ℝ) : max (a - m) 0 ^ 2 + max (m - a) 0 ^ 2 = (a - m) ^ 2 := by
  rcases le_total m a with ha | ha
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

include hfst hsymm in
/-- **Cheeger's inequality.** With no bottleneck below `h`, every function of mean zero has
`(h²/2) ∫ f² dπ ≤ ½ ∫∫ (f(x) − f(y))² dJ`. -/
theorem cheeger {h : ℝ} (hh : 0 < h) (hb : NoBottleneck J π h) {f : X → ℝ} (hf : Measurable f)
    (hi1 : Integrable f π) (hi : Integrable (fun x ↦ f x ^ 2) π) (h0 : ∫ x, f x ∂π = 0) :
    h ^ 2 / 2 * ∫ x, f x ^ 2 ∂π ≤ 1 / 2 * ∫ p, (f p.1 - f p.2) ^ 2 ∂J := by
  obtain ⟨m, hm1, hm2⟩ := exists_median π hf
  have hsq : Integrable (fun x ↦ (f x - m) ^ 2) π := by
    have : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by funext x; ring
    rw [this]
    exact (hi.sub (hi1.const_mul _)).add (integrable_const _)
  set gp : X → ℝ := fun x ↦ max (f x - m) 0
  set gn : X → ℝ := fun x ↦ max (m - f x) 0
  have mp : Measurable gp := (hf.sub_const m).max measurable_const
  have mn : Measurable gn := (hf.const_sub m).max measurable_const
  have ip : Integrable (fun x ↦ gp x ^ 2) π := hsq.mono' (mp.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := parts_sq (f x) m
      nlinarith [sq_nonneg (gn x)])
  have i_n : Integrable (fun x ↦ gn x ^ 2) π := hsq.mono' (mn.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := parts_sq (f x) m
      nlinarith [sq_nonneg (gp x)])
  have hp := cheeger_half hfst hsymm hh hb mp (fun x ↦ le_max_right _ _) ip (by simpa [gp, sub_pos] using hm1)
  have hn := cheeger_half hfst hsymm hh hb mn (fun x ↦ le_max_right _ _) i_n (by simpa [gn, sub_pos] using hm2)
  have jp := integrable_jump hfst hsymm mp ip
  have jn := integrable_jump hfst hsymm mn i_n
  have jf := integrable_jump hfst hsymm hf hi
  have h1 : ∫ p, (gp p.1 - gp p.2) ^ 2 ∂J + ∫ p, (gn p.1 - gn p.2) ^ 2 ∂J ≤ ∫ p, (f p.1 - f p.2) ^ 2 ∂J := by
    rw [← integral_add jp jn]
    exact integral_mono (jp.add jn) jf fun p ↦ parts_sq_le _ _ _
  have h2 : ∫ x, gp x ^ 2 ∂π + ∫ x, gn x ^ 2 ∂π = ∫ x, (f x - m) ^ 2 ∂π := by
    rw [← integral_add ip i_n]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ parts_sq _ _)
  have h3 : ∫ x, f x ^ 2 ∂π ≤ ∫ x, (f x - m) ^ 2 ∂π := by
    have e : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by funext x; ring
    have hd : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) π := hi.sub (hi1.const_mul _)
    rw [e, integral_add hd (integrable_const _), integral_sub hi (hi1.const_mul _),
      integral_const_mul, h0, integral_const, smul_eq_mul]
    have : 0 ≤ π.real univ * m ^ 2 := by positivity
    linarith
  have h4 : 0 ≤ h ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

include hfst hsymm in
/-- **The other direction**: a gap `c` on the functions of mean zero leaves no bottleneck below `c/2`. -/
theorem noBottleneck_of_gap {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ f : X → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → ∫ x, f x ∂π = 0 →
      c * ∫ x, f x ^ 2 ∂π ≤ 1 / 2 * ∫ p, (f p.1 - f p.2) ^ 2 ∂J) : NoBottleneck J π (c / 2) := by
  intro A hA hhalf
  rcases eq_or_ne (π.real univ) 0 with hM | hM
  · have : π.real A = 0 := le_antisymm (hM ▸ measureReal_mono (subset_univ A)) measureReal_nonneg
    rw [this, mul_zero]; exact measureReal_nonneg
  have hMp : 0 < π.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hM)
  set q : ℝ := π.real A / π.real univ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hMp]; linarith
  set e : X → ℝ := A.indicator 1 with he
  have hem : Measurable e := measurable_one.indicator hA
  have he2 : ∀ x, e x ^ 2 = e x := fun x ↦ by by_cases hx : x ∈ A <;> simp [he, hx]
  have hie : Integrable e π := (integrable_const (1 : ℝ)).indicator hA
  have hInt : ∫ x, e x ∂π = π.real A := integral_indicator_one hA
  have hb : ∀ x, |e x - q| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ A
    · have h1 : e x = 1 := by simp [he, hx]
      rw [h1, abs_le]; constructor <;> linarith
    · have h1 : e x = 0 := by simp [he, hx]
      rw [h1, abs_le]; constructor <;> linarith
  have h1 := hgap (fun x ↦ e x - q) (hem.sub_const q) ⟨1, hb⟩ (by
    rw [integral_sub hie (integrable_const _), hInt, integral_const, smul_eq_mul, hq]
    field_simp
    ring)
  have h2 : ∫ x, (e x - q) ^ 2 ∂π = π.real A * (1 - q) := by
    have h3 : (fun x ↦ (e x - q) ^ 2) = fun x ↦ (1 - 2 * q) * e x + q ^ 2 := by
      funext x; have := he2 x; linear_combination this
    rw [h3, integral_add (hie.const_mul _) (integrable_const _), integral_const_mul, hInt, integral_const, smul_eq_mul]
    have : π.real univ * q = π.real A := by rw [hq]; field_simp
    linear_combination q * this
  have h4 : ∫ p, ((e p.1 - q) - (e p.2 - q)) ^ 2 ∂J = 2 * J.real (A ×ˢ Aᶜ) := by
    have hAc : MeasurableSet (A ×ˢ Aᶜ : Set (X × X)) := hA.prod hA.compl
    set d : X × X → ℝ := (A ×ˢ Aᶜ : Set (X × X)).indicator 1 with hd
    have hdm : Measurable d := measurable_one.indicator hAc
    have hdi : Integrable d J := (integrable_const (1 : ℝ)).indicator hAc
    have h5 : (fun p : X × X ↦ ((e p.1 - q) - (e p.2 - q)) ^ 2) = fun p ↦ d p + d p.swap := by
      funext p
      have v1 : ∀ x ∈ A, e x = 1 := fun x hx ↦ by simp [he, hx]
      have v0 : ∀ x ∉ A, e x = 0 := fun x hx ↦ by simp [he, hx]
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A
      · rw [v1 _ h1, v1 _ h2, show d p = 0 by simp [hd, h1, h2], show d p.swap = 0 by simp [hd, h1, h2]]; ring
      · rw [v1 _ h1, v0 _ h2, show d p = 1 by simp [hd, h1, h2], show d p.swap = 0 by simp [hd, h1, h2]]; ring
      · rw [v0 _ h1, v1 _ h2, show d p = 0 by simp [hd, h1, h2], show d p.swap = 1 by simp [hd, h1, h2]]; ring
      · rw [v0 _ h1, v0 _ h2, show d p = 0 by simp [hd, h1, h2], show d p.swap = 0 by simp [hd, h1, h2]]; ring
    rw [h5, integral_add hdi (integrable_swap' hsymm hdm hdi), integral_swap' hsymm hdm, hd, integral_indicator_one hAc]
    ring
  rw [h2, h4] at h1
  have h6 : 0 ≤ π.real A := measureReal_nonneg
  nlinarith [mul_nonneg (mul_nonneg hc h6) (sub_nonneg.2 hq1)]

end cheeger

end RH.Bottleneck
