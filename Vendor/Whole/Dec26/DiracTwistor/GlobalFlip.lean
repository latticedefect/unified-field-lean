import Vendor.Whole.Dec26.DiracTwistor.GlobalValue

/-!
# The names of the values are the only continuous ones, and what the symmetries do to them

Tom, 2026-12-26: "the bound electron, where aω is below |aμ|".

* **`value_rigid`**: a continuous function of the spin that is a value of the electron's constant everywhere, and has the name `j` at one spin, has the name `j` at every spin.
* `allValue_turn`: turning the axis over, `k ↦ −k` and `(aω, aμ) ↦ (−aω, −aμ)`, keeps the names.
* **`allValue_flip`**: changing the sign of the rest mass sends the value `j` to minus the value `−1 − j`.
* `massless_ne_zero`: so the constant of an electron without rest mass is never zero.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

variable {k : ℝ} {m : ℕ}

theorem allValue_continuous (k : ℝ) (j : ℤ) : Continuous (allValue k j) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p p' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact allValue_lipschitz k j p p'

/-- **A continuous value keeps its name.** -/
theorem value_rigid {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h : ∀ p, ∃ i : ℤ, f p = allValue k i p) {p₁ : ℝ × ℝ} {j : ℤ} (h₁ : f p₁ = allValue k j p₁) : ∀ p, f p = allValue k j p := by
  have hclosed : IsClosed {p | f p = allValue k j p} := isClosed_eq hf (allValue_continuous k j)
  have hopen : IsOpen {p | f p = allValue k j p} := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hp₀ : f p₀ = allValue k j p₀ := hp₀
    have lo : allValue k (j - 1) p₀ < f p₀ := by rw [hp₀]; exact allValue_strictMono k p₀ (by omega : j - 1 < j)
    have hi : f p₀ < allValue k (j + 1) p₀ := by rw [hp₀]; exact allValue_strictMono k p₀ (by omega : j < j + 1)
    filter_upwards [(allValue_continuous k (j - 1)).continuousAt.eventually_lt hf.continuousAt lo, hf.continuousAt.eventually_lt (allValue_continuous k (j + 1)).continuousAt hi] with p h1 h2
    obtain ⟨i, hi⟩ := h p
    rw [hi] at h1 h2
    have i1 : j - 1 < i := (allValue_strictMono k p).lt_iff_lt.1 h1
    have i2 : i < j + 1 := (allValue_strictMono k p).lt_iff_lt.1 h2
    show f p = allValue k j p
    rw [hi, show i = j by omega]
  have := IsClopen.eq_univ (⟨hclosed, hopen⟩ : IsClopen {p | f p = allValue k j p}) ⟨p₁, h₁⟩
  exact fun p => (this ▸ mem_univ p : p ∈ {p | f p = allValue k j p})

/-- Turning the axis over. -/
theorem allValue_turn (hk : |k| = m + 1 / 2) (j : ℤ) (p : ℝ × ℝ) : allValue (-k) j (-p) = allValue k j p := by
  have hk' : |-k| = m + 1 / 2 := by rw [abs_neg]; exact hk
  rcases lt_trichotomy k 0 with h | h | h
  · rw [allValue_pos hk' (by linarith), allValue_neg hk h]
  · rw [h, abs_zero] at hk
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [allValue_neg hk' (by linarith), allValue_pos hk h.le, neg_neg]

/-- **Changing the sign of the rest mass** turns the list of values upside down. -/
theorem allValue_flip (hk : |k| = m + 1 / 2) (j : ℤ) (p : ℝ × ℝ) : allValue k j (p.1, -p.2) = -allValue k (-1 - j) p := by
  have hc : Continuous fun p : ℝ × ℝ => -allValue k j (p.1, -p.2) := ((allValue_continuous k j).comp (continuous_fst.prodMk continuous_snd.neg)).neg
  have h : ∀ p : ℝ × ℝ, ∃ i : ℤ, -allValue k j (p.1, -p.2) = allValue k i p := fun p => by
    obtain ⟨Sm, Sp, f⟩ := (allValue_iff hk 1 p.1 (-p.2) _).2 ⟨j, rfl⟩
    have f' := f.flip
    rw [neg_neg] at f'
    obtain ⟨i, hi⟩ := (allValue_iff hk 1 p.1 p.2 _).1 ⟨_, _, f'⟩
    refine ⟨i, ?_⟩
    have := congrArg Complex.re hi
    simpa using this
  have h0 : -allValue k j ((0 : ℝ × ℝ).1, -(0 : ℝ × ℝ).2) = allValue k (-1 - j) 0 := by
    rw [show (((0 : ℝ × ℝ).1, -(0 : ℝ × ℝ).2) : ℝ × ℝ) = 0 by simp, allValue_zero hk, allValue_zero hk]
    unfold whole
    split_ifs with h1 h2 h2
    · omega
    · push_cast; ring
    · push_cast; ring
    · omega
  have := value_rigid hc h h0 p
  linarith [this]

/-- **Without rest mass the constant is never zero.** -/
theorem massless_ne_zero (hk : |k| = m + 1 / 2) (j : ℤ) (α : ℝ) : allValue k j (α, 0) ≠ 0 := fun h0 => by
  have h := allValue_flip hk j (α, 0)
  simp only [neg_zero] at h
  have h1 : allValue k j (α, 0) = allValue k (-1 - j) (α, 0) := by rw [h0] at h ⊢; linarith
  have := (allValue_strictMono k (α, 0)).injective h1
  omega

end RH.DiracTwistor
