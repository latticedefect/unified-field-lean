import Vendor.Whole.Dec27.OwnTorus.Blocking

/-!
# What the estimate of a blocking step says about the fine field, and what it cannot say

Tom, 2026-12-27: "Take the leaks. Try to bound each step's leak from OpenAI's estimates; leaves the bottom open".

**OpenAI's step** (`YM/RG/Block.lean`, `History.lean`, read in `.lake/ym_gap`). The blocked field is a reading of the fine one: for a fine field `U` and tags `t`, each coarse link `b` is drawn by itself with the density `w(V_b · Q(U, t)_b^{−1})` about a predicted average `Q(U, t)_b`
(`StepData.density = ∑ likelihood · noise`). So with `ξ = (U, t)` and `m` the fine weight, the blocked density is `eff V = ∫ ∏_b w b ξ (V b) dm(ξ)`. That is the shape used here. The estimate of the step (`History.Conv`, `Activities.Valid`) is on `eff` alone: where no flag is up its logarithm is a sum of
pieces `E_i`, each reading the coarse links of a support, with `∑ e^{a · cover(supp_i)} sup|E_i| ≤ δ` at each site.

**What that gives.** `given V f` is the mean of a function of the fine field when the blocked field is held at `V`.
* **`given_tilt`**: the ratio `eff V'/eff V`, for `V'` that differs from `V` on a set `A` of links, is the mean, given `V`, of a function of the readings `Q` at `A`, `tilt A`.
* **`tilts_nearly_independent`**: if the second difference of `log eff` in the links of `A` and of `B` is at most `κ`, then given `V` the functions `tilt A` and `tilt B` of the fine field have a covariance of at most `(e^κ − 1)` times the product of their means.
* **`second_diff_le`**, `second_diff_decay`: for a sum of pieces `κ` is at most four times the pieces that read both `A` and `B`, so it falls like `e^{−a d}` with their distance.

So OpenAI's estimate does bound the dependence of two far regions of the fine field with the blocked field held, for what the blocking reads there.

**What it cannot give.** **`hidden_same_eff`**: put beside the fine field any other field that the readings do not touch. Every `eff V` is the same, so every estimate on it is the same. **`hidden_not_mixed`**: and that other field may be one coin shown at both ends, whose dependence is not below 1.
So no bound on a leak follows from the estimates on the blocked densities alone. It has to use that the averages see every slow part of the fine field, which is an estimate on the fluctuation of the fine field with the blocked one held. Their library has none (ym_gap, `StepLocality.lean`, says the same).
What has to be asked of the unseen part is smaller than a leak: see `Visible.lean`.

**Triviality check.** `given_tilt` and `hidden_same_eff` are one line each once written down, and `hidden_not_mixed` is a coin. They are here because they mark where the estimate stops.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory

section Step

variable {Ξ G ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι] (m : Measure Ξ) (w : ι → Ξ → G → ℝ)

/-- The blocked density: every coarse link reads the fine field by itself. -/
def eff (V : ι → G) : ℝ := ∫ ξ, ∏ b, w b ξ (V b) ∂m

/-- The mean of a function of the fine field when the blocked field is held at `V`. -/
def given (V : ι → G) (f : Ξ → ℝ) : ℝ := (∫ ξ, f ξ * ∏ b, w b ξ (V b) ∂m) / eff m w V

/-- Changing the blocked field on `A` from `V` to `V'`, as a function of the readings of the fine field at `A`. -/
def tilt (A : Finset ι) (V V' : ι → G) (ξ : Ξ) : ℝ := ∏ b ∈ A, w b ξ (V' b) / w b ξ (V b)

variable {m w}

theorem tilt_mul_weight (hw : ∀ b ξ g, 0 < w b ξ g) (A : Finset ι) (V V' : ι → G) (ξ : Ξ) : tilt w A V V' ξ * ∏ b, w b ξ (V b) = ∏ b, w b ξ (A.piecewise V' V b) := by
  unfold tilt
  have h1 : ∏ b ∈ A, w b ξ (V' b) / w b ξ (V b) = ∏ b, if b ∈ A then w b ξ (V' b) / w b ξ (V b) else 1 := by rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : b ∈ A
  · rw [if_pos hb, Finset.piecewise_eq_of_mem _ _ _ hb, div_mul_cancel₀ _ (hw b ξ (V b)).ne']
  · rw [if_neg hb, Finset.piecewise_eq_of_notMem _ _ _ hb, one_mul]

/-- **A change of the blocked field is a mean over the fine one.** -/
theorem given_tilt (hw : ∀ b ξ g, 0 < w b ξ g) (A : Finset ι) (V V' : ι → G) : given m w V (tilt w A V V') = eff m w (A.piecewise V' V) / eff m w V := by
  unfold given eff; simp only [tilt_mul_weight hw]

theorem tilt_union {A B : Finset ι} (hAB : Disjoint A B) (V V' : ι → G) (ξ : Ξ) : tilt w A V V' ξ * tilt w B V V' ξ = tilt w (A ∪ B) V V' ξ := (Finset.prod_union hAB).symm

/-- The second difference of `log eff` in the links of `A` and in those of `B`. -/
def secondDiff (W : (ι → G) → ℝ) (A B : Finset ι) (V V' : ι → G) : ℝ := W ((A ∪ B).piecewise V' V) - W (A.piecewise V' V) - W (B.piecewise V' V) + W V

/-- **What the blocking reads at two far regions is nearly independent, with the blocked field held.** -/
theorem tilts_nearly_independent (hw : ∀ b ξ g, 0 < w b ξ g) (he : ∀ V, 0 < eff m w V) {A B : Finset ι} (hAB : Disjoint A B) (V V' : ι → G) {κ : ℝ}
    (h : |secondDiff (fun V => Real.log (eff m w V)) A B V V'| ≤ κ) :
    |given m w V (fun ξ => tilt w A V V' ξ * tilt w B V V' ξ) - given m w V (tilt w A V V') * given m w V (tilt w B V V')| ≤
      (Real.exp κ - 1) * (given m w V (tilt w A V V') * given m w V (tilt w B V V')) := by
  simp only [tilt_union hAB]
  rw [given_tilt hw, given_tilt hw, given_tilt hw]
  set a := eff m w (A.piecewise V' V)
  set b := eff m w (B.piecewise V' V)
  set c := eff m w ((A ∪ B).piecewise V' V)
  set e := eff m w V
  have ha : 0 < a := he _
  have hb : 0 < b := he _
  have hc : 0 < c := he _
  have he0 : 0 < e := he _
  set δ := secondDiff (fun V => Real.log (eff m w V)) A B V V' with hδ
  have hr : c / e = Real.exp δ * (a / e * (b / e)) := by
    have h1 : Real.exp δ = c / a / b * e := by
      rw [hδ]; unfold secondDiff
      rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hc, Real.exp_log ha, Real.exp_log hb, Real.exp_log he0]
    rw [h1]; field_simp
  have hp : 0 < a / e * (b / e) := by positivity
  rw [hr, show Real.exp δ * (a / e * (b / e)) - a / e * (b / e) = (Real.exp δ - 1) * (a / e * (b / e)) by ring, abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h
  rw [abs_le]
  constructor
  · -- `e^δ ≥ e^{−κ} ≥ 2 − e^κ`
    have k1 := Real.exp_le_exp.2 h1
    have k2 : 2 ≤ Real.exp κ + Real.exp (-κ) := by linarith [Real.add_one_le_exp κ, Real.add_one_le_exp (-κ)]
    linarith
  · linarith [Real.exp_le_exp.2 h2]

/-- **Only the pieces that read both regions count.** -/
theorem second_diff_le {E : ℕ → (ι → G) → ℝ} {supp : ℕ → Finset ι} {s : ℕ → ℝ} (hloc : ∀ i V V', (∀ b ∈ supp i, V b = V' b) → E i V = E i V') (hs : ∀ i V, |E i V| ≤ s i) (hsum : Summable s) (A B : Finset ι) (V V' : ι → G) :
    |secondDiff (fun V => ∑' i, E i V) A B V V'| ≤ 4 * ∑' i, if (Disjoint (supp i) A ∨ Disjoint (supp i) B) then 0 else s i := by
  have hE : ∀ V, Summable fun i => E i V := fun V => Summable.of_norm_bounded hsum fun i => by rw [Real.norm_eq_abs]; exact hs i V
  have h0 : ∀ i, 0 ≤ s i := fun i => (abs_nonneg _).trans (hs i V)
  have e : secondDiff (fun V => ∑' i, E i V) A B V V' = ∑' i, secondDiff (E i) A B V V' := by
    unfold secondDiff
    rw [← (hE _).tsum_sub (hE _), ← ((hE _).sub (hE _)).tsum_sub (hE _), ← (((hE _).sub (hE _)).sub (hE _)).tsum_add (hE _)]
  have hsum' : Summable fun i => if (Disjoint (supp i) A ∨ Disjoint (supp i) B) then 0 else s i := Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact h0 i]) (fun i => by split_ifs <;> [exact h0 i; exact le_rfl]) hsum
  have hpt : ∀ i, |secondDiff (E i) A B V V'| ≤ 4 * if (Disjoint (supp i) A ∨ Disjoint (supp i) B) then 0 else s i := fun i => by
    split_ifs with hd
    · rw [mul_zero]
      refine le_of_eq (abs_eq_zero.2 ?_)
      unfold secondDiff
      rcases hd with hd | hd
      · have k1 : E i ((A ∪ B).piecewise V' V) = E i (B.piecewise V' V) := hloc i _ _ fun b hb => by
          have hbA : b ∉ A := Finset.disjoint_left.1 hd hb
          by_cases hbB : b ∈ B
          · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_right _ hbB), Finset.piecewise_eq_of_mem _ _ _ hbB]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hbA, hbB]), Finset.piecewise_eq_of_notMem _ _ _ hbB]
        have k2 : E i (A.piecewise V' V) = E i V := hloc i _ _ fun b hb => Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hd hb)
        rw [k1, k2]; ring
      · have k1 : E i ((A ∪ B).piecewise V' V) = E i (A.piecewise V' V) := hloc i _ _ fun b hb => by
          have hbB : b ∉ B := Finset.disjoint_left.1 hd hb
          by_cases hbA : b ∈ A
          · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_left _ hbA), Finset.piecewise_eq_of_mem _ _ _ hbA]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hbA, hbB]), Finset.piecewise_eq_of_notMem _ _ _ hbA]
        have k2 : E i (B.piecewise V' V) = E i V := hloc i _ _ fun b hb => Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hd hb)
        rw [k1, k2]; ring
    · unfold secondDiff
      have a1 := abs_le.1 (hs i ((A ∪ B).piecewise V' V))
      have a2 := abs_le.1 (hs i (A.piecewise V' V))
      have a3 := abs_le.1 (hs i (B.piecewise V' V))
      have a4 := abs_le.1 (hs i V)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  rw [e, ← tsum_mul_left]
  have hS : Summable fun i => |secondDiff (E i) A B V V'| := Summable.of_nonneg_of_le (fun i => abs_nonneg _) hpt (hsum'.mul_left 4)
  exact (abs_tsum_le_tsum_abs hS).trans (hS.tsum_le_tsum hpt (hsum'.mul_left 4))
  where
    abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun i => |f i|) : |∑' i, f i| ≤ ∑' i, |f i| := by
      have := norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using hf)
      simpa [Real.norm_eq_abs] using this

/-- **It falls with the distance**: the weights `r i` of the pieces (`e^{a · cover}` in OpenAI's budget) sum to at most `M` over the pieces that read `A`, and are at least `R` for a piece that reads both. -/
theorem second_diff_decay {E : ℕ → (ι → G) → ℝ} {supp : ℕ → Finset ι} {s r : ℕ → ℝ} (hloc : ∀ i V V', (∀ b ∈ supp i, V b = V' b) → E i V = E i V') (hs : ∀ i V, |E i V| ≤ s i) (hs0 : ∀ i, 0 ≤ s i) (hsum : Summable s) (A B : Finset ι)
    {M R : ℝ} (hR : 0 < R) (hrs : Summable fun i => if Disjoint (supp i) A then 0 else r i * s i) (hM : ∑' i, (if Disjoint (supp i) A then 0 else r i * s i) ≤ M) (hr0 : ∀ i, 0 ≤ r i)
    (hfar : ∀ i, ¬Disjoint (supp i) A → ¬Disjoint (supp i) B → R ≤ r i) (V V' : ι → G) : |secondDiff (fun V => ∑' i, E i V) A B V V'| ≤ 4 * (M / R) := by
  refine (second_diff_le hloc hs hsum A B V V').trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [le_div_iff₀ hR, ← tsum_mul_right]
  refine le_trans (Summable.tsum_le_tsum (fun i => ?_) ?_ hrs) hM
  · by_cases hA : Disjoint (supp i) A
    · simp [hA]
    · by_cases hB : Disjoint (supp i) B
      · simp only [hB, or_true, if_true, zero_mul, hA, if_false]; exact mul_nonneg (hr0 i) (hs0 i)
      · simp only [hA, hB, or_self, if_false]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hfar i hA hB) (hs0 i)
  · refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hsum.mul_right R)
    · split_ifs <;> [simp; exact mul_nonneg (hs0 i) hR.le]
    · split_ifs <;> [(rw [zero_mul]; exact mul_nonneg (hs0 i) hR.le); exact le_rfl]

/-- **A field the readings do not touch changes nothing in the blocked density.** -/
theorem hidden_same_eff {Y : Type*} [MeasurableSpace Y] (σ : Measure Y) [IsProbabilityMeasure σ] [SFinite m] (V : ι → G) : eff (m.prod σ) (fun b (p : Ξ × Y) g => w b p.1 g) V = eff m w V := by
  unfold eff
  have h := integral_prod_mul (μ := m) (ν := σ) (fun ξ => ∏ b, w b ξ (V b)) (fun _ => (1 : ℝ))
  simpa using h

end Step

/-- A coin shown at both ends. -/
def coin : Measure (Bool × Bool) := (2 : ENNReal)⁻¹ • Measure.dirac (true, true) + (2 : ENNReal)⁻¹ • Measure.dirac (false, false)

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- **And that field may be as dependent as can be.** -/
theorem hidden_not_mixed {ε : ℝ} (hε : ε < 1) : ¬Mixed coin ε := fun h => by
  have h1 := h (fun p => if p.1 = p.2 then 1 else -1) (measurable_of_countable _) fun p => by split_ifs <;> simp
  have e0 : ∀ f : Bool × Bool → ℝ, ∫ p, f p ∂coin = (f (true, true) + f (false, false)) / 2 := fun f => by
    unfold coin
    rw [integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp)) (Integrable.smul_measure Integrable.of_finite (by simp)), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have e1 : ∀ f : Bool → ℝ, ∫ x, f x ∂(coin.map Prod.fst) = (f true + f false) / 2 := fun f => by rw [integral_map measurable_fst.aemeasurable (measurable_of_countable f).aestronglyMeasurable, e0]
  have e2 : ∀ f : Bool → ℝ, ∫ x, f x ∂(coin.map Prod.snd) = (f true + f false) / 2 := fun f => by rw [integral_map measurable_snd.aemeasurable (measurable_of_countable f).aestronglyMeasurable, e0]
  rw [e0, e1] at h1
  simp only [e2] at h1
  norm_num at h1
  linarith

end RH.OwnTorus

end
