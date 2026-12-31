import Vendor.Whole.Dec31.GLnLanglands.Reciprocity
import Vendor.Whole.Dec29.GLnGalois.LatticeParameter

/-!
# Two ways to average over the primes

constantterm/gln averages over the primes up to `x` (`Sato2.HasMean`, natural density); the tree's `angleMean` weights them by `p^{−σ}`, `σ → 1⁺`. No hypothesis here.

* `hasMean_iff`, `HasMean.congr`, `hasMean_of_sub`: their mean as a finite sum; it does not see finitely many primes.
* `abel_sum`: Abel summation over the places of `ℚ`.
* **`dirichlet_of_mean`**: a bounded function with a natural mean has the same mean in the tree's sense.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open NumberField Filter Topology
open RamanujanSelberg GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Sato2 (HasMean)

/-! ## 1. The places of `ℚ` are the primes -/

theorem placePrime_injective : Function.Injective placePrime := by
  have key : ∀ v : Pl ℚ, v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} := fun v => by
    obtain ⟨w, hw, -⟩ := exists_place (absNorm_prime v)
    have hle : w.asIdeal ≤ v.asIdeal := by rw [hw, Ideal.span_singleton_le_iff_mem]; exact Ideal.absNorm_mem _
    rw [← w.isMaximal.eq_of_le v.isPrime.ne_top hle, hw, absNorm_span]
  intro v w h
  have h' : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := congrArg Subtype.val h
  exact IsDedekindDomain.HeightOneSpectrum.ext (by rw [key v, key w, h'])

theorem placePrime_surjective : Function.Surjective placePrime := fun p => by
  obtain ⟨v, -, hv⟩ := exists_place p.2
  exact ⟨v, Subtype.ext hv⟩

/-- The places of `ℚ` are the primes. -/
def placeEquiv : Pl ℚ ≃ Nat.Primes := Equiv.ofBijective placePrime ⟨placePrime_injective, placePrime_surjective⟩

instance : Infinite (Pl ℚ) := placeEquiv.infinite_iff.2 inferInstance

theorem finite_upto (x : ℝ) : {v : Pl ℚ | q v ≤ x}.Finite := by
  have h : {I : Ideal (𝓞 ℚ) | Ideal.absNorm I ≤ ⌊x⌋₊}.Finite := Ideal.finite_setOfPred_absNorm_le _
  refine (h.preimage (f := fun v : Pl ℚ => v.asIdeal) fun v _ w _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset fun v hv => ?_
  exact Nat.le_floor hv

/-- The primes up to `x`. -/
def upto (x : ℝ) : Finset (Pl ℚ) := (finite_upto x).toFinset

theorem mem_upto {x : ℝ} {v : Pl ℚ} : v ∈ upto x ↔ q v ≤ x := by simp [upto]

theorem upto_mono {x y : ℝ} (h : x ≤ y) : upto x ⊆ upto y := fun _ hv => mem_upto.2 ((mem_upto.1 hv).trans h)

theorem upto_tendsto : Tendsto upto atTop atTop := by
  refine tendsto_atTop_atTop.2 fun T => ?_
  refine ⟨∑ v ∈ T, q v, fun x hx v hv => mem_upto.2 (le_trans ?_ hx)⟩
  exact Finset.single_le_sum (f := fun v : Pl ℚ => q v) (fun v _ => Nat.cast_nonneg _) hv

theorem card_tendsto : Tendsto (fun x => ((upto x).card : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (Pl ℚ) n
  filter_upwards [upto_tendsto.eventually_ge_atTop T] with x hx
  exact hT ▸ Finset.card_le_card hx

theorem hasMean_iff {a : Pl ℚ → ℂ} {m : ℂ} : HasMean a m ↔ Tendsto (fun x => (∑ v ∈ upto x, a v) / ((upto x).card : ℂ)) atTop (𝓝 m) := by
  unfold HasMean
  refine iff_of_eq (congrArg (fun f => Tendsto f atTop (𝓝 m)) (funext fun x => ?_))
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_upto x), Set.ncard_eq_toFinset_card _ (finite_upto x)]
  rfl

theorem card_tendsto_complex (C : ℂ) : Tendsto (fun x => C / ((upto x).card : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_const_nhds (x := ‖C‖)).div_atTop card_tendsto
  refine h.congr fun x => ?_
  rw [norm_div, Complex.norm_natCast]

/-- The mean does not see finitely many primes. -/
theorem HasMean.congr {a b : Pl ℚ → ℂ} {m : ℂ} (h : HasMean a m) (hab : ∀ᶠ v in cofinite, a v = b v) : HasMean b m := by
  rw [hasMean_iff] at h ⊢
  have hfin : {v | ¬a v = b v}.Finite := hab
  have h1 := h.add (card_tendsto_complex (∑ v ∈ hfin.toFinset, (b v - a v)))
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [upto_tendsto.eventually_ge_atTop hfin.toFinset] with x hx
  rw [← add_div]
  congr 1
  rw [Finset.sum_subset hx (fun v _ hv => ?_), ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun v _ => by ring
  · have : a v = b v := by simpa using hv
    rw [this, sub_self]

theorem hasMean_of_sub {a : Pl ℚ → ℂ} {c : ℂ} (h : HasMean (fun v => a v - c) 0) : HasMean a c := by
  rw [hasMean_iff] at h ⊢
  have h1 := h.add_const c
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [card_tendsto.eventually_gt_atTop 0] with x hx
  have hx' : ((upto x).card : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-! ## 2. Abel summation -/

theorem two_le_q (v : Pl ℚ) : (2 : ℝ) ≤ q v := by
  show (2 : ℝ) ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
  exact_mod_cast (absNorm_prime v).two_le

theorem abel_sum (c : Pl ℚ → ℝ) (σ : ℝ) {X : ℕ} (hX : 1 ≤ X) : ∑ v ∈ upto X, c v * q v ^ (-σ) =
    ∑ k ∈ Finset.Ico 1 X, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * ∑ v ∈ upto k, c v + (X : ℝ) ^ (-σ) * ∑ v ∈ upto X, c v := by
  classical
  induction X, hX using Nat.le_induction with
  | base =>
    have h : upto ((1 : ℕ) : ℝ) = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      have h1 := mem_upto.1 hv; have h2 := two_le_q v; push_cast at h1; linarith
    rw [h]; simp
  | succ X hX ih =>
    have hsub : upto (X : ℝ) ⊆ upto ((X + 1 : ℕ) : ℝ) := upto_mono (by push_cast; linarith)
    have hnew : ∀ v ∈ upto ((X + 1 : ℕ) : ℝ) \ upto (X : ℝ), q v = ((X + 1 : ℕ) : ℝ) := fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      rw [mem_upto] at h1 h2
      have h1' : Ideal.absNorm v.asIdeal ≤ X + 1 := by
        have h3 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := h1
        exact_mod_cast h3
      have h2' : ¬Ideal.absNorm v.asIdeal ≤ X := fun h => h2 (by unfold RamanujanSelberg.q; exact_mod_cast h)
      show ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) = _
      congr 1; omega
    have e1 : ∑ v ∈ upto ((X + 1 : ℕ) : ℝ), c v * q v ^ (-σ) = ((X + 1 : ℕ) : ℝ) ^ (-σ) * ∑ v ∈ upto ((X + 1 : ℕ) : ℝ) \ upto (X : ℝ), c v + ∑ v ∈ upto (X : ℝ), c v * q v ^ (-σ) := by
      rw [← Finset.sum_sdiff hsub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v hv => by rw [hnew v hv, mul_comm]
    have e2 : ∑ v ∈ upto ((X + 1 : ℕ) : ℝ), c v = ∑ v ∈ upto ((X + 1 : ℕ) : ℝ) \ upto (X : ℝ), c v + ∑ v ∈ upto (X : ℝ), c v := (Finset.sum_sdiff hsub).symm
    rw [e1, ih, Finset.sum_Ico_succ_top hX, e2]
    ring

theorem step_nonneg {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ (k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ) :=
  sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk) (by push_cast; linarith) (by linarith))

theorem step_sum (σ : ℝ) {X : ℕ} (hX : 1 ≤ X) : ∑ k ∈ Finset.Ico 1 X, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) + (X : ℝ) ^ (-σ) = 1 := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ X hX ih => rw [Finset.sum_Ico_succ_top hX]; linarith

theorem weight_summable {σ : ℝ} (hσ : 1 < σ) : Summable fun v : Pl ℚ => q v ^ (-σ) :=
  placeEquiv.summable_iff.2 ((RH.PrimeLayer.first_layer_iff σ).2 hσ)

theorem weight_tsum (f : Nat.Primes → ℝ) (σ : ℝ) : ∑' v : Pl ℚ, f (placePrime v) * q v ^ (-σ) = ∑' p : Nat.Primes, f p * ((p : ℕ) : ℝ) ^ (-σ) :=
  placeEquiv.tsum_eq fun p : Nat.Primes => f p * ((p : ℕ) : ℝ) ^ (-σ)

/-- If the partial sums of `b` are at most `ε` times the number of primes plus `C`, its weighted sum is at most `ε` times that of `1` plus `C`. -/
theorem weighted_le {b : Pl ℚ → ℝ} {B ε C : ℝ} (hB : ∀ v, |b v| ≤ B) (h : ∀ k : ℕ, |∑ v ∈ upto k, b v| ≤ ε * (upto k).card + C) {σ : ℝ} (hσ : 1 < σ) :
    |∑' v : Pl ℚ, b v * q v ^ (-σ)| ≤ ε * ∑' v : Pl ℚ, q v ^ (-σ) + C := by
  have hs := weight_summable hσ
  have hb : Summable fun v : Pl ℚ => b v * q v ^ (-σ) := by
    refine Summable.of_norm_bounded (hs.mul_left B) fun v => ?_
    have h0 : 0 ≤ q v ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hB v) h0
  have hu : Tendsto (fun X : ℕ => upto (X : ℝ)) atTop atTop := upto_tendsto.comp tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto (hb.hasSum.comp hu).abs (((hs.hasSum.comp hu).const_mul ε).add_const C) ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have e1 := abel_sum b σ hX
  have e2 := abel_sum (fun _ => 1) σ hX
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at e2
  simp only [Function.comp_apply]
  rw [e1, e2]
  have hXn : 0 ≤ (X : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc |_| ≤ ∑ k ∈ Finset.Ico 1 X, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * (ε * (upto k).card + C) + (X : ℝ) ^ (-σ) * (ε * (upto X).card + C) := by
        refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)) ?_)
        · have h0 := step_nonneg (σ := σ) (by linarith) (Finset.mem_Ico.1 hk).1
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (h k) h0
        · rw [abs_mul, abs_of_nonneg hXn]
          exact mul_le_mul_of_nonneg_left (h X) hXn
    _ = ε * (∑ k ∈ Finset.Ico 1 X, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * (upto k).card + (X : ℝ) ^ (-σ) * (upto X).card) + C * (∑ k ∈ Finset.Ico 1 X, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) + (X : ℝ) ^ (-σ)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have a1 : ∀ k : ℕ, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * (ε * ((upto k).card : ℝ)) = ε * (((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * ((upto k).card : ℝ)) := fun k => by ring
        have a2 : ∀ k : ℕ, ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) * C = C * ((k : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-σ)) := fun k => by ring
        simp only [a1, a2]
        ring
    _ = _ := by rw [step_sum σ hX, mul_one]

/-- **A bounded function with a natural mean over the primes has the same mean weighted by `p^{−σ}`, `σ → 1⁺`.** -/
theorem dirichlet_of_mean {a : Pl ℚ → ℝ} {m B : ℝ} (hB : ∀ v, |a v| ≤ B) (h : HasMean (fun v => (a v : ℂ)) (m : ℂ)) :
    Tendsto (fun σ : ℝ => (∑' v : Pl ℚ, a v * q v ^ (-σ)) / ∑' v : Pl ℚ, q v ^ (-σ)) (𝓝[>] 1) (𝓝 m) := by
  have hZ : Tendsto (fun σ : ℝ => ∑' v : Pl ℚ, q v ^ (-σ)) (𝓝[>] 1) atTop := by
    refine RH.PrimeLayer.primeSum_tendsto_atTop.congr fun σ => ?_
    have := weight_tsum (fun _ => 1) σ
    simpa using this.symm
  rw [hasMean_iff] at h
  have h1 : Tendsto (fun k : ℕ => (∑ v ∈ upto (k : ℝ), a v) / ((upto (k : ℝ)).card : ℝ)) atTop (𝓝 m) := by
    have h2 := (Complex.continuous_re.tendsto _).comp (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hbB : ∀ v, |a v - m| ≤ B + |m| := fun v => (abs_sub _ _).trans (add_le_add (hB v) le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 h1) (ε / 2) (by linarith)
  set C := (B + |m|) * (upto (n : ℝ)).card with hC
  have hC0 : 0 ≤ C := mul_nonneg ((abs_nonneg _).trans (hbB (Classical.arbitrary _))) (Nat.cast_nonneg _)
  have hk : ∀ k : ℕ, |∑ v ∈ upto (k : ℝ), (a v - m)| ≤ ε / 2 * (upto (k : ℝ)).card + C := fun k => by
    rcases le_total n k with hnk | hkn
    · have h3 := hn k hnk
      rw [Real.dist_eq] at h3
      rcases (Nat.cast_nonneg (α := ℝ) (upto (k : ℝ)).card).eq_or_lt with h0 | h0
      · have : upto (k : ℝ) = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast h0.symm)
        rw [this]; simpa using hC0
      · have e : ∑ v ∈ upto (k : ℝ), (a v - m) = ((∑ v ∈ upto (k : ℝ), a v) / ((upto (k : ℝ)).card : ℝ) - m) * (upto (k : ℝ)).card := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
        rw [e, abs_mul, abs_of_pos h0]
        nlinarith
    · have h3 : |∑ v ∈ upto (k : ℝ), (a v - m)| ≤ (upto (k : ℝ)).card * (B + |m|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => hbB v).trans (le_of_eq ?_))
        rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((upto (k : ℝ)).card : ℝ) ≤ (upto (n : ℝ)).card := by exact_mod_cast Finset.card_le_card (upto_mono (by exact_mod_cast hkn))
      have h5 : 0 ≤ B + |m| := (abs_nonneg _).trans (hbB (Classical.arbitrary _))
      have h6 : 0 ≤ ε / 2 * (upto (k : ℝ)).card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right h4 h5
      rw [hC]; linarith
  filter_upwards [hZ.eventually_gt_atTop (2 * C / ε), hZ.eventually_gt_atTop 0, self_mem_nhdsWithin] with σ h3 h4 h5
  have hσ : (1 : ℝ) < σ := h5
  have h6 := weighted_le hbB hk hσ
  have hs := weight_summable hσ
  have ha : Summable fun v : Pl ℚ => a v * q v ^ (-σ) := by
    refine Summable.of_norm_bounded (hs.mul_left B) fun v => ?_
    have h0 : 0 ≤ q v ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hB v) h0
  have e : ∑' v : Pl ℚ, (a v - m) * q v ^ (-σ) = ∑' v : Pl ℚ, a v * q v ^ (-σ) - m * ∑' v : Pl ℚ, q v ^ (-σ) := by
    rw [← tsum_mul_left, ← ha.tsum_sub (hs.mul_left m)]
    exact tsum_congr fun v => by ring
  rw [Real.dist_eq, div_sub' h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4, mul_comm _ m, ← e]
  rw [div_lt_iff₀ hε] at h3
  nlinarith

end RH.GLnGalois

end

#print axioms RH.GLnGalois.dirichlet_of_mean
