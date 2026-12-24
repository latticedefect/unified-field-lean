import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.PairMeasure
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Eras
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The two-sided extension of the eras is ergodic

On pairs of endpoints `(a, b)` with `−1 < a < 0`, `b > 1`, the map `eraTwo (a, b) = (1/(a − ⌊b⌋), 1/(b − ⌊b⌋))` moves `b` as
the start of an era of `bkl` moves, and `a` carries the past.

* `eraTwo_mp`: it preserves `da db/(b − a)²` on `eraDom = (−1, 0) × (1, ∞)`.
* `eraTwo_contract`: two steps contract the past coordinate by `1/4`.
* `eraTwo_ergodic`: it is ergodic there. An invariant set depends only on `b` up to null sets, by the contraction, and as a
  set of `1/b` it is invariant under the Gauss map.

On the path: every history of the billiard crosses `eraDom`, and `eraTwo` is the return to it; the flow's ergodicity follows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal

/-- One era on pairs of endpoints. -/
def eraTwo (z : ℝ × ℝ) : ℝ × ℝ := ((z.1 - ⌊z.2⌋)⁻¹, (z.2 - ⌊z.2⌋)⁻¹)

/-- The pairs at the start of an era: `−1 < a < 0`, `b > 1`. -/
def eraDom : Set (ℝ × ℝ) := Ioo (-1) 0 ×ˢ Ioi 1

theorem measurableSet_eraDom : MeasurableSet eraDom := measurableSet_Ioo.prod measurableSet_Ioi

theorem measurable_eraTwo : Measurable eraTwo := by
  unfold eraTwo
  have h : Measurable fun z : ℝ × ℝ => ((⌊z.2⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp measurable_snd)
  exact ((measurable_fst.sub h).inv).prodMk ((measurable_snd.sub h).inv)

/-- The branch of `eraTwo` over `m + 1 < b < m + 2`. -/
def eb (m : ℕ) (z : ℝ × ℝ) : ℝ × ℝ := ((z.1 - (m + 1))⁻¹, (z.2 - (m + 1))⁻¹)

theorem eb_mp (m : ℕ) : MeasurePreserving (eb m) pm pm := by
  have h := pm_inv.comp (pm_add (-(m + 1 : ℝ)))
  have e : eb m = (fun z : ℝ × ℝ => (z.1⁻¹, z.2⁻¹)) ∘ fun z : ℝ × ℝ => (z.1 + -(m + 1 : ℝ), z.2 + -(m + 1 : ℝ)) := by
    funext z
    simp only [eb, Function.comp, sub_eq_add_neg]
  rw [e]
  exact h

/-- The image of the branch. -/
def er (m : ℕ) : Set (ℝ × ℝ) := Ioo (-((m : ℝ) + 1)⁻¹) (-((m : ℝ) + 2)⁻¹) ×ˢ Ioi 1

theorem measurableSet_er (m : ℕ) : MeasurableSet (er m) := measurableSet_Ioo.prod measurableSet_Ioi

theorem mem_eb_iff (m : ℕ) (z : ℝ × ℝ) : eb m z ∈ er m ↔ z.1 ∈ Ioo (-1 : ℝ) 0 ∧ (m : ℝ) + 1 < z.2 ∧ z.2 < m + 2 := by
  have p1 : (0 : ℝ) < m + 1 := by positivity
  have p2 : (0 : ℝ) < m + 2 := by positivity
  have key : ∀ t : ℝ, t⁻¹ ∈ Ioo (-((m : ℝ) + 1)⁻¹) (-((m : ℝ) + 2)⁻¹) ↔ -((m : ℝ) + 2) < t ∧ t < -((m : ℝ) + 1) := by
    intro t
    have e : t⁻¹ = -(-t)⁻¹ := by rw [inv_neg, neg_neg]
    rw [mem_Ioo, e, neg_lt_neg_iff, neg_lt_neg_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have ht : 0 < -t := inv_pos.1 (lt_trans (by positivity) h2)
      have h3 := (inv_lt_inv₀ ht p1).1 h1
      have h4 := (inv_lt_inv₀ p2 ht).1 h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have ht : 0 < -t := by linarith
      exact ⟨(inv_lt_inv₀ ht p1).2 (by linarith), (inv_lt_inv₀ p2 ht).2 (by linarith)⟩
  have key2 : ∀ t : ℝ, 1 < t⁻¹ ↔ 0 < t ∧ t < 1 := fun t => one_lt_inv_iff₀
  simp only [eb, er, mem_prod, key, mem_Ioi, key2, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem floor_branch {m : ℕ} {b : ℝ} (h1 : (m : ℝ) + 1 < b) (h2 : b < m + 2) : ((⌊b⌋ : ℤ) : ℝ) = m + 1 := by
  have : ⌊b⌋ = ((m + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [this]; push_cast; ring

theorem exists_branch {b : ℝ} (hb : 1 < b) (hi : Irrational b) : ∃ m : ℕ, (m : ℝ) + 1 < b ∧ b < m + 2 := by
  have hk : 1 ≤ ⌊b⌋₊ := Nat.le_floor (by exact_mod_cast hb.le)
  have e : ((⌊b⌋₊ - 1 : ℕ) : ℝ) = ⌊b⌋₊ - 1 := by push_cast [Nat.cast_sub hk]; ring
  refine ⟨⌊b⌋₊ - 1, ?_, ?_⟩
  · rw [e, sub_add_cancel]
    exact lt_of_le_of_ne (Nat.floor_le (by linarith)) (hi.ne_nat _).symm
  · rw [e]; linarith [Nat.lt_floor_add_one b]

theorem ae_pm_irr2 : ∀ᵐ z ∂pm, Irrational z.1 ∧ Irrational z.2 := pm_ac.ae_le ae_irr2

/-- **`eraTwo` preserves `da db/(b − a)²` on `eraDom`.** -/
theorem eraTwo_mp : MeasurePreserving eraTwo (pm.restrict eraDom) (pm.restrict eraDom) := by
  refine ⟨measurable_eraTwo, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_eraTwo hS, Measure.restrict_apply (measurable_eraTwo hS),
    Measure.restrict_apply hS]
  have h1 : (eraTwo ⁻¹' S ∩ eraDom : Set (ℝ × ℝ)) =ᵐ[pm] ⋃ m : ℕ, eb m ⁻¹' (S ∩ er m) := by
    filter_upwards [ae_pm_irr2] with z hz
    apply propext
    show (eraTwo z ∈ S ∧ z ∈ eraDom) ↔ z ∈ ⋃ m : ℕ, eb m ⁻¹' (S ∩ er m)
    simp only [mem_iUnion, mem_preimage, mem_inter_iff, mem_eb_iff]
    constructor
    · rintro ⟨h, ha, hb⟩
      obtain ⟨m, h1, h2⟩ := exists_branch hb hz.2
      refine ⟨m, ?_, ha, h1, h2⟩
      have := floor_branch h1 h2
      rw [eraTwo, this] at h
      exact h
    · rintro ⟨m, h, ha, h1, h2⟩
      refine ⟨?_, ha, ?_⟩
      · have := floor_branch h1 h2
        rw [eraTwo, this]
        exact h
      · show (1 : ℝ) < z.2
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith
  have h2 : (S ∩ eraDom : Set (ℝ × ℝ)) =ᵐ[pm] ⋃ m : ℕ, (S ∩ er m) := by
    filter_upwards [ae_pm_irr2] with z hz
    apply propext
    show (z ∈ S ∧ z ∈ eraDom) ↔ z ∈ ⋃ m : ℕ, (S ∩ er m)
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨h, ha, hb⟩
      have ha' : 1 < (-z.1)⁻¹ := one_lt_inv_iff₀.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
      obtain ⟨m, h1, h2⟩ := exists_branch ha' hz.1.neg.inv
      have hp : 0 < -z.1 := by linarith [ha.2]
      refine ⟨m, h, ⟨?_, ?_⟩, hb⟩
      · have := (lt_inv_comm₀ (by positivity) hp).1 h1
        linarith
      · have := (inv_lt_comm₀ hp (by positivity)).1 h2
        linarith
    · rintro ⟨m, h, ⟨h1, h2⟩, hb⟩
      refine ⟨h, ⟨?_, ?_⟩, hb⟩
      · have : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
        linarith
      · have : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
        linarith
  have hdis : Pairwise (Function.onFun Disjoint er) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    have h5 : ((i : ℝ) + 2)⁻¹ < ((j : ℝ) + 1)⁻¹ := by linarith
    have h6 : ((j : ℝ) + 2)⁻¹ < ((i : ℝ) + 1)⁻¹ := by linarith
    rw [inv_lt_inv₀ (by positivity) (by positivity)] at h5 h6
    have h7 : j < i + 1 := by exact_mod_cast (by linarith : (j : ℝ) < i + 1)
    have h8 : i < j + 1 := by exact_mod_cast (by linarith : (i : ℝ) < j + 1)
    omega
  have hdis1 : Pairwise (Function.onFun Disjoint fun m => S ∩ er m) := fun i j hij =>
    (hdis hij).mono inter_subset_right inter_subset_right
  have hdis2 : Pairwise (Function.onFun Disjoint fun m : ℕ => eb m ⁻¹' (S ∩ er m)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    rw [mem_eb_iff] at h1 h2
    have h7 : j < i + 1 := by exact_mod_cast (by linarith [h1.2.2, h2.2.1] : (j : ℝ) < i + 1)
    have h8 : i < j + 1 := by exact_mod_cast (by linarith [h1.2.1, h2.2.2] : (i : ℝ) < j + 1)
    omega
  rw [measure_congr h1, measure_congr h2,
    measure_iUnion hdis2 fun m => (eb_mp m).measurable (hS.inter (measurableSet_er m)),
    measure_iUnion hdis1 fun m => hS.inter (measurableSet_er m)]
  exact tsum_congr fun m => (eb_mp m).measure_preimage (hS.inter (measurableSet_er m)).nullMeasurableSet

/-- The mass of `eraDom` is finite. -/
theorem pm_eraDom_lt_top : pm eraDom < ∞ := by
  have h1 : pm eraDom ≤ ∫⁻ z in eraDom, ENNReal.ofReal (z.2 ^ (-2 : ℝ)) := by
    rw [pm, withDensity_apply _ measurableSet_eraDom]
    refine setLIntegral_mono' measurableSet_eraDom fun z hz => ?_
    have h2 : (1 : ℝ) < z.2 := hz.2
    have h3 : z.1 < 0 := hz.1.2
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg (by linarith), one_div]
    refine inv_anti₀ (by positivity) ?_
    norm_cast
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine h1.trans_lt ?_
  rw [eraDom, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable fun b : ℝ => ENNReal.ofReal (b ^ (-2 : ℝ)) := by fun_prop
  have hm2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.2 ^ (-2 : ℝ)) := hm.comp measurable_snd
  rw [lintegral_prod _ hm2.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  have := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1) one_pos)
  have h4 := this.2
  refine lt_of_le_of_lt (lintegral_mono fun b => ?_) h4
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

instance : IsFiniteMeasure (pm.restrict eraDom) := ⟨by simpa using pm_eraDom_lt_top⟩

/-! ## The contraction of the past -/

theorem eraTwo_snd (a a' b : ℝ) : (eraTwo (a, b)).2 = (eraTwo (a', b)).2 := rfl

theorem eraTwo_two {a b : ℝ} (hb : 1 < b) (hi : Irrational b) :
    ∃ (k l c : ℝ), 1 ≤ k ∧ 1 ≤ l ∧ 1 < c ∧ Irrational c ∧ ∀ a : ℝ, eraTwo (eraTwo (a, b)) = (((a - k)⁻¹ - l)⁻¹, c) := by
  have step : ∀ b : ℝ, 1 < b → Irrational b → (1 : ℝ) ≤ ((⌊b⌋ : ℤ) : ℝ) ∧ 1 < (b - ⌊b⌋)⁻¹ ∧ Irrational (b - ⌊b⌋)⁻¹ := by
    intro b hb hi
    have hf := fract_mem hi
    have h1 : (1 : ℤ) ≤ ⌊b⌋ := Int.le_floor.2 (by exact_mod_cast hb.le)
    exact ⟨by exact_mod_cast h1, one_lt_inv_iff₀.2 hf, (hi.sub_intCast _).inv⟩
  obtain ⟨h1, h2, h3⟩ := step b hb hi
  obtain ⟨h4, h5, h6⟩ := step _ h2 h3
  exact ⟨_, _, _, h1, h4, h5, h6, fun a => rfl⟩

/-- **Two eras contract the past by `1/4`.** -/
theorem eraTwo_contract (n : ℕ) : ∀ {a a' b : ℝ}, a ∈ Icc (-1 : ℝ) 0 → a' ∈ Icc (-1 : ℝ) 0 → 1 < b → Irrational b →
    (eraTwo^[2 * n] (a, b)).2 = (eraTwo^[2 * n] (a', b)).2 ∧
      |(eraTwo^[2 * n] (a, b)).1 - (eraTwo^[2 * n] (a', b)).1| ≤ (1 / 4) ^ n * |a - a'| := by
  induction n with
  | zero => intro a a' b _ _ _ _; simp
  | succ n ih =>
    intro a a' b ha ha' hb hi
    obtain ⟨k, l, c, hk, hl, hc, hic, h⟩ := eraTwo_two (a := a) hb hi
    have e : ∀ x : ℝ, eraTwo^[2 * (n + 1)] (x, b) = eraTwo^[2 * n] (((x - k)⁻¹ - l)⁻¹, c) := by
      intro x
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply, Function.iterate_succ_apply, h]
    have form : ∀ x ∈ Icc (-1 : ℝ) 0, ((x - k)⁻¹ - l)⁻¹ = -((k - x) / (l * (k - x) + 1)) ∧ 2 ≤ l * (k - x) + 1 := by
      intro x hx
      have h1 : 1 ≤ k - x := by linarith [hx.2]
      have h2 : 1 ≤ l * (k - x) := one_le_mul_of_one_le_of_one_le hl h1
      refine ⟨?_, by linarith⟩
      have h3 : x - k ≠ 0 := by linarith
      have h4 : l * (k - x) + 1 ≠ 0 := by linarith
      have h5 : (x - k)⁻¹ - l = -((l * (k - x) + 1) / (k - x)) := by
        have : k - x ≠ 0 := by linarith
        field_simp
        ring
      rw [h5, inv_neg, inv_div]
    have mem : ∀ x ∈ Icc (-1 : ℝ) 0, ((x - k)⁻¹ - l)⁻¹ ∈ Icc (-1 : ℝ) 0 := by
      intro x hx
      obtain ⟨h1, h2⟩ := form x hx
      have h3 : 1 ≤ k - x := by linarith [hx.2]
      rw [h1]
      refine ⟨neg_le_neg ?_, neg_nonpos.2 (by positivity)⟩
      rw [div_le_one (by linarith)]
      nlinarith
    rw [e, e]
    obtain ⟨h1, h2⟩ := ih (mem a ha) (mem a' ha') hc hic
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨f1, f2⟩ := form a ha
    obtain ⟨f3, f4⟩ := form a' ha'
    rw [f1, f3]
    have p1 : 0 < l * (k - a) + 1 := by linarith
    have p2 : 0 < l * (k - a') + 1 := by linarith
    have e2 : -((k - a) / (l * (k - a) + 1)) - -((k - a') / (l * (k - a') + 1)) =
        (a - a') / ((l * (k - a) + 1) * (l * (k - a') + 1)) := by
      have gen : ∀ A B : ℝ, l * A + 1 ≠ 0 → l * B + 1 ≠ 0 →
          -(A / (l * A + 1)) - -(B / (l * B + 1)) = (B - A) / ((l * A + 1) * (l * B + 1)) := by
        intro A B hA hB
        rw [neg_sub_neg, div_sub_div _ _ hB hA, mul_comm (l * B + 1) (l * A + 1)]
        congr 1
        ring
      rw [gen _ _ p1.ne' p2.ne']
      congr 1
      ring
    rw [e2, abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    have : 4 ≤ (l * (k - a) + 1) * (l * (k - a') + 1) := by nlinarith
    nlinarith [abs_nonneg (a - a')]

/-! ## Invariant sets see only the future -/

/-- An invariant set of `eraTwo` is, up to a null set, a condition on `b` alone. -/
theorem eraTwo_future {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hinv : eraTwo ⁻¹' E = E) :
    ∃ K : Set ℝ, MeasurableSet K ∧ ∀ᵐ z ∂(pm.restrict eraDom), (z ∈ E ↔ z.2 ∈ K) := by
  set M := pm.restrict eraDom with hM
  set H : ℝ × ℝ → ℝ := E.indicator fun _ => (1 : ℝ) with hH
  have hHm : MemLp H 1 M := (memLp_const (1 : ℝ)).indicator hE
  have hiter : ∀ n : ℕ, H ∘ eraTwo^[n] = H := by
    intro n
    have h1 : eraTwo^[n] ⁻¹' E = E := Function.IsFixedPt.preimage_iterate hinv n
    funext z
    have h2 : eraTwo^[n] z ∈ E ↔ z ∈ E := Set.ext_iff.1 h1 z
    by_cases hz : z ∈ E
    · simp [hH, Function.comp, indicator, h2.2 hz, hz]
    · have h3 : eraTwo^[n] z ∉ E := fun h => hz (h2.1 h)
      simp [hH, Function.comp, indicator, h3, hz]
  have key : ∀ j : ℕ, ∃ h : ℝ → ℝ, Measurable h ∧
      eLpNorm (H - fun z => h z.2) 1 M ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) * (1 + M univ) := by
    intro j
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨g, hgs, hg1, hgc, hgm⟩ := hHm.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ε := ENNReal.ofReal (1 / ((j : ℝ) + 1))) (ENNReal.ofReal_pos.2 hε).ne'
    have huc := Metric.uniformContinuous_iff.1 (hgs.uniformContinuous_of_continuous hgc) _ hε
    obtain ⟨δ, hδ, hu⟩ := huc
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 4 : ℝ) < 1 by norm_num)
    have hTm : MeasurePreserving (eraTwo^[2 * n]) M M := eraTwo_mp.iterate _
    refine ⟨fun b => g (eraTwo^[2 * n] (-1 / 2, b)),
      hgc.measurable.comp (hTm.measurable.comp (measurable_const.prodMk measurable_id)), ?_⟩
    have e1 : eLpNorm (H - g ∘ eraTwo^[2 * n]) 1 M ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
      have : H - g ∘ eraTwo^[2 * n] = (H - g) ∘ eraTwo^[2 * n] := by
        conv_lhs => rw [← hiter (2 * n)]
        rfl
      rw [this, eLpNorm_comp_measurePreserving (hHm.1.sub hgm.1) hTm]
      exact hg1
    have e2 : eLpNorm (g ∘ eraTwo^[2 * n] - fun z => g (eraTwo^[2 * n] (-1 / 2, z.2))) 1 M ≤
        ENNReal.ofReal (1 / ((j : ℝ) + 1)) * M univ := by
      have := eLpNorm_le_of_ae_bound (p := 1) (μ := M)
        (f := g ∘ eraTwo^[2 * n] - fun z => g (eraTwo^[2 * n] (-1 / 2, z.2))) (C := 1 / ((j : ℝ) + 1)) (by
          filter_upwards [ae_restrict_mem measurableSet_eraDom, ae_restrict_of_ae ae_pm_irr2] with z hz hzi
          obtain ⟨h1, h2⟩ := eraTwo_contract n (a := z.1) (a' := -1 / 2) (b := z.2)
            ⟨hz.1.1.le, hz.1.2.le⟩ (by norm_num) hz.2 hzi.2
          have hd : dist (eraTwo^[2 * n] z) (eraTwo^[2 * n] (-1 / 2, z.2)) < δ := by
            rw [Prod.dist_eq]
            refine max_lt ?_ ?_
            · rw [Real.dist_eq]
              refine h2.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ?_) hn)
              rw [abs_le]
              constructor <;> linarith [hz.1.1, hz.1.2]
            · have h1' : (eraTwo^[2 * n] z).2 = (eraTwo^[2 * n] (-1 / 2, z.2)).2 := h1
              rw [h1', dist_self]; exact hδ
          have := hu hd
          rw [dist_eq_norm] at this
          exact this.le)
      simpa [mul_comm] using this
    have e3 : (H - fun z => g (eraTwo^[2 * n] (-1 / 2, z.2))) =
        (H - g ∘ eraTwo^[2 * n]) + (g ∘ eraTwo^[2 * n] - fun z => g (eraTwo^[2 * n] (-1 / 2, z.2))) := by
      simp
    have hc1 : AEStronglyMeasurable (g ∘ eraTwo^[2 * n]) M := hgm.1.comp_measurePreserving hTm
    have hc2 : AEStronglyMeasurable (fun z : ℝ × ℝ => g (eraTwo^[2 * n] (-1 / 2, z.2))) M :=
      (hgc.measurable.comp (hTm.measurable.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    rw [e3, mul_add, mul_one]
    exact (eLpNorm_add_le (hHm.1.sub hc1) (hc1.sub hc2) le_rfl).trans (add_le_add e1 e2)
  choose h hhm hh using key
  have hlim : Tendsto (fun j => eLpNorm ((fun z : ℝ × ℝ => h j z.2) - H) 1 M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1)) * (1 + M univ)) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h3 := ENNReal.Tendsto.mul_const h2
        (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, measure_ne_top M univ⟩) : _ ∨ (1 + M univ) ≠ ∞)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun j => ?_
    show eLpNorm ((fun z : ℝ × ℝ => h j z.2) - H) 1 M ≤ _
    rw [← eLpNorm_neg, neg_sub]
    exact hh j
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun j => ((hhm j).comp measurable_snd).aestronglyMeasurable) hHm.1 hlim).exists_seq_tendsto_ae
  refine ⟨{b | Tendsto (fun i => h (ns i) b) atTop (𝓝 1)}, measurableSet_tendsto _ fun i => hhm _, ?_⟩
  filter_upwards [hns] with z hz
  constructor
  · intro hzE
    have : H z = 1 := by simp [hH, hzE]
    rw [this] at hz
    exact hz
  · intro hzK
    by_contra hzE
    have h0 : H z = 0 := by simp [hH, hzE]
    rw [h0] at hz
    exact zero_ne_one (tendsto_nhds_unique hz hzK)

/-- A condition on `b` that holds almost everywhere on `eraDom` holds for almost every `b > 1`. -/
theorem ae_snd_of_ae {P : ℝ → Prop} (h : ∀ᵐ z ∂(pm.restrict eraDom), P z.2) : ∀ᵐ b : ℝ, 1 < b → P b := by
  have h1 : ∀ᵐ z ∂pm, z ∈ eraDom → P z.2 := (ae_restrict_iff' measurableSet_eraDom).1 h
  have h2 : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), z ∈ eraDom → P z.2 := volume_ac_pm.ae_le h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have h4 : ∃ a : ℝ, a ∈ Ioo (-1 : ℝ) 0 ∧ ∀ᵐ b : ℝ, (a, b) ∈ eraDom → P b := by
    by_contra hcon
    have : ∀ᵐ a : ℝ, a ∉ Ioo (-1 : ℝ) 0 := by
      filter_upwards [h3] with a ha hmem
      exact hcon ⟨a, hmem, ha⟩
    rw [ae_iff] at this
    simp only [not_not] at this
    have h0 : volume (Ioo (-1 : ℝ) 0) = 0 := this
    simp at h0
  obtain ⟨a, ha, hb⟩ := h4
  filter_upwards [hb] with b hb h1
  exact hb ⟨ha, h1⟩

theorem ae_of_ae_snd {P : ℝ → Prop} (h : ∀ᵐ b : ℝ, 1 < b → P b) : ∀ᵐ z ∂(pm.restrict eraDom), P z.2 := by
  refine (ae_restrict_iff' measurableSet_eraDom).2 (pm_ac.ae_le ?_)
  have h1 : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), 1 < z.2 → P z.2 :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h1] with z hz hzd
  exact hz hzd.2

/-- **The two-sided extension of the eras is ergodic** for `da db/(b − a)²` on `eraDom`. -/
theorem eraTwo_ergodic : Ergodic eraTwo (pm.restrict eraDom) := by
  refine ⟨eraTwo_mp, ⟨fun E hE hinv => ?_⟩⟩
  obtain ⟨K, hK, hKE⟩ := eraTwo_future hE hinv
  have h1 : ∀ᵐ z ∂(pm.restrict eraDom), (z.2 ∈ K ↔ (z.2 - ((⌊z.2⌋ : ℤ) : ℝ))⁻¹ ∈ K) := by
    filter_upwards [hKE, eraTwo_mp.quasiMeasurePreserving.ae hKE] with z h1 h2
    have h3 : eraTwo z ∈ E ↔ z ∈ E := Set.ext_iff.1 hinv z
    rw [← h1, ← h3, h2]
    rfl
  have h2 := ae_snd_of_ae (P := fun b => b ∈ K ↔ (b - ((⌊b⌋ : ℤ) : ℝ))⁻¹ ∈ K) h1
  -- the set of `x = 1/b`
  set K' : Set ℝ := (fun x : ℝ => x⁻¹) ⁻¹' K with hK'
  have hK'm : MeasurableSet K' := measurable_inv hK
  have h3 : gaussMap ⁻¹' K' =ᵐ[gaussMeasure] K' := by
    filter_upwards [gauss_ac_volume.ae_le (qmp_inv.ae h2), gauss_ae_mem] with x hx hx1
    apply propext
    have := hx ((one_lt_inv₀ hx1.1).2 hx1.2)
    exact this.symm
  have back : ∀ {P : ℝ → Prop}, (∀ᵐ x ∂gaussMeasure, P x⁻¹) → ∀ᵐ b : ℝ, 1 < b → P b := by
    intro P hP
    have h4 := qmp_inv.ae (ae_fract hP)
    filter_upwards [h4] with b hb h1
    have h5 : Int.fract b⁻¹ = b⁻¹ :=
      Int.fract_eq_self.2 ⟨by positivity, inv_lt_one_of_one_lt₀ h1⟩
    rw [h5, inv_inv] at hb
    exact hb
  rw [eventuallyConst_set]
  rcases gauss_ergodic.quasiErgodic.ae_mem_or_ae_notMem₀ hK'm.nullMeasurableSet h3 with h | h
  · left
    filter_upwards [hKE, ae_of_ae_snd (back (P := fun b => b ∈ K) h)] with z h5 h6
    exact h5.2 h6
  · right
    filter_upwards [hKE, ae_of_ae_snd (back (P := fun b => b ∉ K) h)] with z h5 h6
    exact fun h7 => h6 (h5.1 h7)

end RH.GravityLaw.GaussErgodic
