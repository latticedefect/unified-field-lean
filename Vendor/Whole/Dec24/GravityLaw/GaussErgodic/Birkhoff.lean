import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Birkhoff's pointwise ergodic theorem for an ergodic map of a probability space

* `birkhoff_bddAbove`: if `∫ f < 0`, the Birkhoff sums of `f` are bounded above along almost every orbit. The set where they
  are unbounded is invariant; if it were conull, the maxima `F_n` of the first sums would satisfy
  `F_{n+1} − F_n ∘ T = f − min(0, F_n ∘ T) → f`, whose integral is `≥ 0`.
* `birkhoff_ae`: for `f` integrable, `(1/n) ∑_{k < n} f (T^[k] x) → ∫ f` for almost every `x`.

On the path: Lévy's constant and the Gauss–Kuzmin law along almost every orbit of the billiard's eras.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- The maximum of the Birkhoff sums of lengths `1, …, n + 1`, by its recursion
`F_{n+1} = f + max(0, F_n ∘ T)`. -/
def bmax (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0 => f
  | n + 1 => fun x => f x + max 0 (bmax T f n (T x))

theorem bmax_mono_succ (f : α → ℝ) (n : ℕ) : ∀ x, bmax T f n x ≤ bmax T f (n + 1) x := by
  induction n with
  | zero => intro x; simp [bmax]
  | succ n ih =>
    intro x
    simp only [bmax]
    have := ih (T x)
    simp only [bmax] at this
    gcongr

theorem bmax_mono (f : α → ℝ) (x : α) : Monotone fun n => bmax T f n x :=
  monotone_nat_of_le_succ fun n => bmax_mono_succ f n x

theorem birkhoffSum_le_bmax (f : α → ℝ) (n : ℕ) : ∀ x, birkhoffSum T f (n + 1) x ≤ bmax T f n x := by
  induction n with
  | zero => intro x; simp [bmax]
  | succ n ih =>
    intro x
    rw [birkhoffSum_succ']
    simp only [bmax]
    have := (ih (T x)).trans (le_max_right 0 _)
    linarith

theorem measurable_bmax {f : α → ℝ} (hf : Measurable f) (hT : Measurable T) (n : ℕ) : Measurable (bmax T f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact hf.add (measurable_const.max (ih.comp hT))

theorem integrable_bmax {f : α → ℝ} (hf : Integrable f μ) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    Integrable (bmax T f n) μ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h1 : Integrable (fun x => bmax T f n (T x)) μ := hT.integrable_comp_of_integrable ih
    have h2 : Integrable (fun x => max (bmax T f n (T x)) 0) μ := h1.pos_part
    refine (hf.add h2).congr (ae_of_all _ fun x => ?_)
    simp [bmax, max_comm]

/-- The orbits whose sums are unbounded above. -/
def bset (T : α → α) (f : α → ℝ) : Set α := {x | ¬BddAbove (range fun n => bmax T f n x)}

theorem bset_invariant (f : α → ℝ) : T ⁻¹' bset T f = bset T f := by
  ext x
  simp only [bset, mem_preimage, mem_setOf_eq, not_iff_not]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨f x + max 0 C, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (bmax_mono_succ f n x).trans ?_
    simp only [bmax]
    have : bmax T f n (T x) ≤ C := hC ⟨n, rfl⟩
    gcongr
  · rintro ⟨C, hC⟩
    refine ⟨C - f x, ?_⟩
    rintro _ ⟨n, rfl⟩
    have : bmax T f (n + 1) x ≤ C := hC ⟨n + 1, rfl⟩
    simp only [bmax] at this
    have h2 := le_max_right 0 (bmax T f n (T x))
    linarith

theorem measurableSet_bset {f : α → ℝ} (hf : Measurable f) (hT : Measurable T) : MeasurableSet (bset T f) :=
  (measurableSet_bddAbove_range fun n => measurable_bmax hf hT n).compl

/-- **If `∫ f < 0`, the Birkhoff sums are bounded above on almost every orbit.** -/
theorem birkhoff_bddAbove (hT : Ergodic T μ) {f : α → ℝ} (hfm : Measurable f) (hf : Integrable f μ)
    (hneg : ∫ x, f x ∂μ < 0) : ∀ᵐ x ∂μ, BddAbove (range fun n => bmax T f n x) := by
  have hTm := hT.toMeasurePreserving.measurable
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem (measurableSet_bset hfm hTm) (bset_invariant f) with h | h
  · exfalso
    have hfT : Integrable (fun x => f (T x)) μ := hT.toMeasurePreserving.integrable_comp_of_integrable hf
    have hcomp : ∀ n, Integrable (fun x => bmax T f n (T x)) μ := fun n =>
      hT.toMeasurePreserving.integrable_comp_of_integrable (integrable_bmax hf hT.toMeasurePreserving n)
    have hnn : ∀ n, 0 ≤ ∫ x, (bmax T f (n + 1) x - bmax T f n (T x)) ∂μ := by
      intro n
      have e : ∫ x, bmax T f n (T x) ∂μ = ∫ x, bmax T f n x ∂μ := by
        have h1 := integral_map (μ := μ) (φ := T) hTm.aemeasurable (f := bmax T f n)
          (measurable_bmax hfm hTm n).aestronglyMeasurable
        rw [hT.toMeasurePreserving.map_eq] at h1
        exact h1.symm
      rw [integral_sub (integrable_bmax hf hT.toMeasurePreserving (n + 1)) (hcomp n), e, sub_nonneg]
      exact integral_mono (integrable_bmax hf hT.toMeasurePreserving n)
        (integrable_bmax hf hT.toMeasurePreserving (n + 1)) (bmax_mono_succ f n)
    have key : ∀ n x, bmax T f (n + 1) x - bmax T f n (T x) = f x - min 0 (bmax T f n (T x)) := by
      intro n x
      simp only [bmax]
      have := max_add_min 0 (bmax T f n (T x))
      linarith
    have hlim : Tendsto (fun n => ∫ x, (bmax T f (n + 1) x - bmax T f n (T x)) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |f x| + |f (T x)|)
        (fun n => ((integrable_bmax hf hT.toMeasurePreserving (n + 1)).sub (hcomp n)).1) (hf.abs.add hfT.abs)
        (fun n => ae_of_all _ fun x => ?_) ?_
      · rw [key, Real.norm_eq_abs]
        have h0 : f (T x) ≤ bmax T f n (T x) := bmax_mono f (T x) (Nat.zero_le n)
        have h1 : |min 0 (bmax T f n (T x))| ≤ |f (T x)| := by
          rw [abs_of_nonpos (min_le_left _ _), ← max_neg_neg, neg_zero]
          refine max_le (abs_nonneg _) ?_
          have := neg_abs_le (f (T x))
          linarith
        exact (abs_sub _ _).trans (add_le_add le_rfl h1)
      · filter_upwards [h] with x hx
        have hx' : ¬BddAbove (range fun n => bmax T f n (T x)) := by
          have := (Set.ext_iff.1 (bset_invariant (T := T) f) x).2 hx
          exact this
        obtain ⟨N, hN⟩ : ∃ N, 0 ≤ bmax T f N (T x) := by
          by_contra hcon
          push_neg at hcon
          exact hx' ⟨0, by rintro _ ⟨n, rfl⟩; exact (hcon n).le⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [key, min_eq_left (hN.trans (bmax_mono f (T x) hn)), sub_zero]
    have := ge_of_tendsto' hlim hnn
    linarith
  · filter_upwards [h] with x hx
    simpa [bset] using hx

/-- The upper half: for every `ε > 0` the averages are eventually below `∫ f + ε`. -/
theorem birkhoff_upper [IsProbabilityMeasure μ] (hT : Ergodic T μ) {f : α → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, birkhoffSum T f n x / n < ∫ y, f y ∂μ + ε := by
  set c := ∫ y, f y ∂μ + ε / 2 with hc
  have hneg : ∫ x, (f x - c) ∂μ < 0 := by
    rw [integral_sub hf (integrable_const _)]
    simp [hc]
    linarith
  filter_upwards [birkhoff_bddAbove hT (hfm.sub_const c) (hf.sub (integrable_const c)) hneg] with x hx
  obtain ⟨C, hC⟩ := hx
  have hsum : ∀ n, birkhoffSum T (fun y => f y - c) n x = birkhoffSum T f n x - n * c := by
    intro n
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have hlim : Tendsto (fun n : ℕ => |C| / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)), eventually_gt_atTop 0] with n h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h3 : birkhoffSum T (fun y => f y - c) (m + 1) x ≤ C :=
    (birkhoffSum_le_bmax _ m x).trans (hC ⟨m, rfl⟩)
  rw [hsum] at h3
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [div_lt_iff₀ hn] at h1 ⊢
  have h4 := le_abs_self C
  have : (∫ y, f y ∂μ + ε) * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * c + ε / 2 * ((m + 1 : ℕ) : ℝ) := by
    rw [hc]; ring
  linarith

/-- **Birkhoff's theorem** for an ergodic map of a probability space and a measurable integrable function:
`(1/n) ∑_{k < n} f (T^[k] x) → ∫ f` for almost every `x`. -/
theorem birkhoff_ae [IsProbabilityMeasure μ] (hT : Ergodic T μ) {f : α → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (1 / n : ℝ) * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have h1 := ae_all_iff.2 fun j : ℕ => birkhoff_upper hT hfm hf (hpos j)
  have h2 := ae_all_iff.2 fun j : ℕ => birkhoff_upper hT hfm.neg hf.neg (hpos j)
  filter_upwards [h1, h2] with x h1 h2
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h1 j)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (h2 j)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n ((le_max_left _ _).trans hn.le)
  have a2 := hN2 n ((le_max_right _ _).trans hn.le)
  have e : birkhoffSum T (-f) n x = -birkhoffSum T f n x := by simp [birkhoffSum]
  have e2 : ∫ y, (-f) y ∂μ = -∫ y, f y ∂μ := by simp [integral_neg]
  rw [e, e2, neg_div] at a2
  have e3 : (1 / n : ℝ) * ∑ k ∈ Finset.range n, f (T^[k] x) = birkhoffSum T f n x / n := by
    rw [birkhoffSum]; ring
  rw [e3, Real.dist_eq, abs_lt]
  constructor <;> linarith

end RH.GravityLaw.GaussErgodic
